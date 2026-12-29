"""Regression tests for the Paper VII candidate and its evidence boundary."""

from __future__ import annotations

import copy
import json
from pathlib import Path
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "validation"))
import release_v3 as release
from replay_v3_exact import compare_certificate
from replay_v3_lean import module_order


class CandidateTests(unittest.TestCase):
    def setUp(self):
        self.directory = TemporaryDirectory(prefix="paper7-regression-")
        self.addCleanup(self.directory.cleanup)
        self.root = Path(self.directory.name)
        for name in release.inventory() | {release.MANIFEST}:
            path = self.root / name
            path.parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(release.ROOT / name, path)

    def verify(self):
        return release.verify(self.root, check_git=False)

    def test_candidate_passes(self):
        self.assertGreater(self.verify(), 53)

    def test_control_change_rejected_even_with_unchanged_results(self):
        path = self.root / release.CONTROL
        path.write_bytes(path.read_bytes() + b"\n# altered implementation\n")
        with self.assertRaisesRegex(ValueError, "candidate digest drift"):
            self.verify()

    def test_lean_source_change_rejected(self):
        path = self.root / release.LEAN / "Paper7/Abstract.lean"
        path.write_bytes(path.read_bytes() + b"\n-- changed\n")
        with self.assertRaisesRegex(ValueError, "candidate digest drift"):
            self.verify()

    def test_missing_or_extra_source_rejected(self):
        path = self.root / release.LEAN / "Unexpected.lean"
        path.write_text("import Paper7\n", encoding="utf-8")
        with self.assertRaisesRegex(ValueError, "file-set differs"):
            self.verify()

    def test_reader_change_rejected(self):
        path = self.root / release.PDF
        path.write_bytes(path.read_bytes() + b"\n% modified\n")
        with self.assertRaisesRegex(ValueError, "candidate digest drift"):
            self.verify()

    def test_unrelated_shared_builder_change_not_pinned_to_live_tree(self):
        path = self.root / "papers/tex/_build.py"
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text("# later unrelated reader pipeline\n", encoding="utf-8")
        self.verify()

    def test_runtime_cleanup_does_not_touch_retained_evidence(self):
        path = release.runtime(self.root) / "acceptance.run.json"
        release.write(path, {"status": "old PASS must not survive"})
        retained = (self.root / release.CERTIFICATE).read_bytes()
        release.clear_ci(self.root)
        self.assertFalse(path.exists())
        self.assertEqual(retained, (self.root / release.CERTIFICATE).read_bytes())
        self.verify()

    def test_absent_runner_evidence_cannot_pass(self):
        with self.assertRaises(OSError):
            release.verify_fresh(self.root)

    def test_fake_lean_success_rejected(self):
        candidate = release.read(self.root, release.MANIFEST)
        with self.assertRaises((KeyError, ValueError)):
            release.check_lean({"status": "PASS_STRICT_PAPER7_V3_REPLAY"}, self.root, candidate)

    def test_full_audit_required_and_sorry_ax_rejected(self):
        names = release.audit_targets(self.root)
        good = "\n".join(f"'{name}' depends on axioms: [propext, Classical.choice, Quot.sound]" for name in names)
        self.assertEqual(len(release.audit_records(good, names)), 53)
        with self.assertRaisesRegex(ValueError, "exactly the 53"):
            release.audit_records("\n".join(good.splitlines()[:-1]), names)
        with self.assertRaisesRegex(ValueError, "unexpected axiom"):
            release.audit_records(good.replace("[propext,", "[sorryAx,", 1), names)

    def test_exact_comparison_ignores_only_timings_and_provenance(self):
        retained = release.read(self.root, release.CERTIFICATE)
        fresh = copy.deepcopy(retained)
        fresh["timings_seconds"] = {"total": 1}
        fresh["provenance"] = {"new": "runtime provenance"}
        compare_certificate(fresh, retained)
        fresh["full_family_routes"]["exact_zero_routes"] += 1
        with self.assertRaisesRegex(ValueError, "certificate mathematics differs"):
            compare_certificate(fresh, retained)

    def test_module_order_covers_entire_source_closure(self):
        candidate = release.read(self.root, release.MANIFEST)
        order = module_order(candidate, self.root)
        self.assertEqual(len(order), 34)
        self.assertLess(order.index("Paper3.RubikObstructions"), order.index("Paper7.RubikSkew"))
        self.assertLess(order.index("Paper7"), order.index("Paper7AxiomAudit"))

    def test_optimized_exact_control_rejected_before_writing(self):
        destination = self.root / "output/rejected-optimized"
        result = subprocess.run([sys.executable, "-O", "-B", str(release.ROOT / release.CONTROL),
                                 "--output-dir", str(destination)],
                                cwd=release.ROOT, capture_output=True, text=True,
                                encoding="utf-8", errors="replace")
        self.assertNotEqual(result.returncode, 0)
        self.assertIn("run without -O", result.stderr)
        self.assertFalse(destination.exists())

    def test_unsafe_archive_paths_rejected(self):
        for name in ("", "../outside", "/absolute", "C:/private", "a\\b", "a/../b"):
            with self.subTest(name=name), self.assertRaises(ValueError):
                release.safe_name(name)


if __name__ == "__main__":
    unittest.main()

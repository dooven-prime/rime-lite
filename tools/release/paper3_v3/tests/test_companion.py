"""Regression checks for the standalone archive, separate from frozen candidate tests."""

from __future__ import annotations

import hashlib
import importlib.util
import json
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch
import zipfile


BASE = Path(__file__).resolve().parents[1]
ROOT = BASE.parents[2]
ZIP = ROOT / "output/releases/Paper_III_v3.0_Lean_Companion.zip"


def load(name):
    spec = importlib.util.spec_from_file_location(name, BASE / f"{name}.py")
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


package = load("package_companion")
replay = load("replay_companion_v3")


class CompanionTests(unittest.TestCase):
    def setUp(self):
        self.temp = self.enterContext(TemporaryDirectory(prefix="paper3-companion-test-"))
        self.root = Path(self.temp)
        with zipfile.ZipFile(ZIP) as archive:
            archive.extractall(self.root)
        self.enterContext(patch.object(replay, "ROOT", self.root))
        self.enterContext(patch.object(replay, "LEAN", self.root / replay.PACKAGE / "lean"))
        self.manifest = json.loads((self.root / replay.COMPANION).read_bytes())
        self.provenance = json.loads((self.root / replay.PROVENANCE).read_bytes())

    def test_exact_archive_members_and_no_paper(self):
        with zipfile.ZipFile(ZIP) as archive:
            names = archive.namelist()
        self.assertEqual(len(names), 39)
        self.assertEqual(len(set(names)), len(names))
        self.assertEqual(sum(name.endswith(".lean") for name in names), 29)
        self.assertFalse(any(name.startswith("papers/") or name.endswith((".pdf", ".olean", ".ilean"))
                             or "/.lake/" in name for name in names))
        self.assertEqual(len(replay.verify()["files"]), 38)

    def test_pdf_is_only_a_separate_identity(self):
        self.assertEqual(self.manifest["separate_paper"]["doi"], "10.5281/zenodo.25516456")
        self.assertFalse(self.manifest["separate_paper"]["included"])
        self.assertEqual(self.manifest["source_commit"], package.COMMIT)

    def test_all_distributed_proofs_match_tagged_git_objects(self):
        for name, expected in self.provenance["lean"]["files"].items():
            actual = hashlib.sha256(package.frozen(name)).hexdigest()
            self.assertEqual(actual, expected, name)

    def test_modified_proof_rejected(self):
        path = self.root / replay.PACKAGE / "lean/Paper3.lean"
        path.write_bytes(path.read_bytes() + b"\n-- tamper\n")
        with self.assertRaisesRegex(ValueError, "digest drift"):
            replay.verify()

    def test_modified_configuration_rejected(self):
        path = self.root / replay.PACKAGE / "lean/lakefile.toml"
        path.write_bytes(path.read_bytes() + b"\n-- changed\n")
        with self.assertRaisesRegex(ValueError, "digest drift"):
            replay.verify()

    def test_extra_file_rejected(self):
        (self.root / "extra.md").write_text("not bound", encoding="ascii")
        with self.assertRaisesRegex(ValueError, "file-set differs"):
            replay.verify()

    def test_missing_source_rejected(self):
        (self.root / replay.PACKAGE / "lean/Paper3.lean").unlink()
        with self.assertRaisesRegex(ValueError, "file-set differs"):
            replay.verify()

    def test_runtime_receipts_do_not_invalidate_sources(self):
        output = self.root / "output"
        output.mkdir()
        (output / "test.run.json").write_text("{}", encoding="ascii")
        cache = replay.LEAN / ".lake/build/lib/lean"
        cache.mkdir(parents=True)
        (cache / "Paper3.olean").write_bytes(b"runtime output")
        replay.verify()

    def test_undeclared_lake_directory_is_not_ignored(self):
        extra = self.root / "other/.lake"
        extra.mkdir(parents=True)
        (extra / "unbound.lean").write_text("-- extra", encoding="ascii")
        with self.assertRaisesRegex(ValueError, "file-set differs"):
            replay.verify()

    def test_audit_rejects_native_or_custom_axioms_and_missing_records(self):
        targets = self.provenance["lean"]["audit_targets"]
        valid = "\n".join(f"'{name}' depends on axioms: [propext, Classical.choice, Quot.sound]"
                          for name in targets)
        self.assertEqual(len(replay.audit_records(valid, targets)), 63)
        for forbidden in ("sorryAx", "Lean.ofReduceBool", "customAxiom"):
            with self.subTest(forbidden=forbidden), self.assertRaisesRegex(ValueError, "unexpected axiom"):
                replay.audit_records(valid.replace("propext", forbidden, 1), targets)
        with self.assertRaisesRegex(ValueError, "exactly the 63"):
            replay.audit_records(valid.split("\n", 1)[1], targets)
        with self.assertRaisesRegex(ValueError, "exactly the 63"):
            replay.audit_records(valid + "\n" + valid.split("\n")[0], targets)

    def test_serial_order_covers_all_29_modules(self):
        order = replay.module_order(self.provenance)
        self.assertEqual(len(order), 29)
        self.assertEqual(len(set(order)), 29)
        self.assertLess(order.index("Paper2.Interface"), order.index("Paper3.RubikObstructions"))
        self.assertLess(order.index("Paper3"), order.index("Paper3AxiomAudit"))

    def test_paths_reject_traversal(self):
        for name in ("../outside", "/absolute", "C:/absolute", "x\\y", ""):
            with self.subTest(name=name), self.assertRaises(ValueError):
                package.safe_path(name)

    def test_optimized_interpreter_still_rejects_tampering(self):
        command = [sys.executable, "-O", "-B", str(self.root / replay.PACKAGE /
                    "validation/replay_companion_v3.py"), "--verify-only"]
        result = subprocess.run(command, cwd=self.root, capture_output=True, text=True)
        self.assertEqual(result.returncode, 0, result.stderr)
        path = self.root / replay.PACKAGE / "lean/Paper3.lean"
        path.write_bytes(path.read_bytes() + b"\n-- changed\n")
        result = subprocess.run(command, cwd=self.root, capture_output=True, text=True)
        self.assertNotEqual(result.returncode, 0)
        self.assertIn("digest drift", result.stderr)

    def test_tag_failure_cannot_leave_old_success_receipts(self):
        destination = self.root / "output/test.zip"
        destination.parent.mkdir()
        for suffix in (".extraction.json", ".lean.run.json", ".zip.sha256"):
            destination.with_suffix(suffix).write_text("old success", encoding="ascii")
        with patch.object(package, "ROOT", self.root), patch.object(
                package, "check_tag", side_effect=ValueError("wrong tag")):
            with self.assertRaisesRegex(ValueError, "wrong tag"):
                package.package(destination)
        self.assertFalse(any(destination.with_suffix(suffix).exists()
                             for suffix in (".extraction.json", ".lean.run.json", ".zip.sha256")))


if __name__ == "__main__":
    unittest.main()

"""Protect frozen reader/source identities and isolate runner evidence from retained local results."""

import copy
import json
from pathlib import Path
import shutil
import sys
from tempfile import TemporaryDirectory
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "validation"))
import release_v3 as gate


class CandidateChecks(unittest.TestCase):
    def setUp(self):
        self.temp = TemporaryDirectory(prefix="paper2-v3-candidate-")
        self.addCleanup(self.temp.cleanup)
        self.root = Path(self.temp.name)
        self.candidate = gate.read(gate.ROOT, gate.CANDIDATE)
        for name in set(self.candidate["files"]) | {gate.CANDIDATE}:
            path = self.root / name
            path.parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(gate.ROOT / name, path)

    def test_candidate_does_not_need_private_research_material(self):
        self.assertGreater(gate.verify(self.root, check_git=False), 50)

    def test_changed_ep_implementation_is_rejected_even_if_the_result_is_unchanged(self):
        path = self.root / "experiments/paper2/validation/check_ep_algebra_v3.py"
        path.write_bytes(path.read_bytes() + b"\n# changed\n")
        with self.assertRaisesRegex(ValueError, "candidate digest drift"):
            gate.verify(self.root, check_git=False)

    def test_changed_pdf_is_rejected(self):
        path = self.root / gate.PDF
        path.write_bytes(path.read_bytes() + b" ")
        with self.assertRaisesRegex(ValueError, "candidate digest drift"):
            gate.verify(self.root, check_git=False)

    def test_mutable_global_build_files_are_not_current_byte_inputs(self):
        for name in gate.SHARED | {".gitattributes", ".github/.gitattributes"}:
            path = self.root / name
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_bytes(b"Later unrelated global maintenance.\n")
        gate.verify(self.root, check_git=False)

    def test_pdf_only_publication_cannot_silently_become_a_lean_archive(self):
        self.candidate["publication_package"]["lean_archive"] = True
        gate.write(self.root / gate.CANDIDATE, self.candidate)
        with self.assertRaisesRegex(ValueError, "publication contract"):
            gate.verify(self.root, check_git=False)

    def test_committed_local_receipts_are_not_runner_receipts(self):
        with self.assertRaisesRegex(ValueError, "runner receipt path differs"):
            gate.verify_fresh(self.root, self.root / gate.LEAN, self.root / gate.EP)

    def test_clear_ci_does_not_touch_retained_evidence(self):
        retained = (self.root / gate.LEAN).read_bytes()
        path = gate.runtime(self.root)
        path.mkdir(parents=True)
        for name in gate.RUNTIME_NAMES:
            (path / name).write_text("stale PASS", encoding="utf-8")
        gate.clear_ci(self.root)
        self.assertTrue(all(not (path / name).exists() for name in gate.RUNTIME_NAMES))
        self.assertEqual((self.root / gate.LEAN).read_bytes(), retained)

    def mock_runner_results(self):
        path = gate.runtime(self.root)
        path.mkdir(parents=True)
        fresh = copy.deepcopy(gate.read(self.root, gate.LEAN))
        fresh["lean_version"] = (
            "Lean (version 4.33.0, x86_64-unknown-linux-gnu, "
            "commit d8b18978322de05a8f3dba51ef03cf5461676c17, Release)")
        fresh["local_build_cache_present_at_start"] = False
        audit = "\n".join(
            f"'{row['declaration']}' depends on axioms: [{', '.join(row['axioms'])}]"
            if row["axioms"] else f"'{row['declaration']}' does not depend on any axioms"
            for row in fresh["audited_declarations"])
        for suffix, content, key in ((".build.log", "Build completed successfully.\n", "build_log_sha256"),
                                     (".audit.log", audit, "audit_log_sha256")):
            target = (path / "lean.run.json").with_suffix(suffix)
            target.write_text(content, encoding="utf-8", newline="\n")
            fresh[key] = gate.sha(target.read_bytes())
        gate.write(path / "lean.run.json", fresh)
        gate.write(path / "ep.run.json", gate.read(self.root, gate.EP))
        return path

    def test_linux_runner_can_differ_only_in_platform_and_cache_state(self):
        path = self.mock_runner_results()
        result = gate.verify_fresh(self.root, path / "lean.run.json", path / "ep.run.json")
        self.assertEqual(result["audit_count"], 81)

    def test_runner_log_tampering_is_rejected(self):
        path = self.mock_runner_results()
        (path / "lean.run.audit.log").write_text("stale or incomplete output", encoding="utf-8")
        with self.assertRaisesRegex(ValueError, "runner Lean log binding differs"):
            gate.verify_fresh(self.root, path / "lean.run.json", path / "ep.run.json")


if __name__ == "__main__":
    unittest.main()

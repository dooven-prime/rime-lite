"""Reject stale evidence and incomplete audits without claiming a real Lean replay."""

from pathlib import Path
import os
import shutil
import sys
from tempfile import TemporaryDirectory
from types import SimpleNamespace
import unittest
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "validation"))
import release_v2 as gate
import replay_controls as controls
import replay_lean as replay


class AuditChecks(unittest.TestCase):
    def setUp(self):
        self.targets = replay.audit_targets()
        self.lines = [f"'{name}' depends on axioms: [propext]" for name in self.targets]

    def test_complete_allowed_audit(self):
        self.assertEqual(len(replay.audit_records("\n".join(self.lines), self.targets)), 51)
        self.assertIn("Paper20.all_38_null_pairs_all_depth_zero", self.targets)
        self.assertIn("Paper20.route_S7_to_S8_active", self.targets)
        self.assertIn("Paper20.rubik_active_depth_profile", self.targets)

    def test_missing_declaration_is_rejected(self):
        with self.assertRaisesRegex(ValueError, "exactly the 51"):
            replay.audit_records("\n".join(self.lines[:-1]), self.targets)

    def test_unknown_constant_output_is_not_acceptance(self):
        with self.assertRaisesRegex(ValueError, "exactly the 51"):
            replay.audit_records("error: Unknown constant 'Paper20.missing'", self.targets)

    def test_sorry_axiom_is_rejected(self):
        self.lines[0] = self.lines[0].replace("propext", "sorryAx")
        with self.assertRaisesRegex(ValueError, "unexpected axiom"):
            replay.audit_records("\n".join(self.lines), self.targets)

    def test_duplicate_or_reordered_audit_is_rejected(self):
        self.lines[1] = self.lines[0]
        with self.assertRaisesRegex(ValueError, "exactly the 51"):
            replay.audit_records("\n".join(self.lines), self.targets)


class ControlRunnerChecks(unittest.TestCase):
    def test_children_keep_assertions_enabled(self):
        for command in controls.COMMANDS:
            self.assertNotIn("-O", command)
            self.assertNotIn("-OO", command)

    def test_failure_retains_diagnostics_but_not_a_pass_receipt(self):
        with TemporaryDirectory(prefix="paper20-control-failure-") as temporary:
            output = Path(temporary)
            target = output / "controls.run.json"
            target.write_text('{"status": "STALE_PASS"}', encoding="utf-8")
            failed = SimpleNamespace(returncode=1, stdout="controlled failure\n", stderr="")
            with (
                patch.object(controls, "runtime", return_value=output),
                patch.object(controls, "verify"),
                patch.object(controls, "read", return_value={}),
                patch.object(controls.subprocess, "run", return_value=failed) as run,
                patch.dict(os.environ, {"PYTHONOPTIMIZE": "2"}),
            ):
                with self.assertRaisesRegex(ValueError, "retained control failed"):
                    controls.main()
            self.assertFalse(target.exists())
            self.assertIn("controlled failure", target.with_suffix(".log").read_text(encoding="utf-8"))
            self.assertNotIn("PYTHONOPTIMIZE", run.call_args.kwargs["env"])


class CandidateChecks(unittest.TestCase):
    def setUp(self):
        self.temp = TemporaryDirectory(prefix="paper20-v2-candidate-")
        self.addCleanup(self.temp.cleanup)
        self.root = Path(self.temp.name)
        self.candidate = gate.read(gate.ROOT, gate.CANDIDATE)
        for name in set(self.candidate["files"]) | {gate.CANDIDATE}:
            path = self.root / name
            path.parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(gate.ROOT / name, path)
        subprocess_git = __import__("subprocess")
        subprocess_git.check_call(["git", "init"], cwd=self.root, stdout=subprocess_git.DEVNULL)
        subprocess_git.check_call(
            ["git", "fetch", "--depth=1", str(gate.ROOT), f"refs/tags/{gate.RELEASE_REF}:refs/tags/{gate.RELEASE_REF}"],
            cwd=self.root,
            stdout=subprocess_git.DEVNULL,
            stderr=subprocess_git.DEVNULL,
        )

    def test_candidate_verification_does_not_claim_full_lean_acceptance(self):
        self.assertGreater(gate.verify(self.root), 40)
        self.assertEqual(self.candidate["local_lean_acceptance"], "NOT_RUN")
        self.assertFalse((gate.runtime(self.root) / "lean.run.json").exists())

    def test_changed_pdf_is_rejected(self):
        path = self.root / gate.PDF
        path.write_bytes(path.read_bytes() + b" ")
        with self.assertRaisesRegex(ValueError, "candidate digest drift"):
            gate.verify(self.root)

    def test_changed_formalization_map_is_rejected(self):
        path = self.root / gate.PACKAGE / "FORMALIZATION_MAP.v2.md"
        path.write_bytes(path.read_bytes() + b"\n")
        with self.assertRaisesRegex(ValueError, "candidate digest drift"):
            gate.verify(self.root)

    def test_changed_historical_receipt_is_rejected(self):
        path = self.root / gate.RECEIPT
        path.write_bytes(path.read_bytes() + b" ")
        with self.assertRaisesRegex(ValueError, "candidate digest drift"):
            gate.verify(self.root)

    def test_publication_package_is_pdf_only(self):
        self.assertEqual(
            self.candidate["publication_package"],
            {"kind": "PDF_ONLY", "pdf": gate.PDF, "lean_archive": False},
        )
        self.assertEqual(
            self.candidate["formalization_entrypoint"],
            f"{gate.PACKAGE}/FORMALIZATION_MAP.v2.md",
        )


if __name__ == "__main__":
    unittest.main()

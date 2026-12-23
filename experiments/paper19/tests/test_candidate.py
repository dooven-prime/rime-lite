"""Reject stale evidence and incomplete audits without claiming a real Lean replay."""

from pathlib import Path
import shutil
import sys
from tempfile import TemporaryDirectory
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "validation"))
import release_v1 as gate
import replay_lean as replay


class AuditChecks(unittest.TestCase):
    def setUp(self):
        self.targets = replay.audit_targets()
        self.lines = [f"'{name}' depends on axioms: [propext]" for name in self.targets]

    def test_complete_allowed_audit(self):
        self.assertEqual(len(replay.audit_records("\n".join(self.lines), self.targets)), 116)
        self.assertIn("TransportCoarseGraining.rubikK_detailed_balance'", self.targets)

    def test_missing_declaration_is_rejected(self):
        with self.assertRaisesRegex(ValueError, "exactly the 116"):
            replay.audit_records("\n".join(self.lines[:-1]), self.targets)

    def test_unknown_constant_output_is_not_acceptance(self):
        with self.assertRaisesRegex(ValueError, "exactly the 116"):
            replay.audit_records("error: Unknown constant 'TransportCoarseGraining.missing'", self.targets)

    def test_sorry_axiom_is_rejected(self):
        self.lines[0] = self.lines[0].replace("propext", "sorryAx")
        with self.assertRaisesRegex(ValueError, "unexpected axiom"):
            replay.audit_records("\n".join(self.lines), self.targets)

    def test_duplicate_or_reordered_audit_is_rejected(self):
        self.lines[1] = self.lines[0]
        with self.assertRaisesRegex(ValueError, "exactly the 116"):
            replay.audit_records("\n".join(self.lines), self.targets)


class CandidateChecks(unittest.TestCase):
    def setUp(self):
        self.temp = TemporaryDirectory(prefix="paper19-v1-candidate-")
        self.addCleanup(self.temp.cleanup)
        self.root = Path(self.temp.name)
        self.candidate = gate.read(gate.ROOT, gate.CANDIDATE)
        for name in set(self.candidate["files"]) | {gate.CANDIDATE}:
            path = self.root / name
            path.parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(gate.ROOT / name, path)

    def test_candidate_verification_does_not_claim_full_lean_acceptance(self):
        self.assertGreater(gate.verify(self.root), 40)
        self.assertEqual(self.candidate["local_lean_acceptance"], "NOT_RUN")
        self.assertFalse((gate.runtime(self.root) / "lean.run.json").exists())

    def test_changed_pdf_is_rejected(self):
        path = self.root / gate.PDF
        path.write_bytes(path.read_bytes() + b" ")
        with self.assertRaisesRegex(ValueError, "candidate digest drift"):
            gate.verify(self.root)

    def test_changed_control_is_rejected(self):
        path = self.root / gate.CONTROL
        path.write_bytes(path.read_bytes() + b"\n# changed\n")
        with self.assertRaisesRegex(ValueError, "candidate digest drift"):
            gate.verify(self.root)

    def test_changed_formalization_map_is_rejected(self):
        path = self.root / gate.PACKAGE / "FORMALIZATION_MAP.md"
        path.write_bytes(path.read_bytes() + b"\n")
        with self.assertRaisesRegex(ValueError, "candidate digest drift"):
            gate.verify(self.root)

    def test_publication_package_is_pdf_only(self):
        self.assertEqual(
            self.candidate["publication_package"],
            {"kind": "PDF_ONLY", "pdf": gate.PDF, "lean_archive": False},
        )
        self.assertEqual(self.candidate["formalization_entrypoint"], f"{gate.PACKAGE}/FORMALIZATION_MAP.md")


if __name__ == "__main__":
    unittest.main()

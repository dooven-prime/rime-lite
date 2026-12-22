"""Check that editorial work cannot silently change the fixed proof intake."""

import json
from pathlib import Path
import shutil
import sys
from tempfile import TemporaryDirectory
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "validation"))
from validate_sources_v3 import MANIFEST, ROOT, verify


class SourceIntakeTests(unittest.TestCase):
    def setUp(self):
        self.temp = TemporaryDirectory(prefix="paper4-v3-intake-")
        self.addCleanup(self.temp.cleanup)
        self.root = Path(self.temp.name)
        self.record = json.loads((ROOT / MANIFEST).read_bytes())
        legacy = {self.record["legacy_relocations"].get(name, name)
                  for name in self.record["unchanged_legacy_inputs"]}
        names = set(self.record["files"]) | legacy | set(self.record["historical_reader_additions"]) | {MANIFEST}
        for name in names:
            target = self.root / name
            target.parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(ROOT / name, target)

    def test_standalone_sources_without_original_research_workspace(self):
        self.assertEqual(verify(self.root, check_git=False)["lean_modules"], 29)

    def test_changed_paper4_proof_is_rejected(self):
        path = self.root / "experiments/paper4/lean/Paper4/Interp.lean"
        path.write_bytes(path.read_bytes() + b"\n-- changed\n")
        with self.assertRaisesRegex(ValueError, "intake byte drift"):
            verify(self.root, check_git=False)

    def test_changed_paper2_dependency_is_rejected(self):
        path = self.root / "experiments/paper4/lean/Paper2/Interface.lean"
        path.write_bytes(path.read_bytes() + b"\n-- changed\n")
        with self.assertRaisesRegex(ValueError, "intake byte drift"):
            verify(self.root, check_git=False)

    def test_editorial_work_does_not_rebind_proofs(self):
        path = self.root / "papers/paper4/Paper IV.md"
        path.write_bytes(path.read_bytes() + b"\nEditorial revision.\n")
        verify(self.root, check_git=False)
        with self.assertRaisesRegex(ValueError, "intake byte drift"):
            verify(self.root, check_git=False, editorial_baseline=True)

    def test_proof_cannot_be_reclassified_as_editable_prose(self):
        self.record["files"]["experiments/paper4/lean/Paper4/Interp.lean"]["role"] = "editable_manuscript"
        (self.root / MANIFEST).write_text(json.dumps(self.record), encoding="utf-8")
        with self.assertRaisesRegex(ValueError, "source role differs"):
            verify(self.root, check_git=False)

    def test_duplicate_shared_base_is_rejected(self):
        path = self.root / "experiments/paper4/lean/Paper4/Joint.lean"
        path.write_text("import Paper2.Joint\n", encoding="utf-8")
        with self.assertRaisesRegex(ValueError, "missing or extra"):
            verify(self.root, check_git=False)

    def test_changed_dependency_configuration_is_rejected(self):
        path = self.root / "experiments/paper4/lean/lakefile.toml"
        path.write_bytes(path.read_bytes() + b"\n# changed\n")
        with self.assertRaisesRegex(ValueError, "intake byte drift"):
            verify(self.root, check_git=False)

    def test_intake_cannot_claim_a_fresh_build(self):
        self.record["lean"]["fresh_build"] = "PASS"
        (self.root / MANIFEST).write_text(json.dumps(self.record), encoding="utf-8")
        with self.assertRaisesRegex(ValueError, "not a fresh acceptance"):
            verify(self.root, check_git=False)

    def test_legacy_numerical_observation_is_preserved(self):
        path = self.root / "experiments/paper4/results/rubik_joint_spectrum_registration.observation.json"
        path.write_bytes(path.read_bytes() + b" ")
        with self.assertRaisesRegex(ValueError, "legacy input drift"):
            verify(self.root, check_git=False)

    def test_renamed_v2_1_reader_keeps_its_historical_bytes(self):
        path = self.root / "papers/paper4/paper4_v2.1_arxiv.pdf"
        path.write_bytes(path.read_bytes() + b" ")
        with self.assertRaisesRegex(ValueError, "legacy input drift"):
            verify(self.root, check_git=False)

    def test_user_supplied_historical_readers_are_preserved(self):
        path = self.root / "papers/paper4/paper4_v1_arxiv.pdf"
        path.write_bytes(path.read_bytes() + b" ")
        with self.assertRaisesRegex(ValueError, "historical reader drift"):
            verify(self.root, check_git=False)


if __name__ == "__main__":
    unittest.main()

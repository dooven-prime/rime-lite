"""Protect the intake boundary while leaving the next editorial pass editable."""

import json
from pathlib import Path
import shutil
import sys
from tempfile import TemporaryDirectory
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "validation"))
from validate_sources_v3 import MANIFEST, ROOT, verify


class IntakeChecks(unittest.TestCase):
    def setUp(self):
        self.temp = TemporaryDirectory(prefix="paper2-v3-intake-")
        self.addCleanup(self.temp.cleanup)
        self.root = Path(self.temp.name)
        self.record = json.loads((ROOT / MANIFEST).read_bytes())
        legacy = {self.record["legacy_relocations"].get(name, name)
                  for name in self.record["unchanged_legacy_inputs"]}
        names = set(self.record["files"]) | legacy | set(self.record["historical_reader_additions"]) | {MANIFEST}
        for name in names:
            path = self.root / name
            path.parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(ROOT / name, path)

    def test_current_sources_without_original_research_workspace(self):
        self.assertEqual(verify(self.root, check_git=False)["lean_modules"], 24)

    def test_changed_proof_is_rejected(self):
        path = self.root / "experiments/paper2/lean/Paper2/Joint.lean"
        path.write_bytes(path.read_bytes() + b"\n-- changed\n")
        with self.assertRaisesRegex(ValueError, "intake byte drift"):
            verify(self.root, check_git=False)

    def test_editorial_work_does_not_rebind_proof_sources(self):
        path = self.root / "papers/paper2/Paper II.md"
        path.write_bytes(path.read_bytes() + b"\nEditorial revision.\n")
        verify(self.root, check_git=False)
        with self.assertRaisesRegex(ValueError, "intake byte drift"):
            verify(self.root, check_git=False, editorial_baseline=True)

    def test_proof_cannot_be_reclassified_as_editable_prose(self):
        self.record["files"]["experiments/paper2/lean/Paper2/Joint.lean"]["role"] = "editable_manuscript"
        (self.root / MANIFEST).write_text(json.dumps(self.record), encoding="utf-8")
        with self.assertRaisesRegex(ValueError, "source role differs"):
            verify(self.root, check_git=False)

    def test_extra_module_is_rejected(self):
        (self.root / "experiments/paper2/lean/Paper4.lean").write_text("import Mathlib\n")
        with self.assertRaisesRegex(ValueError, "missing or extra"):
            verify(self.root, check_git=False)

    def test_source_manifest_cannot_claim_a_fresh_build(self):
        self.record["lean"]["fresh_build"] = "PASS"
        (self.root / MANIFEST).write_text(json.dumps(self.record), encoding="utf-8")
        with self.assertRaisesRegex(ValueError, "not a fresh acceptance"):
            verify(self.root, check_git=False)

    def test_existing_numerical_result_cannot_be_silently_replaced(self):
        path = self.root / "experiments/paper2/results/direct_transport.json"
        path.write_bytes(path.read_bytes() + b" ")
        with self.assertRaisesRegex(ValueError, "legacy numerical/input drift"):
            verify(self.root, check_git=False)

    def test_renamed_v2_reader_keeps_its_historical_digest(self):
        path = self.root / "papers/paper2/paper2_v2_arxiv.pdf"
        path.write_bytes(path.read_bytes() + b" ")
        with self.assertRaisesRegex(ValueError, "legacy numerical/input drift"):
            verify(self.root, check_git=False)

    def test_user_supplied_v1_reader_is_preserved(self):
        path = self.root / "papers/paper2/paper2_v1_arxiv.pdf"
        path.write_bytes(path.read_bytes() + b" ")
        with self.assertRaisesRegex(ValueError, "historical reader drift"):
            verify(self.root, check_git=False)


if __name__ == "__main__":
    unittest.main()

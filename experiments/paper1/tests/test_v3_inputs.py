"""Focused rejection checks for source extraction and runtime-output boundaries."""

import json
from pathlib import Path
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory
import unittest
from unittest import mock

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "validation"))
from validate_v3_inputs import MANIFEST, ROOT, verify
from replay_v3_lean import audit_records, receipt_destination
import capture_v3_reader
import build_v3_reader


class ExtractionChecks(unittest.TestCase):
    def setUp(self):
        self.temporary = TemporaryDirectory(prefix="paper1-v3-inputs-")
        self.addCleanup(self.temporary.cleanup)
        self.root = Path(self.temporary.name)
        manifest = json.loads((ROOT / MANIFEST).read_bytes())
        for relative in (set(manifest["files"]) | set(manifest["unchanged_base_files"]) |
                         set(manifest["reader_inputs"]) | {MANIFEST}):
            actual = manifest.get("retained_file_relocations", {}).get(relative, relative)
            target = self.root / actual
            target.parent.mkdir(parents=True, exist_ok=True)
            expected = manifest["reader_inputs"].get(relative)
            if expected and not relative.startswith(("experiments/paper1/", "papers/paper1/", "figures/paper1/")):
                target.write_bytes(subprocess.check_output(
                    ["git", "show", f"{manifest['base_commit']}:{relative}"], cwd=ROOT))
            else:
                shutil.copyfile(ROOT / actual, target)

    def test_intact_extraction(self):
        self.assertEqual(len(verify(self.root)["files"]), 25)

    def test_reader_edit_does_not_change_proof_input_identity(self):
        manuscript = self.root / "papers/paper1/Paper I.md"
        manuscript.write_bytes(manuscript.read_bytes() + b"\nReader edit.\n")
        with self.assertRaisesRegex(ValueError, "reader input digest drift"):
            verify(self.root)
        self.assertEqual(verify(self.root, proofs_only=True)["version"], "3.0")

    def test_changed_proof_is_rejected(self):
        path = self.root / "experiments/paper1/lean/RubikSpectralCert/Paper1Interface.lean"
        path.write_bytes(path.read_bytes() + b"\n-- edited\n")
        with self.assertRaisesRegex(ValueError, "input digest drift"):
            verify(self.root)

    def test_changed_census_asset_is_rejected(self):
        path = self.root / "figures/paper1/fig1_spectral_collapse_v3.pdf"
        path.write_bytes(path.read_bytes() + b"\nchanged figure\n")
        with self.assertRaisesRegex(ValueError, "reader input digest drift"):
            verify(self.root)

    def test_census_asset_cannot_be_removed_from_inventory(self):
        path = self.root / MANIFEST
        record = json.loads(path.read_bytes())
        record["reader_inputs"].pop("figures/paper1/fig1_spectral_collapse_v3.pdf")
        path.write_text(json.dumps(record), encoding="utf-8")
        with self.assertRaisesRegex(ValueError, "reader source inventory"):
            verify(self.root)

    def test_reader_pdf_has_an_explicit_version(self):
        profile = json.loads((self.root / "experiments/paper1/reader-profile.v3.json").read_bytes())
        self.assertEqual(profile["pdf_name"], "paper1_v3_arxiv.pdf")

    def test_reader_capture_cannot_refresh_a_changed_proof(self):
        manifest = self.root / MANIFEST
        original = manifest.read_bytes()
        path = self.root / "experiments/paper1/lean/RubikSpectralCert/Paper1Interface.lean"
        path.write_bytes(path.read_bytes() + b"\n-- edited\n")
        with mock.patch.object(capture_v3_reader, "ROOT", self.root):
            with self.assertRaisesRegex(ValueError, "refusing to refresh changed proof"):
                capture_v3_reader.main()
        self.assertEqual(manifest.read_bytes(), original)

    def test_reader_proof_adapter_restores_shared_function_on_failure(self):
        raw = self.root / "raw.tex"
        raw.write_text("Plain test input.\n", encoding="utf-8")
        original = build_v3_reader._postprocess.end_here
        target = {"tex": str(raw), "arxiv": str(self.root / "processed.tex"), "title": "Test"}
        with mock.patch.object(build_v3_reader._postprocess, "process", side_effect=ValueError("test stop")):
            with self.assertRaisesRegex(ValueError, "test stop"):
                build_v3_reader.postprocess_proofs(target, 0)
        self.assertIs(build_v3_reader._postprocess.end_here, original)

    def test_extra_lean_file_is_rejected(self):
        (self.root / "experiments/paper1/lean/Unexpected.lean").write_text("import Mathlib\n")
        with self.assertRaisesRegex(ValueError, "extra project files"):
            verify(self.root)

    def test_original_pdf_stays_unchanged(self):
        manifest = json.loads((self.root / MANIFEST).read_bytes())
        relative = manifest.get("retained_file_relocations", {}).get(
            "papers/paper1/paper1_arxiv.pdf", "papers/paper1/paper1_arxiv.pdf")
        path = self.root / relative
        path.write_bytes(b"not the previous PDF")
        with self.assertRaisesRegex(ValueError, "retained earlier input changed"):
            verify(self.root)

    def test_proof_verification_does_not_require_paper_files(self):
        manifest = json.loads((self.root / MANIFEST).read_bytes())
        (self.root / "papers/paper1/Paper I.md").unlink()
        previous_pdf = manifest.get("retained_file_relocations", {}).get(
            "papers/paper1/paper1_arxiv.pdf", "papers/paper1/paper1_arxiv.pdf")
        (self.root / previous_pdf).unlink()
        self.assertEqual(verify(self.root, proofs_only=True)["version"], "3.0")

    def test_runtime_receipt_cannot_replace_manifest(self):
        with self.assertRaisesRegex(ValueError, "runtime receipts"):
            receipt_destination(ROOT / MANIFEST)

    def test_runtime_receipt_is_outside_inputs(self):
        self.assertEqual(receipt_destination(ROOT / "output/paper1-v3/test.json"),
                         ROOT / "output/paper1-v3/test.json")

    def test_missing_audit_target_is_rejected(self):
        expected = verify(self.root)["lean"]["audit_declarations"]
        stdout = "\n".join(f"'{name}' does not depend on any axioms" for name in expected[:-1])
        with self.assertRaisesRegex(ValueError, "exactly the declared 48"):
            audit_records(stdout, expected)

    def test_unexpected_axiom_is_rejected(self):
        expected = verify(self.root)["lean"]["audit_declarations"]
        stdout = "\n".join(f"'{name}' depends on axioms: [sorryAx]" for name in expected)
        with self.assertRaisesRegex(ValueError, "unexpected axiom"):
            audit_records(stdout, expected)


if __name__ == "__main__":
    unittest.main()

"""Focused rejection tests for the separated Paper L source package."""

import json
import hashlib
from pathlib import Path
import shutil
import sys
from tempfile import TemporaryDirectory
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "validation"))
from validate_sources import MANIFEST, PACKAGE, ROOT, verify


class SourceChecks(unittest.TestCase):
    def setUp(self):
        self.temp = TemporaryDirectory(prefix="paper50-sources-")
        self.addCleanup(self.temp.cleanup)
        self.root = Path(self.temp.name)
        self.record = json.loads((ROOT / MANIFEST).read_bytes())
        paths = set(self.record["files"]) | {MANIFEST, self.record["control"]["path"],
                f"{PACKAGE}/README.md", "papers/paper50/README.md",
                self.record["manuscript_origin"]["path"], "papers/paper50/references-v1.bib",
                "papers/paper50/paper50_v1_arxiv.pdf"}
        for name in paths:
            if name.startswith("papers/paper50/") and not (ROOT / name).is_file():
                continue
            target = self.root / name
            target.parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(ROOT / name, target)

    def verify(self):
        return verify(self.root, check_git=False,
                      reader_required=(ROOT / "papers/paper50/paper50_v1_arxiv.pdf").is_file())

    def test_intact_extraction_without_original_research_directory(self):
        record, modules = self.verify()
        self.assertEqual(len(record["files"]), 168)
        self.assertEqual(modules, 157)

    @unittest.skipUnless((ROOT / "papers/paper50/Paper L.md").is_file(), "reader materials are archived separately")
    def test_reader_edit_does_not_rebind_proof_sources(self):
        path = self.root / self.record["manuscript_origin"]["path"]
        path.write_bytes(path.read_bytes() + b"\nEditorial reader note.\n")
        record, _ = self.verify()
        self.assertEqual(record["files"], self.record["files"])

    def test_changed_local_proof_rejected(self):
        path = self.root / PACKAGE / "lean/ActualGrid.lean"
        path.write_bytes(path.read_bytes() + b"\n-- changed\n")
        with self.assertRaisesRegex(ValueError, "source digest drift"):
            self.verify()

    def test_changed_upstream_proof_rejected(self):
        path = self.root / PACKAGE / "lean/upstream/paper48/ActualSummary.lean"
        path.write_bytes(path.read_bytes() + b"\n-- changed\n")
        with self.assertRaisesRegex(ValueError, "source digest drift"):
            self.verify()

    def test_changed_paper_extension_rejected(self):
        path = self.root / PACKAGE / "lean/ComposableWitnessGeometry/ZeroSlackComparisonRank.lean"
        path.write_bytes(path.read_bytes() + b"\n-- changed extension\n")
        with self.assertRaisesRegex(ValueError, "source digest drift"):
            self.verify()

    def test_changed_lint_backport_rejected(self):
        path = self.root / PACKAGE / "lean/upstream/paper48/FusionLogCompression/M1Batch.lean"
        path.write_bytes(path.read_bytes() + b"\n-- changed backport\n")
        with self.assertRaisesRegex(ValueError, "source digest drift"):
            self.verify()

    def test_lint_suppression_not_allowed_as_backport(self):
        name = f"{PACKAGE}/lean/upstream/paper48/FusionLogCompression/M1Batch.lean"
        path = self.root / name
        data = path.read_bytes() + b"\nset_option linter.unusedSimpArgs false\n"
        path.write_bytes(data)
        self.record["files"][name].update(sha256=hashlib.sha256(data).hexdigest(), bytes=len(data))
        (self.root / MANIFEST).write_text(json.dumps(self.record), encoding="utf-8")
        with self.assertRaisesRegex(ValueError, "lint suppression is forbidden"):
            self.verify()

    def test_extra_lean_module_rejected(self):
        (self.root / PACKAGE / "lean/Unexpected.lean").write_text("import Mathlib\n")
        with self.assertRaisesRegex(ValueError, "missing or extra sources"):
            self.verify()

    def test_changed_build_path_rejected(self):
        path = self.root / PACKAGE / "lean/lakefile.toml"
        path.write_bytes(path.read_bytes().replace(b"upstream/paper48", b"../../paper48/lean"))
        with self.assertRaisesRegex(ValueError, "source digest drift"):
            self.verify()

    def test_changed_bounded_result_rejected(self):
        path = self.root / self.record["control"]["path"]
        result = json.loads(path.read_bytes())
        result[0]["witness_histories"] = 0
        path.write_text(json.dumps(result), encoding="utf-8")
        with self.assertRaisesRegex(ValueError, "bounded result identity"):
            self.verify()

    def test_source_inventory_cannot_claim_kernel_acceptance(self):
        self.record["lean"]["extraction_build"] = "PASS"
        (self.root / MANIFEST).write_text(json.dumps(self.record), encoding="utf-8")
        with self.assertRaisesRegex(ValueError, "must not be promoted"):
            self.verify()


if __name__ == "__main__":
    unittest.main()

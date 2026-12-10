"""Tests for an assembled standalone archive, not the repository candidate."""

from __future__ import annotations

import json
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
import unittest


ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
import replay


class CompanionChecks(unittest.TestCase):
    def setUp(self):
        temporary = tempfile.TemporaryDirectory(prefix="paper49-companion-test-")
        self.root = Path(temporary.name).resolve()
        self.assertEqual(self.root.parent, Path(tempfile.gettempdir()).resolve())
        self.addCleanup(temporary.cleanup)
        manifest = replay.read_json(ROOT / replay.MANIFEST)
        for relative in (*manifest["files"], replay.MANIFEST):
            target = self.root / relative
            target.parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(ROOT / relative, target)

    def test_intact_archive(self):
        self.assertGreater(replay.verify(self.root), 120)

    def test_changed_proof(self):
        path = self.root / "experiments/paper49/lean/WitnessGeometry/BranchingVariance.lean"
        path.write_bytes(path.read_bytes() + b"\n")
        with self.assertRaisesRegex(ValueError, "digest drift"):
            replay.verify(self.root)

    def test_missing_upstream_input(self):
        (self.root / "experiments/paper49/lean/upstream/paper48/lakefile.toml").unlink()
        with self.assertRaisesRegex(ValueError, "file-set drift"):
            replay.verify(self.root)

    def test_extra_pdf_is_rejected(self):
        (self.root / "paper.pdf").write_bytes(b"not a bundled paper")
        with self.assertRaisesRegex(ValueError, "must not contain a PDF"):
            replay.verify(self.root)

    def test_unlisted_file(self):
        (self.root / "unlisted.txt").write_bytes(b"extra\n")
        with self.assertRaisesRegex(ValueError, "file-set drift"):
            replay.verify(self.root)

    def test_only_declared_lake_caches_are_exempt(self):
        for relative in replay.CACHES:
            path = self.root / relative / "cache-file"
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_bytes(b"cache")
        self.assertGreater(replay.verify(self.root), 120)
        path = self.root / "experiments/paper49/lean/actual_grid/.lake/unlisted"
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_bytes(b"unlisted")
        with self.assertRaisesRegex(ValueError, "file-set drift"):
            replay.verify(self.root)

    def test_optimized_failure_removes_stale_acceptance(self):
        receipt = self.root / replay.RUN_RECEIPT
        receipt.parent.mkdir(parents=True, exist_ok=True)
        receipt.write_text(json.dumps({"status": "PASS_OLD"}), encoding="utf-8")
        (self.root / "experiments/paper49/controls/local_restriction.py").unlink()
        result = subprocess.run([sys.executable, "-O", "-B", "replay.py", "--verify-inputs-only"],
                                cwd=self.root, text=True, capture_output=True, encoding="utf-8")
        self.assertEqual(result.returncode, 1)
        self.assertIn("file-set drift", result.stderr)
        self.assertFalse(receipt.exists())

    def test_extra_axiom_is_rejected(self):
        receipt = replay.read_json(self.root / "experiments/paper49/results/lean-replay.v1.json")
        receipt["audited_declarations"][0]["axioms"].append("sorryAx")
        with self.assertRaisesRegex(ValueError, "unexpected axioms"):
            replay.verify_audit(receipt)


if __name__ == "__main__":
    unittest.main()

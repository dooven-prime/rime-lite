"""Standalone archive boundaries and inherited assertion execution."""

from __future__ import annotations

import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory
import unittest


ROOT = Path(__file__).resolve().parents[3]
sys.path.insert(0, str(ROOT / "experiments/paper45/validation"))
import verify_v2_companion as companion


class SourceArchive(unittest.TestCase):
    def setUp(self):
        self.root = Path(self.enterContext(TemporaryDirectory()))
        for target, source in companion.source_map(ROOT).items():
            path = self.root / target
            path.parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(ROOT / source, path)
        shutil.copyfile(ROOT / companion.MANIFEST, self.root / companion.MANIFEST)

    def test_exact_source_only_extraction(self):
        checked = companion.verify(self.root)
        self.assertFalse(any(path.endswith(".pdf") for path in checked["files"]))
        self.assertFalse(any(path.startswith("papers/") for path in checked["files"]))
        self.assertTrue(all(path in {"README.md", "LICENSE"} or path.startswith("experiments/paper45/")
                            for path in checked["files"]))
        self.assertEqual(checked["formalization_entrypoint"], "experiments/paper45/FORMALIZATION_MAP.v2.md")

    def test_extra_pdf_is_rejected(self):
        (self.root / "reader.pdf").write_bytes(b"unexpected")
        with self.assertRaisesRegex(ValueError, "file-set"):
            companion.verify(self.root)

    def test_paper_files_are_rejected_even_if_added_to_the_manifest(self):
        path = self.root / "papers/manuscript.md"
        path.parent.mkdir()
        path.write_text("separate paper", encoding="utf-8")
        manifest_path = self.root / companion.MANIFEST
        manifest = companion.read_json(manifest_path)
        manifest["files"]["papers/manuscript.md"] = companion.sha(path)
        manifest_path.write_text(json.dumps(manifest), encoding="utf-8")
        with self.assertRaisesRegex(ValueError, "outside the standalone companion"):
            companion.verify(self.root)

    def test_control_provenance_preserves_the_original_owner(self):
        path = self.root / companion.CONTROL_PROVENANCE
        provenance = companion.read_json(path)
        provenance["source_tag"] = "invented-owner"
        path.write_text(json.dumps(provenance), encoding="utf-8")
        manifest_path = self.root / companion.MANIFEST
        manifest = companion.read_json(manifest_path)
        manifest["files"][companion.CONTROL_PROVENANCE] = companion.sha(path)
        manifest_path.write_text(json.dumps(manifest), encoding="utf-8")
        with self.assertRaisesRegex(ValueError, "control provenance"):
            companion.verify(self.root)

    def test_unbound_runtime_receipt_is_rejected(self):
        (self.root / "experiments/paper45/results/lean-replay.run.json").write_text("{}", encoding="utf-8")
        with self.assertRaisesRegex(ValueError, "file-set"):
            companion.verify(self.root)

    def test_runtime_output_and_declared_caches_are_exempt(self):
        for relative in ("output/paper45-v2/lean-replay.run.json",
                         "experiments/paper45/lean/.lake/build/example.olean",
                         "experiments/paper45/controls/__pycache__/example.pyc"):
            path = self.root / relative
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_bytes(b"runtime")
        companion.verify(self.root)

    def test_changed_inherited_core_is_rejected(self):
        path = self.root / companion.INHERITED / "core.py"
        path.write_bytes(path.read_bytes() + b"\n# changed source\n")
        with self.assertRaisesRegex(ValueError, "digest drift"):
            companion.verify(self.root)

    def test_historical_map_cannot_replace_v2_entry(self):
        path = self.root / companion.MANIFEST
        manifest = companion.read_json(path)
        manifest["formalization_entrypoint"] = "experiments/paper45/FORMALIZATION_MAP.md"
        path.write_text(json.dumps(manifest), encoding="utf-8")
        with self.assertRaisesRegex(ValueError, "entry point"):
            companion.verify(self.root)

    def test_inherited_assertions_remain_active_under_outer_optimization(self):
        path = self.root / companion.INHERITED / "fusion_log_arbitrary_start_control.py"
        path.write_bytes(b'assert False, "assertions must remain active"\n' + path.read_bytes())
        result = subprocess.run(
            [sys.executable, "-O", "-B", "experiments/paper45/validation/replay_v2_controls.py"],
            cwd=self.root, env={**os.environ, "PYTHONOPTIMIZE": "2"}, capture_output=True,
        )
        self.assertNotEqual(result.returncode, 0, "the inherited assertion was silently disabled")
        self.assertNotIn(b"PASS inherited", result.stdout)


if __name__ == "__main__":
    unittest.main()

"""Regression controls for publication bytes and inherited archive identities."""

import copy
import json
from pathlib import Path
import shutil
import tempfile
import unittest
from unittest.mock import patch

import validate_public_sources as validation


class PublicSourcesTests(unittest.TestCase):
    def setUp(self):
        self.manifest = json.loads(validation.MANIFEST.read_text(encoding="utf-8"))

    def test_public_snapshot(self):
        validation.verify_inventory(validation.ROOT, self.manifest)
        validation.verify_archives(validation.ROOT)
        validation.verify_report_sources(validation.ROOT)

    def test_missing_inventory_entry_rejected(self):
        changed = copy.deepcopy(self.manifest)
        changed["sha256"].pop(next(iter(changed["sha256"])))
        with self.assertRaisesRegex(ValueError, "file-set drift"):
            validation.verify_inventory(validation.ROOT, changed)

    def test_source_hash_change_rejected(self):
        changed = copy.deepcopy(self.manifest)
        key = next(key for key in changed["sha256"] if key.endswith("controls/finite.py"))
        changed["sha256"][key] = "0" * 64
        with self.assertRaisesRegex(ValueError, "digest drift"):
            validation.verify_inventory(validation.ROOT, changed)

    def test_archive_pin_change_rejected(self):
        pins = dict(validation.PINNED_ARCHIVES)
        old = pins["QMSG-2"]
        pins["QMSG-2"] = (*old[:3], "0" * 64, old[4])
        with patch.object(validation, "PINNED_ARCHIVES", pins):
            with self.assertRaisesRegex(ValueError, "archive pin drift"):
                validation.verify_archives(validation.ROOT)

    def test_path_escape_rejected(self):
        for name in ("../outside", "/outside", "C:/outside", "a\\b"):
            with self.subTest(name=name), self.assertRaises(ValueError):
                validation.safe_relative(name)

    def test_actual_source_byte_change_rejected(self):
        with tempfile.TemporaryDirectory() as temporary:
            root = Path(temporary)
            for name in self.manifest["sha256"]:
                path = root / name
                path.parent.mkdir(parents=True, exist_ok=True)
                shutil.copyfile(validation.ROOT / name, path)
            path = root / "experiments/quotient_metric_spectral_geometry/controls/finite.py"
            with path.open("ab") as stream:
                stream.write(b"\n# hostile source-byte change\n")
            with self.assertRaisesRegex(ValueError, "digest drift"):
                validation.verify_inventory(root, self.manifest)

    def test_shared_manuscript_drift_rejected(self):
        with tempfile.TemporaryDirectory() as temporary:
            root = Path(temporary)
            for name in self.manifest["sha256"]:
                path = root / name
                path.parent.mkdir(parents=True, exist_ok=True)
                shutil.copyfile(validation.ROOT / name, path)
            path = root / "papers/unnumbered/symmetry_reduced_moment_reconstruction/MANUSCRIPT.md"
            with path.open("ab") as stream:
                stream.write(b"\nShared paper context drift.\n")
            with self.assertRaisesRegex(ValueError, "source projection drift"):
                validation.verify_archives(root)

    def test_no_duplicate_paper_or_zip(self):
        self.assertFalse((validation.BASE / "companions/qmsg3/paper").exists())
        for name in validation.OWNED_ROOTS[1:]:
            self.assertEqual(list((validation.ROOT / name).glob("QMSG*-Lean-companion*.zip")), [])


if __name__ == "__main__":
    unittest.main()

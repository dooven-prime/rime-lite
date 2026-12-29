"""Test ZIP determinism, exact inputs, and standalone rejection paths."""

from __future__ import annotations

import importlib.util
import json
from pathlib import Path
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch

import package_companion as package


class CompanionTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.files = package.payload()

    def setUp(self):
        self.directory = TemporaryDirectory(prefix="paper7-archive-test-")
        self.addCleanup(self.directory.cleanup)
        self.base = Path(self.directory.name)
        self.root = self.base / "extracted"
        self.root.mkdir()
        self.archive = self.base / "source.zip"
        package.write_zip(self.archive, self.files)
        package.extract(self.archive, self.root, self.files)
        spec = importlib.util.spec_from_file_location("standalone_paper7_replay", self.root / "replay_lean.py")
        self.replay = importlib.util.module_from_spec(spec)
        spec.loader.exec_module(self.replay)

    def test_complete_extraction_without_repository(self):
        self.assertFalse((self.root / ".git").exists())
        manifest = self.replay.verify()
        self.assertEqual(len(manifest["files"]), 43)
        self.assertEqual(sum(name.endswith(".lean") for name in manifest["files"]), 34)
        self.assertEqual(len(self.replay.module_order(manifest)), 34)

    def test_zip_bytes_are_deterministic(self):
        second = self.base / "again.zip"
        package.write_zip(second, self.files)
        self.assertEqual(self.archive.read_bytes(), second.read_bytes())

    def test_only_source_material_is_bundled(self):
        self.assertEqual(len(self.files), 44)
        self.assertFalse(any(name.startswith("papers/") or "/.lake/" in name or
                             name.endswith((".pdf", ".olean", ".ilean", ".zip")) for name in self.files))
        self.assertFalse(any("REFERENCE_TRANSITION" in name for name in self.files))

    def test_changed_proof_source_rejected(self):
        path = self.root / "experiments/paper7/lean/Paper7/Abstract.lean"
        path.write_bytes(path.read_bytes() + b"\n-- changed\n")
        with self.assertRaisesRegex(ValueError, "digest drift"):
            self.replay.verify()

    def test_extra_source_rejected(self):
        (self.root / "extra.txt").write_text("unexpected", encoding="ascii")
        with self.assertRaisesRegex(ValueError, "file-set differs"):
            self.replay.verify()

    def test_missing_configuration_rejected(self):
        (self.root / "experiments/paper7/lean/lean-toolchain").unlink()
        with self.assertRaisesRegex(ValueError, "file-set differs"):
            self.replay.verify()

    def test_runtime_receipt_is_separate(self):
        path = self.root / "output/lean-replay.run.json"
        path.parent.mkdir()
        path.write_text(json.dumps({"status": "not source evidence"}), encoding="utf-8")
        self.replay.verify()

    def test_incomplete_or_unsafe_audit_rejected(self):
        names = self.replay.read("PROVENANCE.json")["audit_targets"]
        text = "\n".join(f"'{name}' depends on axioms: [propext, Classical.choice, Quot.sound]" for name in names)
        self.assertEqual(len(self.replay.audit_records(text, names)), 53)
        with self.assertRaisesRegex(ValueError, "exactly 53"):
            self.replay.audit_records("\n".join(text.splitlines()[:-1]), names)
        with self.assertRaisesRegex(ValueError, "unexpected axiom"):
            self.replay.audit_records(text.replace("[propext,", "[sorryAx,", 1), names)

    def test_upstream_proof_hashes_match_payload(self):
        provenance = json.loads(self.files["PROVENANCE.json"])
        count = 0
        for owner in provenance["upstream"].values():
            for name, row in owner["files"].items():
                self.assertEqual(package.sha(self.files[name]), row["sha256"])
                count += 1
        self.assertEqual(count, 28)

    def test_license_does_not_read_worktree_bytes(self):
        original = Path.read_bytes

        def guarded(path):
            if path.resolve() == (package.ROOT / "LICENSE").resolve():
                raise AssertionError("packager must materialize the fixed Git license, not checkout bytes")
            return original(path)

        with patch.object(Path, "read_bytes", guarded):
            self.assertEqual(package.payload()["LICENSE"], self.files["LICENSE"])

    def test_unsafe_member_paths_rejected(self):
        for name in ("", "../outside", "/absolute", "C:/private", "a\\b", "a/../b"):
            with self.subTest(name=name), self.assertRaises(ValueError):
                package.safe_name(name)


if __name__ == "__main__":
    unittest.main()

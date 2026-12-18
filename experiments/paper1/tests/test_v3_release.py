"""Reject candidate drift, incomplete source archives and stale proof evidence."""

import json
from pathlib import Path
import shutil
import sys
from tempfile import TemporaryDirectory
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "validation"))
import release_v3 as release


class ReleaseChecks(unittest.TestCase):
    def setUp(self):
        self.temp = TemporaryDirectory(prefix="paper1-v3-release-test-")
        self.addCleanup(self.temp.cleanup)
        self.root = Path(self.temp.name)

    def candidate(self):
        manifest = release.read(release.ROOT, release.CANDIDATE)
        for name in set(manifest["files"]) | {release.CANDIDATE}:
            path = self.root / name
            path.parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(release.ROOT / name, path)
        return manifest

    def source(self):
        for target, name in release.source_map(release.ROOT).items():
            path = self.root / target
            path.parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(release.ROOT / name, path)
        path = self.root / release.COMPANION
        shutil.copyfile(release.ROOT / release.COMPANION, path)

    def test_complete_candidate(self):
        manifest = self.candidate()
        self.assertEqual(release.validate(self.root, history=False), manifest)

    def test_changed_reader_rejected(self):
        self.candidate()
        path = self.root / release.PDF
        path.write_bytes(path.read_bytes() + b"\nchanged\n")
        with self.assertRaisesRegex(ValueError, "candidate digest drift"):
            release.validate(self.root, history=False)

    def test_added_owned_file_rejected(self):
        self.candidate()
        (self.root / release.PACKAGE / "unexpected.txt").write_text("extra input")
        with self.assertRaisesRegex(ValueError, "file-set differs"):
            release.validate(self.root, history=False)

    def test_substantive_helper_cannot_be_omitted(self):
        manifest = self.candidate()
        manifest["files"].pop(f"{release.PACKAGE}/validation/replay_v3_numerics.py")
        (self.root / release.CANDIDATE).write_bytes(release.encoded(manifest))
        with self.assertRaisesRegex(ValueError, "file-set differs"):
            release.validate(self.root, history=False)

    def test_source_has_no_paper_or_git_dependency(self):
        self.source()
        manifest = release.verify_source(self.root)
        self.assertFalse((self.root / "papers").exists())
        self.assertFalse((self.root / ".git").exists())
        self.assertFalse(manifest["separate_paper"]["included"])

    def test_extra_source_file_rejected(self):
        self.source()
        (self.root / "unexpected.txt").write_text("extra input")
        with self.assertRaisesRegex(ValueError, "file-set differs"):
            release.verify_source(self.root)

    def test_runtime_source_receipts_do_not_change_retained_inputs(self):
        self.source()
        target = self.root / "output/paper1-v3/lean-replay.run.json"
        target.parent.mkdir(parents=True)
        target.write_text("new Linux receipt")
        self.assertEqual(release.verify_source(self.root)["paper_version"], "3.0")

    def test_unexpected_axiom_in_receipt_rejected(self):
        retained = release.read(release.ROOT, f"{release.PACKAGE}/results/lean-replay.v3.json")
        changed = json.loads(json.dumps(retained))
        changed["audited_declarations"][0]["axioms"] = ["sorryAx"]
        with self.assertRaisesRegex(ValueError, "unexpected Lean axiom"):
            release.check_lean(changed, release.read(release.ROOT, release.ORIGIN), retained["inputs"])

    def test_wrong_receipt_input_rejected(self):
        retained = release.read(release.ROOT, f"{release.PACKAGE}/results/lean-replay.v3.json")
        changed = json.loads(json.dumps(retained))
        changed["inputs"][next(iter(changed["inputs"]))] = "0" * 64
        with self.assertRaisesRegex(ValueError, "input identity differs"):
            release.check_lean(changed, release.read(release.ROOT, release.ORIGIN), retained["inputs"])

    def test_archive_path_traversal_rejected(self):
        for name in ("../escape", "/absolute", "C:/escape", "back\\slash"):
            with self.subTest(name=name), self.assertRaises(ValueError):
                release.safe_path(name)


if __name__ == "__main__":
    unittest.main()

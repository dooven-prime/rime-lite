"""Check the Paper I v3 publication anchor's source and archive rejection paths."""

import copy
import io
import json
from pathlib import Path
import sys
import unittest
import zipfile

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "tools/release/paper1_v3"))
import publication


class PublicationChecks(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.anchor = json.loads(publication.ANCHOR.read_bytes())
        cls.candidate = json.loads(publication.frozen(cls.anchor["candidate_manifest"]["path"]))
        manifest_path = cls.anchor["companion"]["source_manifest_path"]
        manifest_bytes = publication.frozen(manifest_path)
        manifest = json.loads(manifest_bytes)
        mapping = {"README.md": "experiments/paper1/archive-v3/README.md",
                   "LICENSE": "experiments/paper1/archive-v3/LICENSE"}
        cls.payloads = {name: publication.frozen(mapping.get(name, name)) for name in manifest["files"]}
        cls.payloads[manifest_path] = manifest_bytes

    def archive(self, payloads):
        stream = io.BytesIO()
        with zipfile.ZipFile(stream, "w", zipfile.ZIP_DEFLATED) as archive:
            for name, data in sorted(payloads.items()):
                archive.writestr(name, data)
        data = stream.getvalue()
        anchor = copy.deepcopy(self.anchor)
        row = anchor["companion"]["deposited_files"][0]
        row.update(bytes=len(data), sha256=publication.sha(data))
        return data, anchor

    def test_frozen_source_and_tag(self):
        self.assertEqual(publication.check_source(self.anchor), self.candidate)

    def test_complete_source_archive(self):
        data, anchor = self.archive(self.payloads)
        publication.check_archive(data, anchor, self.candidate)

    def test_changed_proof_payload_rejected(self):
        payloads = dict(self.payloads)
        name = "experiments/paper1/lean/AxiomAudit.lean"
        payloads[name] += b"\n-- changed proof input\n"
        data, anchor = self.archive(payloads)
        with self.assertRaisesRegex(ValueError, "archive source drift"):
            publication.check_archive(data, anchor, self.candidate)

    def test_missing_archive_member_rejected(self):
        payloads = dict(self.payloads)
        payloads.pop("README.md")
        data, anchor = self.archive(payloads)
        with self.assertRaisesRegex(ValueError, "member count differs"):
            publication.check_archive(data, anchor, self.candidate)

    def test_archive_path_traversal_rejected(self):
        payloads = dict(self.payloads)
        payloads["../escape.py"] = payloads.pop("README.md")
        data, anchor = self.archive(payloads)
        with self.assertRaisesRegex(ValueError, "unsafe archive path"):
            publication.check_archive(data, anchor, self.candidate)

    def test_wrong_tag_object_rejected(self):
        anchor = copy.deepcopy(self.anchor)
        anchor["release_tag"]["tag_object_sha"] = "0" * 40
        with self.assertRaisesRegex(ValueError, "tag object differs"):
            publication.check_source(anchor)


if __name__ == "__main__":
    unittest.main()

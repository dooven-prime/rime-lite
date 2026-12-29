"""Check publication identity and the root reader-index regression."""

from __future__ import annotations

import copy
import hashlib
import json
from pathlib import Path
from tempfile import TemporaryDirectory
import unittest
import zipfile

import package_companion as package
import publication


class PublicationTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.files = package.payload()
        cls.anchor, cls.candidate = publication.load_anchor()

    def setUp(self):
        self.directory = TemporaryDirectory(prefix="paper7-publication-test-")
        self.addCleanup(self.directory.cleanup)
        self.archive = Path(self.directory.name) / publication.ZIP_NAME
        package.write_zip(self.archive, self.files)
        self.row = copy.deepcopy(self.anchor["companion_archive"])
        self.rebind_fixture_bytes()

    def rebind_fixture_bytes(self):
        data = self.archive.read_bytes()
        self.row.update(bytes=len(data), sha256=package.sha(data),
                        zenodo_checksum="md5:" + hashlib.md5(data).hexdigest())

    def record(self):
        return {"doi": publication.SOFTWARE_DOI,
                "metadata": {"version": "3.0", "related_identifiers": [
                    {"relation": "isSupplementTo", "identifier": publication.PAPER_DOI}]},
                "files": [{"key": self.row["filename"], "size": self.row["bytes"],
                           "checksum": self.row["zenodo_checksum"]}]}

    def test_archive_matches_published_proof_source(self):
        self.assertEqual(publication.check_archive(self.archive, self.row, self.candidate), 44)

    def test_wrong_archive_digest_rejected(self):
        self.row["sha256"] = "0" * 64
        with self.assertRaisesRegex(ValueError, "byte drift"):
            publication.check_archive(self.archive, self.row, self.candidate)

    def test_extra_paper_member_rejected(self):
        with zipfile.ZipFile(self.archive, "a") as archive:
            archive.writestr("papers/extra.pdf", b"not source")
        self.rebind_fixture_bytes()
        with self.assertRaisesRegex(ValueError, "member count differs"):
            publication.check_archive(self.archive, self.row, self.candidate)

    def test_public_record_metadata_accepted(self):
        self.assertEqual(set(publication.check_record(self.record(), publication.SOFTWARE_DOI, [self.row],
                            ("isSupplementTo", publication.PAPER_DOI))), {publication.ZIP_NAME})

    def test_wrong_public_doi_rejected(self):
        record = self.record()
        record["doi"] = publication.PAPER_DOI
        with self.assertRaisesRegex(ValueError, "wrong public record"):
            publication.check_record(record, publication.SOFTWARE_DOI, [self.row],
                                     ("isSupplementTo", publication.PAPER_DOI))

    def test_wrong_uploaded_checksum_rejected(self):
        record = self.record()
        record["files"][0]["checksum"] = "md5:" + "0" * 32
        with self.assertRaisesRegex(ValueError, "checksum metadata differs"):
            publication.check_record(record, publication.SOFTWARE_DOI, [self.row],
                                     ("isSupplementTo", publication.PAPER_DOI))

    def test_missing_supplement_relation_rejected(self):
        record = self.record()
        record["metadata"]["related_identifiers"] = []
        with self.assertRaisesRegex(ValueError, "missing reciprocal"):
            publication.check_record(record, publication.SOFTWARE_DOI, [self.row],
                                     ("isSupplementTo", publication.PAPER_DOI))

    def test_root_reader_link_does_not_use_removed_filename(self):
        root = (publication.ROOT / "README.md").read_text(encoding="utf-8")
        row = next(line for line in root.splitlines() if line.startswith("| VII |"))
        self.assertIn("(papers/paper7/README.md)", row)
        self.assertNotIn("paper7_arxiv.pdf", row)
        self.assertTrue((publication.ROOT / "papers/paper7/README.md").is_file())


if __name__ == "__main__":
    unittest.main()

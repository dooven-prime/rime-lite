"""Both published archives must ignore the worktree LICENSE line endings."""

from __future__ import annotations

import hashlib
import importlib.util
import json
from pathlib import Path
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch
import zipfile


ROOT = Path(__file__).resolve().parents[4]


def load(number):
    path = ROOT / f"tools/release/paper{number}_v3/package_companion.py"
    spec = importlib.util.spec_from_file_location(f"paper{number}_packager", path)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


class LicensePortabilityTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.fixtures = []
        for number in (2, 3):
            module = load(number)
            tagged = {name: module.frozen(name) for name in (*module.TAGGED_FILES, "LICENSE")}
            local = {name: (ROOT / name).read_bytes() for name in module.LOCAL_FILES.values()}
            provenance = module.build_provenance()
            anchor = json.loads((ROOT / f"docs/release-anchors/paper{number}-v3.0-publication.json").read_bytes())
            cls.fixtures.append((module, tagged, local, provenance, anchor))

    def test_complete_archives_match_deposits_for_all_checkout_license_states(self):
        for module, tagged, local, provenance, anchor in self.fixtures:
            lf = tagged["LICENSE"].replace(b"\r\n", b"\n")
            for state, checkout in (("LF", lf), ("CRLF", lf.replace(b"\n", b"\r\n")),
                                    ("modified", b"unrelated checkout text\n"), ("absent", None)):
                with self.subTest(paper=module.PACKAGE, state=state), TemporaryDirectory() as temp:
                    root = Path(temp)
                    for name, data in local.items():
                        path = root / name
                        path.parent.mkdir(parents=True, exist_ok=True)
                        path.write_bytes(data)
                    if checkout is not None:
                        (root / "LICENSE").write_bytes(checkout)
                    with patch.object(module, "ROOT", root), patch.object(
                            module, "frozen", side_effect=lambda name: tagged[name]):
                        sources = module.source_map()
                        self.assertEqual(sources["LICENSE"], ("deposited-license", "LICENSE"))
                        sources[module.PROVENANCE] = ("generated", provenance)
                        sources = dict(sorted(sources.items()))
                        manifest_bytes = module.encoded(module.build_manifest(sources))
                        destination = root / "companion.zip"
                        module.write_zip(destination, sources, manifest_bytes)
                    declaration = anchor["companion"]
                    self.assertEqual(hashlib.sha256(destination.read_bytes()).hexdigest(),
                                     declaration["deposited_files"][0]["sha256"])
                    self.assertEqual(destination.stat().st_size, declaration["deposited_files"][0]["bytes"])
                    self.assertEqual(hashlib.sha256(manifest_bytes).hexdigest(),
                                     declaration["source_manifest_sha256"])
                    with zipfile.ZipFile(destination) as archive:
                        data = archive.read("LICENSE")
                    self.assertEqual(hashlib.sha256(data).hexdigest(), module.DEPOSITED_LICENSE_SHA256)
                    self.assertEqual(data.count(b"\r\n"), 21)

    def test_changed_tag_license_is_rejected(self):
        for module, _, _, _, _ in self.fixtures:
            with self.subTest(paper=module.PACKAGE), patch.object(
                    module, "frozen", return_value=b"changed tagged legal text\n"):
                with self.assertRaisesRegex(ValueError, "deposited license bytes differ"):
                    module.payload("deposited-license", "LICENSE")


if __name__ == "__main__":
    unittest.main()

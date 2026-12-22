"""Regression tests for the preparation boundary, independent of Lean caches."""

import importlib.util
import json
from pathlib import Path
import tempfile
import unittest


ROOT = Path(__file__).resolve().parents[3]
SPEC = importlib.util.spec_from_file_location(
    "paper3_source_intake", ROOT / "experiments/paper3/validation/validate_sources_v3.py")
GATE = importlib.util.module_from_spec(SPEC)
SPEC.loader.exec_module(GATE)


class IntakeTests(unittest.TestCase):
    def setUp(self):
        self.directory = tempfile.TemporaryDirectory()
        self.addCleanup(self.directory.cleanup)
        self.root = Path(self.directory.name)
        self.record = json.loads((ROOT / GATE.MANIFEST).read_bytes())
        names = set(self.record["files"]) | {
            self.record.get("legacy_relocations", {}).get(name, name)
            for name in self.record["unchanged_legacy_inputs"]} | {GATE.MANIFEST}
        for name in names:
            target = self.root / name
            target.parent.mkdir(parents=True, exist_ok=True)
            target.write_bytes((ROOT / name).read_bytes())

    def verify(self, **options):
        return GATE.verify(self.root, check_git=False, **options)

    def write_manifest(self):
        (self.root / GATE.MANIFEST).write_text(json.dumps(self.record), encoding="utf-8")

    def test_standalone_source_closure(self):
        self.assertEqual(self.verify(editorial_baseline=True)["audit_requests"], 63)

    def test_latest_additions_not_lost(self):
        for name in ("LinearMapKernel", "DisjointPairCensus"):
            row = self.record["files"][f"{GATE.PREFIX}Paper3/{name}.lean"]
            self.assertEqual(row["archive_relation"], "ABSENT_FROM_ARCHIVE")
        row = self.record["files"]["papers/paper3/Paper III.md"]
        self.assertNotEqual(row["source_sha256"], row["archive_sha256"])

    def test_no_private_origin_directory(self):
        self.assertNotIn("path", self.record["archive_origin"])
        self.assertNotIn("path", self.record["research_origin"])

    def test_shared_regression_is_pinned_to_history_not_the_live_tree(self):
        self.assertNotIn("tests/test_transport.py", self.record["unchanged_legacy_inputs"])
        row = self.record["historical_legacy_inputs"]["tests/test_transport.py"]
        self.assertEqual(row["source_commit"], self.record["base_commit"])
        self.assertEqual(self.record["files"][GATE.CONTROL]["source_sha256"], row["sha256"])

    def test_retired_v1_source_cannot_return(self):
        name = next(iter(self.record["retired_legacy_inputs"]))
        path = self.root / name
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text("# retired\n", encoding="utf-8")
        with self.assertRaisesRegex(ValueError, "retired v1 source returned"):
            self.verify()

    def test_v2_pdf_bytes_remain_bound_after_rename(self):
        path = self.root / "papers/paper3/paper3_v2_arxiv.pdf"
        path.write_bytes(path.read_bytes() + b"\n")
        with self.assertRaisesRegex(ValueError, "legacy input drift"):
            self.verify()

    def test_changed_own_proof_rejected(self):
        path = self.root / GATE.PREFIX / "Paper3/Abstract.lean"
        path.write_bytes(path.read_bytes() + b"\n-- changed\n")
        with self.assertRaisesRegex(ValueError, "byte drift"):
            self.verify()

    def test_rehashed_upstream_change_rejected(self):
        name = GATE.PREFIX + "Paper2/Interface.lean"
        path = self.root / name
        path.write_bytes(path.read_bytes() + b"\n-- changed\n")
        row = self.record["files"][name]
        row.update(sha256=GATE.sha(path.read_bytes()), bytes=path.stat().st_size, adaptation="test edit")
        self.write_manifest()
        with self.assertRaisesRegex(ValueError, "upstream source drift"):
            self.verify()

    def test_proof_cannot_masquerade_as_editable(self):
        self.record["files"][GATE.PREFIX + "Paper3/Abstract.lean"]["role"] = "editable_manuscript"
        self.write_manifest()
        with self.assertRaisesRegex(ValueError, "source role differs"):
            self.verify()

    def test_editorial_changes_require_only_baseline_opt_in(self):
        path = self.root / "papers/paper3/Paper III.md"
        path.write_bytes(path.read_bytes() + b"\nEditorial change.\n")
        self.verify()
        with self.assertRaisesRegex(ValueError, "byte drift"):
            self.verify(editorial_baseline=True)

    def test_extra_development_module_rejected(self):
        path = self.root / GATE.PREFIX / "Paper4/Joint.lean"
        path.parent.mkdir(parents=True)
        path.write_text("import Paper2.Joint\n", encoding="utf-8")
        with self.assertRaisesRegex(ValueError, "extra source"):
            self.verify()

    def test_configuration_change_rejected(self):
        path = self.root / GATE.PREFIX / "lakefile.toml"
        path.write_bytes(path.read_bytes() + b"\n-- changed\n")
        with self.assertRaisesRegex(ValueError, "byte drift"):
            self.verify()

    def test_intake_cannot_claim_fresh_acceptance(self):
        self.record["lean"]["fresh_build"] = "PASS"
        self.write_manifest()
        with self.assertRaisesRegex(ValueError, "not a fresh acceptance"):
            self.verify()

    def test_legacy_observation_unchanged(self):
        path = self.root / "experiments/paper3/results/composition_obstruction.observation.json"
        path.write_bytes(path.read_bytes() + b"\n")
        with self.assertRaisesRegex(ValueError, "legacy input drift"):
            self.verify()


if __name__ == "__main__":
    unittest.main()

"""Rejection, runtime-isolation and bounded-model tests for the XLV v2 gate."""

from __future__ import annotations

import copy
import importlib.util
import json
from pathlib import Path
import shutil
import sys
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch


ROOT = Path(__file__).resolve().parents[3]
PACKAGE = ROOT / "experiments/paper45"
sys.path.insert(0, str(PACKAGE / "validation"))
import validate_v2_candidate as gate
import replay_v2_lean as replay
import build_v2_reader as reader
import package_v2_companion as packager


def load_control():
    spec = importlib.util.spec_from_file_location("xlv_v2_radius_control", PACKAGE / "controls/joint_radius_control.py")
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


class CandidateRejections(unittest.TestCase):
    def setUp(self):
        directory = self.enterContext(TemporaryDirectory())
        self.root = Path(directory)
        self.manifest = gate.read_json(ROOT / gate.MANIFEST)
        for relative in self.manifest["files"]:
            target = self.root / relative
            target.parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(ROOT / relative, target)
        self.write_manifest()

    def write_manifest(self):
        (self.root / gate.MANIFEST).write_text(json.dumps(self.manifest), encoding="utf-8")

    def replace_json(self, relative, data):
        target = self.root / relative
        target.write_text(json.dumps(data), encoding="utf-8")
        self.manifest["files"][relative] = gate.sha(target)
        self.write_manifest()

    def test_intact_candidate(self):
        gate.validate(self.root)

    def test_undeclared_file_is_rejected(self):
        (self.root / "papers/paper45/extra-notes.md").write_text("extra", encoding="utf-8")
        with self.assertRaisesRegex(ValueError, "file-set"):
            gate.validate(self.root)

    def test_runtime_receipt_inside_frozen_evidence_is_rejected(self):
        (self.root / "experiments/paper45/results/lean-replay.run.json").write_text("{}", encoding="utf-8")
        with self.assertRaisesRegex(ValueError, "file-set"):
            gate.validate(self.root)

    def test_declared_caches_are_exempt(self):
        for relative in ("experiments/paper45/lean/.lake/build/cache.bin",
                         "experiments/paper45/controls/__pycache__/cache.pyc"):
            target = self.root / relative
            target.parent.mkdir(parents=True, exist_ok=True)
            target.write_bytes(b"cache")
        gate.validate(self.root)

    def test_changed_bfs_source_is_rejected_even_with_unchanged_results(self):
        target = self.root / "experiments/paper45/controls/joint_radius_control.py"
        target.write_bytes(target.read_bytes() + b"\n# changed implementation\n")
        with self.assertRaisesRegex(ValueError, "digest drift"):
            gate.validate(self.root)

    def test_missing_inherited_proof_is_rejected(self):
        (self.root / "experiments/paper45/lean/FusionLogEnumeration/ActualJointCounting.lean").unlink()
        with self.assertRaisesRegex(ValueError, "file-set"):
            gate.validate(self.root)

    def test_workflow_drift_is_rejected(self):
        target = self.root / ".github/workflows/paper45-v2-candidate.yml"
        target.write_bytes(target.read_bytes() + b"\n# changed\n")
        with self.assertRaisesRegex(ValueError, "digest drift"):
            gate.validate(self.root)

    def test_changed_inherited_core_is_rejected(self):
        target = self.root / "experiments/paper45/controls/core.py"
        target.write_bytes(target.read_bytes() + b"\n# changed\n")
        with self.assertRaisesRegex(ValueError, "digest drift"):
            gate.validate(self.root)

    def test_v2_entrypoint_cannot_be_the_historical_map(self):
        self.manifest["formalization_entrypoint"] = "experiments/paper45/FORMALIZATION_MAP.md"
        self.write_manifest()
        with self.assertRaisesRegex(ValueError, "entry point"):
            gate.validate(self.root)

    def test_companion_manifest_must_match_the_current_inputs(self):
        relative = "experiments/paper45/companion-manifest.v2.json"
        companion = gate.read_json(self.root / relative)
        companion["reader_pdf"]["sha256"] = "0" * 64
        self.replace_json(relative, companion)
        with self.assertRaisesRegex(ValueError, "companion manifest"):
            gate.validate(self.root)

    def test_publication_promotion_is_rejected(self):
        self.manifest["publication_identity"] = "invented publication"
        self.write_manifest()
        with self.assertRaisesRegex(ValueError, "must not claim publication"):
            gate.validate(self.root)

    def test_unexpected_axiom_is_rejected_beyond_byte_checks(self):
        relative = "experiments/paper45/results/lean-replay.v2.json"
        receipt = gate.read_json(self.root / relative)
        receipt["audited_declarations"][0]["axioms"].append("sorryAx")
        self.replace_json(relative, receipt)
        with self.assertRaisesRegex(ValueError, "unexpected Lean axiom"):
            gate.validate(self.root)

    def test_same_size_wrong_audit_set_is_rejected(self):
        relative = "experiments/paper45/results/lean-replay.v2.json"
        receipt = gate.read_json(self.root / relative)
        receipt["audited_declarations"][0]["declaration"] = "Unrelated.theorem"
        self.replace_json(relative, receipt)
        with self.assertRaisesRegex(ValueError, "declaration set"):
            gate.validate(self.root)

    def test_missing_audit_is_rejected(self):
        relative = "experiments/paper45/results/lean-replay.v2.json"
        receipt = gate.read_json(self.root / relative)
        receipt["audited_declarations"].pop()
        self.replace_json(relative, receipt)
        with self.assertRaisesRegex(ValueError, "axiom audit"):
            gate.validate(self.root)

    def test_external_path_dependency_is_rejected(self):
        relative = "experiments/paper45/lean/lakefile.toml"
        target = self.root / relative
        target.write_bytes(target.read_bytes() + b'\n[[require]]\nname = "outside"\npath = "../../exploratory"\n')
        self.manifest["files"][relative] = gate.sha(target)
        self.write_manifest()
        with self.assertRaisesRegex(ValueError, "path dependency"):
            gate.validate(self.root)

    def test_lost_reader_proof_block_is_rejected(self):
        relative = "experiments/paper45/results/reader-build.v2.json"
        receipt = gate.read_json(self.root / relative)
        receipt["proof_blocks"] -= 1
        self.replace_json(relative, receipt)
        with self.assertRaisesRegex(ValueError, "proof structure"):
            gate.validate(self.root)

    def test_archive_receipt_uses_the_packaged_snapshot_not_a_later_root_edit(self):
        with TemporaryDirectory() as directory:
            output = Path(directory) / "companion.zip"
            relative = "experiments/paper45/companion-manifest.v2.json"
            before = gate.sha(self.root / relative)
            def edit_root_only(*args, **kwargs):
                (self.root / relative).write_text('{"later": true}', encoding="utf-8")
            with patch.object(packager, "ROOT", self.root), \
                    patch.object(sys, "argv", ["package_v2_companion.py", "--output", str(output)]), \
                    patch.object(packager.subprocess, "run", side_effect=edit_root_only), \
                    patch("builtins.print"):
                packager.main()
            receipt = gate.read_json(output.with_suffix(".extraction.json"))
            self.assertEqual(receipt["manifest_sha256"], before)
            self.assertNotEqual(receipt["manifest_sha256"], gate.sha(self.root / relative))


class RuntimeAndControls(unittest.TestCase):
    def test_replay_cannot_overwrite_retained_v1_manifest(self):
        target = PACKAGE / "release-manifest.json"
        before = target.read_bytes()
        with patch.object(sys, "argv", ["replay_v2_lean.py", "--receipt", str(target)]):
            with self.assertRaisesRegex(ValueError, "outside frozen evidence"):
                replay.main()
        self.assertEqual(target.read_bytes(), before)

    def test_failed_run_removes_stale_runtime_pass(self):
        with TemporaryDirectory() as directory:
            receipt = Path(directory) / "proof.run.json"
            receipt.write_text('{"status": "PASS_FROM_OLD_RUN"}', encoding="utf-8")
            with patch.object(sys, "argv", ["replay_v2_lean.py", "--receipt", str(receipt)]), \
                    patch.object(replay, "inputs", side_effect=ValueError("fixture input failure")):
                with self.assertRaisesRegex(ValueError, "fixture input failure"):
                    replay.main()
            self.assertFalse(receipt.exists())

    def test_platform_string_is_not_a_frozen_receipt_requirement(self):
        receipt = copy.deepcopy(gate.read_json(PACKAGE / "results/lean-replay.v2.json"))
        receipt["lean_version"] = "Lean (version 4.33.0, x86_64-unknown-linux-gnu, commit d8b18978322de05a8f3dba51ef03cf5461676c17, Release)"
        gate.check_lean_receipt(receipt)

    def test_raw_letter_control(self):
        control = load_control()
        case = control.profile(3)
        self.assertEqual((case["joint_objects"], case["radius"], case["first_three_layers"]), (39, 10, [1, 2, 4]))
        self.assertEqual(case["minimum_log_quotient_radius"], 8)
        self.assertEqual(case["quotient_maximizers"], 2)

    def test_independent_atom_check_rejects_a_bad_transition(self):
        control = load_control()
        with patch.object(control, "atom_successor", return_value=((), ())):
            with self.assertRaisesRegex(ValueError, "atom update differs"):
                control.profile(3)

    def test_reader_proof_adapter_restores_shared_state(self):
        with TemporaryDirectory() as directory:
            raw = Path(directory) / "paper45.tex"
            raw.write_text(r"\textbf{Proof.} A proof. \(\square\)", encoding="utf-8")
            target = {"tex": str(raw), "arxiv": str(raw.with_name("reader.tex")), "title": "Fixture"}
            original = reader._postprocess.end_here
            def fail_after_check(*args):
                self.assertTrue(reader._postprocess.end_here(r"\begin{proof}"))
                self.assertIn(r"\begin{proof}", raw.read_text(encoding="utf-8"))
                raise ValueError("fixture renderer failure")
            with patch.object(reader._postprocess, "process", side_effect=fail_after_check):
                with self.assertRaisesRegex(ValueError, "fixture renderer failure"):
                    reader.postprocess_proofs(target, 1)
            self.assertIs(reader._postprocess.end_here, original)


if __name__ == "__main__":
    unittest.main()

"""Reject stale evidence and incomplete audits without claiming a real Lean replay."""

from pathlib import Path
import shutil
import sys
from tempfile import TemporaryDirectory
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "validation"))
import release_v3 as gate


class AuditChecks(unittest.TestCase):
    def setUp(self):
        self.targets = gate.read(gate.ROOT, gate.ORIGIN)["lean"]["audit_targets"]
        self.lines = [f"'{name}' depends on axioms: [propext]" for name in self.targets]

    def test_complete_allowed_audit(self):
        self.assertEqual(len(gate.replay.audit_records("\n".join(self.lines), self.targets)), 63)

    def test_missing_declaration_is_rejected(self):
        with self.assertRaisesRegex(ValueError, "exactly the 63"):
            gate.replay.audit_records("\n".join(self.lines[:-1]), self.targets)

    def test_unknown_constant_output_is_not_acceptance(self):
        with self.assertRaisesRegex(ValueError, "exactly the 63"):
            gate.replay.audit_records("error: Unknown constant 'Paper3.missing'", self.targets)

    def test_sorry_axiom_is_rejected(self):
        self.lines[0] = self.lines[0].replace("propext", "sorryAx")
        with self.assertRaisesRegex(ValueError, "unexpected axiom"):
            gate.replay.audit_records("\n".join(self.lines), self.targets)

    def test_duplicate_or_reordered_audit_is_rejected(self):
        self.lines[1] = self.lines[0]
        with self.assertRaisesRegex(ValueError, "exactly the 63"):
            gate.replay.audit_records("\n".join(self.lines), self.targets)


class CandidateChecks(unittest.TestCase):
    def setUp(self):
        self.temp = TemporaryDirectory(prefix="paper3-v3-candidate-")
        self.addCleanup(self.temp.cleanup)
        self.root = Path(self.temp.name)
        self.candidate = gate.read(gate.ROOT, gate.CANDIDATE)
        for name in set(self.candidate["files"]) | {gate.CANDIDATE}:
            path = self.root / name
            path.parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(gate.ROOT / name, path)

    def test_candidate_verification_does_not_claim_full_lean_acceptance(self):
        self.assertGreater(gate.verify(self.root, check_git=False), 50)
        self.assertEqual(self.candidate["local_lean_acceptance"], "NOT_COMPLETED_LOCAL_MEMORY_LIMIT")
        self.assertFalse((gate.runtime(self.root) / "lean.run.json").exists())

    def test_changed_pdf_is_rejected(self):
        path = self.root / gate.PDF
        path.write_bytes(path.read_bytes() + b" ")
        with self.assertRaisesRegex(ValueError, "candidate digest drift"):
            gate.verify(self.root, check_git=False)

    def test_changed_numerical_implementation_is_rejected(self):
        path = self.root / gate.CONTROL_FILES[1]
        path.write_bytes(path.read_bytes() + b"\n# changed\n")
        with self.assertRaises(ValueError):
            gate.verify(self.root, check_git=False)

    def test_changed_package_regression_is_rejected(self):
        path = self.root / gate.CONTROL_FILES[2]
        path.write_bytes(path.read_bytes() + b"\n# changed\n")
        with self.assertRaisesRegex(ValueError, "intake byte drift"):
            gate.verify(self.root, check_git=False)

    def test_mutable_global_files_are_not_current_byte_inputs(self):
        for name in gate.SHARED | {".gitattributes", ".github/.gitattributes",
                                   ".github/workflows/.gitattributes", "rime/helpers.py", "tests/test_transport.py"}:
            path = self.root / name
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_bytes(b"Later unrelated global maintenance.\n")
        gate.verify(self.root, check_git=False)

    def test_runtime_dependency_cannot_be_omitted(self):
        self.candidate["numerical_baseline"]["files"].pop("rime/helpers.py")
        gate.write(self.root / gate.CANDIDATE, self.candidate)
        with self.assertRaisesRegex(ValueError, "runtime closure differs"):
            gate.verify(self.root, check_git=False)

    def test_local_memory_limit_cannot_silently_become_pass(self):
        self.candidate["local_lean_acceptance"] = "PASS"
        gate.write(self.root / gate.CANDIDATE, self.candidate)
        with self.assertRaisesRegex(ValueError, "uncompleted local replay"):
            gate.verify(self.root, check_git=False)

    def test_reader_receipt_is_not_a_runner_receipt(self):
        with self.assertRaisesRegex(ValueError, "runner receipt path differs"):
            gate.verify_fresh(self.root, self.root / gate.READER, self.root / gate.READER)

    def test_clear_ci_preserves_retained_reader_evidence(self):
        retained = (self.root / gate.READER).read_bytes()
        path = gate.runtime(self.root)
        path.mkdir(parents=True)
        for name in gate.RUNTIME_NAMES:
            (path / name).write_text("stale PASS", encoding="utf-8")
        gate.clear_ci(self.root)
        self.assertTrue(all(not (path / name).exists() for name in gate.RUNTIME_NAMES))
        self.assertEqual((self.root / gate.READER).read_bytes(), retained)

    def mock_runner_results(self):
        path = gate.runtime(self.root)
        path.mkdir(parents=True)
        origin = gate.read(self.root, gate.ORIGIN)
        rows = [{"declaration": name, "axioms": ["propext"]} for name in origin["lean"]["audit_targets"]]
        fresh = {
            "status": "PASS_STRICT_PAPER3_V3_LOCAL_REPLAY",
            "lean_version": "Lean (version 4.33.0, x86_64-unknown-linux-gnu, commit d8b18978322de05a8f3dba51ef03cf5461676c17, Release)",
            "inputs": gate.replay.inputs(origin, self.root),
            "external_dependencies": gate.read(self.root, gate.PREFIX + "lake-manifest.json")["packages"],
            "audit_count": 63, "audited_declarations": rows,
            "warnings_as_errors": True, "warning_count": 0, "build_targets": gate.TARGETS,
            "serial_local_module_order": gate.replay.module_order(origin, self.root),
            "audit_elaboration_threads": 1, "runtime_receipt_separate_from_retained_evidence": True,
            "network_cold_mathlib_build_claimed": False,
        }
        audit = "\n".join(f"'{row['declaration']}' depends on axioms: [propext]" for row in rows)
        for suffix, content, key in ((".build.log", "Build completed successfully.\n", "build_log_sha256"),
                                     (".audit.log", audit, "audit_log_sha256")):
            target = (path / "lean.run.json").with_suffix(suffix)
            target.write_text(content, encoding="utf-8", newline="\n")
            fresh[key] = gate.sha(target.read_bytes())
        gate.write(path / "lean.run.json", fresh)
        logs = {}
        for name in gate.CONTROLS:
            target = path / f"numerical-{name}.run.log"
            target.write_text("mock test output only\n", encoding="utf-8")
            logs[name] = gate.sha(target.read_bytes())
        gate.write(path / "numerics.run.json", {
            "status": "PASS_PAPER3_V3_ISOLATED_NUMERICS",
            "candidate_manifest_sha256": gate.sha((self.root / gate.CANDIDATE).read_bytes()),
            "runtime_source_commit": self.candidate["numerical_baseline"]["source_commit"],
            "runtime_sources": self.candidate["numerical_baseline"]["files"],
            "control_sources": {name: self.candidate["files"][name] for name in gate.CONTROL_FILES},
            "dependency_versions": {"numpy": "2.1.3", "scipy": "1.18.0"},
            "controls": list(gate.CONTROLS), "assertions_enabled": True,
            "writes_isolated_from_retained_inputs": True, "logs": logs,
        })
        return path, fresh

    def test_complete_mock_runner_boundary(self):
        path, _ = self.mock_runner_results()
        self.assertEqual(gate.verify_fresh(self.root, path / "lean.run.json", path / "numerics.run.json")["audit_count"], 63)

    def test_runner_log_tampering_is_rejected(self):
        path, _ = self.mock_runner_results()
        (path / "lean.run.audit.log").write_text("incomplete", encoding="utf-8")
        with self.assertRaisesRegex(ValueError, "runner Lean log binding differs"):
            gate.verify_fresh(self.root, path / "lean.run.json", path / "numerics.run.json")

    def test_runner_must_cover_all_local_sources(self):
        path, fresh = self.mock_runner_results()
        fresh["serial_local_module_order"].pop()
        gate.write(path / "lean.run.json", fresh)
        with self.assertRaisesRegex(ValueError, "serial local source coverage"):
            gate.verify_fresh(self.root, path / "lean.run.json", path / "numerics.run.json")

    def test_disabled_numerical_assertions_are_rejected(self):
        path, _ = self.mock_runner_results()
        receipt = gate.read(self.root, "output/paper3-ci/numerics.run.json")
        receipt["assertions_enabled"] = False
        gate.write(path / "numerics.run.json", receipt)
        with self.assertRaisesRegex(ValueError, "incomplete isolated numerical replay"):
            gate.verify_fresh(self.root, path / "lean.run.json", path / "numerics.run.json")


if __name__ == "__main__":
    unittest.main()

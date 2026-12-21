"""Candidate closure, immutable receipts and platform-independent runner checks."""

import ast
import copy
import json
from pathlib import Path
import shutil
import sys
from tempfile import TemporaryDirectory
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "validation"))
import validate_candidate as gate
from write_ci_receipt import verify_fresh, verify_paths


class CandidateChecks(unittest.TestCase):
    def setUp(self):
        self.temp = TemporaryDirectory(prefix="paper50-candidate-")
        self.addCleanup(self.temp.cleanup)
        self.root = Path(self.temp.name)
        self.manifest = json.loads((gate.ROOT / gate.MANIFEST).read_bytes())
        self.companion = not (gate.ROOT / gate.PDF).is_file()
        for name in [*self.manifest["files"], gate.MANIFEST]:
            if self.companion and gate.reader_only(name):
                continue
            target = self.root / name
            target.parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(gate.ROOT / name, target)

    def verify(self):
        return gate.verify(self.root, companion=self.companion)

    def test_exact_candidate_without_research_checkout(self):
        excluded = len(self.manifest["companion_excludes"]) if self.companion else 0
        self.assertEqual(self.verify(), len(self.manifest["files"]) - excluded)

    def test_lean_archive_excludes_all_paper_and_reader_materials(self):
        excluded = self.manifest["companion_excludes"]
        self.assertTrue(all(gate.reader_only(name) for name in excluded))
        self.assertTrue(all(name in excluded for name in self.manifest["files"]
                            if name.startswith("papers/")))
        self.assertIn(f"{gate.PACKAGE}/validation/build_reader.py", excluded)
        self.assertFalse(gate.reader_only(f"{gate.PACKAGE}/lean/ActualGrid.lean"))

    def test_modified_control_even_with_unchanged_results_is_rejected(self):
        path = self.root / gate.PACKAGE / "controls/check_factorial_contexts.py"
        path.write_bytes(path.read_bytes() + b"\n# changed implementation\n")
        with self.assertRaisesRegex(ValueError, "candidate digest drift"):
            self.verify()

    def test_retained_proof_receipt_cannot_be_overwritten(self):
        path = self.root / gate.PACKAGE / "results/lean-replay.v1.json"
        path.write_bytes(path.read_bytes().replace(b"windows", b"linux"))
        if path.read_bytes() == (gate.ROOT / gate.PACKAGE / "results/lean-replay.v1.json").read_bytes():
            path.write_bytes(path.read_bytes() + b" ")
        with self.assertRaisesRegex(ValueError, "candidate digest drift"):
            self.verify()

    def test_runtime_receipt_and_future_shared_builder_do_not_rebind_candidate(self):
        path = self.root / "output/paper50-v1/lean/lean-replay.run.json"
        path.parent.mkdir(parents=True)
        path.write_text('{"status":"runtime only"}')
        unrelated = self.root / "papers/tex/_postprocess.py"
        unrelated.parent.mkdir(parents=True)
        unrelated.write_text("# unrelated later shared-template revision\n")
        self.verify()

    def test_extra_author_source_is_rejected(self):
        (self.root / gate.PACKAGE / "controls/unbound.py").write_text("pass\n")
        with self.assertRaisesRegex(ValueError, "candidate file-set drift"):
            self.verify()

    def test_runner_platform_may_differ_but_proof_inputs_may_not(self):
        retained = json.loads((self.root / gate.PACKAGE / "results/lean-replay.v1.json").read_bytes())
        fresh = copy.deepcopy(retained)
        fresh["lean_version"] = fresh["lean_version"].replace("x86_64-w64-windows-gnu", "x86_64-unknown-linux-gnu")
        verify_fresh(self.root, fresh, retained)
        fresh["inputs"][gate.source_gate.MANIFEST] = "0" * 64
        with self.assertRaisesRegex(ValueError, "runner replay differs"):
            verify_fresh(self.root, fresh, retained)

    def test_ci_never_accepts_a_retained_receipt_path(self):
        retained = self.root / gate.PACKAGE / "results/lean-replay.v1.json"
        output = self.root / "output/paper50-ci/acceptance.run.json"
        with self.assertRaisesRegex(ValueError, "fresh Lean receipt"):
            verify_paths(retained, output, self.root)

    def test_optimized_python_does_not_disable_validation(self):
        for path in (gate.ROOT / gate.PACKAGE / "validation").glob("*.py"):
            tree = ast.parse(path.read_text(encoding="utf-8"))
            self.assertFalse(any(isinstance(node, ast.Assert) for node in ast.walk(tree)), path.name)


if __name__ == "__main__":
    unittest.main()

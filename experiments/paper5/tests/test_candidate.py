from __future__ import annotations

import ast
from collections import Counter
from copy import deepcopy
import importlib.util
import json
import math
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch

import numpy as np
from sympy import Matrix, ZZ
from sympy.polys.matrices import DomainMatrix

VALIDATION = Path(__file__).resolve().parents[1] / "validation"
sys.path.insert(0, str(VALIDATION))
import release_v3 as release
import replay_lean as lean


class CandidateTests(unittest.TestCase):
    def test_current_candidate(self):
        self.assertGreater(release.verify(), 40)

    def test_changed_exact_source_rejected_before_replay(self):
        relative = "experiments/paper5/exact/characteristic_zero_replay.py"
        original = Path.read_bytes

        def changed(path):
            data = original(path)
            return data + b"\n# drift\n" if path == release.ROOT / relative else data

        with patch.object(Path, "read_bytes", changed):
            with self.assertRaisesRegex(ValueError, "candidate digest drift"):
                release.verify()

    def test_source_added_outside_inventory_rejected(self):
        files = release.inventory(release.ROOT) | {"experiments/paper5/extra.py"}
        with patch.object(release, "inventory", return_value=files):
            with self.assertRaisesRegex(ValueError, "file-set differs"):
                release.verify()

    def test_future_shared_builder_does_not_rebind_history(self):
        original = Path.read_bytes

        def changed(path):
            if path == release.ROOT / "papers/tex/_postprocess.py":
                return b"future unrelated shared builder\n"
            return original(path)

        with patch.object(Path, "read_bytes", changed):
            self.assertGreater(release.verify(), 40)

    def test_retained_exact_input_mismatch_rejected(self):
        candidate = release.read(release.ROOT, release.CANDIDATE)
        record = deepcopy(release.read(release.ROOT, release.EXACT))
        record["source_script_sha256"] = "0" * 64
        with self.assertRaisesRegex(ValueError, "exact replay input binding differs"):
            release.check_exact(record, candidate["files"])

    def test_incomplete_axiom_audit_rejected(self):
        targets = lean.audit_targets()
        transcript = (release.ROOT / "experiments/paper5/results/axiom-audit.v3.log").read_text(encoding="utf-8")
        self.assertEqual(len(lean.audit_records(transcript, targets)), 227)
        with self.assertRaisesRegex(ValueError, "exactly the 227"):
            lean.audit_records("\n".join(transcript.splitlines()[1:]), targets)
        with self.assertRaisesRegex(ValueError, "unexpected axiom"):
            lean.audit_records(transcript.replace("propext", "sorryAx", 1), targets)

    def test_runtime_cleanup_does_not_remove_retained_receipts(self):
        with TemporaryDirectory() as directory:
            root = Path(directory)
            retained = root / "experiments/paper5/results/reader-build.v3.json"
            retained.parent.mkdir(parents=True)
            retained.write_text("retained baseline", encoding="utf-8")
            output = release.runtime(root)
            output.mkdir(parents=True)
            for name in release.RUNTIME_NAMES:
                (output / name).write_text("stale PASS", encoding="utf-8")
            release.clear_ci(root)
            self.assertEqual(retained.read_text(encoding="utf-8"), "retained baseline")
            self.assertFalse(any((output / name).exists() for name in release.RUNTIME_NAMES))

    def test_missing_runner_evidence_rejected(self):
        with TemporaryDirectory() as directory, patch.object(release, "runtime", return_value=Path(directory)):
            with self.assertRaises(FileNotFoundError):
                release.check_fresh()

    def test_unsafe_paths_rejected(self):
        for name in ("", "../outside", "/absolute", "C:/drive", "x\\y", "a/./b"):
            with self.subTest(name=name), self.assertRaises(ValueError):
                release.safe_name(name)

    def test_exact_replay_cannot_overwrite_frozen_result(self):
        source = release.ROOT / "experiments/paper5/exact/characteristic_zero_replay.py"
        result = subprocess.run([sys.executable, "-O", "-B", str(source), "--out", str(release.ROOT / release.EXACT)],
                                cwd=release.ROOT, capture_output=True, text=True)
        self.assertNotEqual(result.returncode, 0)
        self.assertIn("must not overwrite retained evidence", result.stderr)


class ExactArithmeticTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        source = release.ROOT / "experiments/paper5/exact/characteristic_zero_replay.py"
        tree = ast.parse(source.read_text(encoding="utf-8"))
        if any(isinstance(node, ast.Assert) for node in ast.walk(tree)):
            raise ValueError("exact checks must remain active under python -O")
        spec = importlib.util.spec_from_file_location(
            "paper5_modular_data", source.with_name("rubik_depth_separation_audit.py"))
        module = importlib.util.module_from_spec(spec)
        spec.loader.exec_module(module)
        definitions = [node for node in tree.body if isinstance(node, ast.FunctionDef)
                       and node.name in {"require", "rank_basis", "rank_fast", "mm"}]
        cls.context = {"np": np, "DomainMatrix": DomainMatrix, "ZZ": ZZ, "a": module,
                       "pmod": 1000003, "root": 499501, "math": math,
                       "stats": {"candidates": 0, "exact_null_tests": 0, "largest_annihilator_coeff": 0}}
        exec(compile(ast.Module(body=definitions, type_ignores=[]), str(source), "exec"), cls.context)

    def test_field_linear_dependence(self):
        v = np.array([[1, 2], [0, 1]], dtype=np.int64)
        omega_v = np.array([-v[1], v[0] - v[1]])
        for name in ("rank_basis", "rank_fast"):
            with self.subTest(name=name):
                self.assertEqual(len(self.context[name]([v, omega_v], 2)), 1)

    def test_bad_prime_cannot_silently_supply_an_upper_bound(self):
        rows = [np.array([[1, 1], [0, 0]]), np.array([[1, 1 + 1000003], [0, 0]])]
        for name in ("rank_basis", "rank_fast"):
            with self.subTest(name=name), self.assertRaisesRegex(ValueError, "upper bound failed"):
                self.context[name](rows, 2)

    def test_integer_overflow_is_rejected(self):
        huge = np.full((2, 2, 2), 2**40, dtype=np.int64)
        with self.assertRaisesRegex(ValueError, "matrix arithmetic bound"):
            self.context["mm"](huge, huge)

    def test_displayed_hyperplane_and_depth_data(self):
        record = release.read(release.ROOT, release.EXACT)
        real = [1, -2, 2, -1, 1, 0, 0, -1]
        omega = [0, 0, 0, 0, 2, 0, 0, -2]
        functional = Matrix([real + [-x for x in omega],
                             omega + [x - y for x, y in zip(real, omega)]])
        annihilator = Matrix(record["s4_d2_annihilators"])
        self.assertEqual(functional.col_join(annihilator).rank(), 2)
        active = [v for v in record["lie_corner_profiles_d1_to_d7"].values() if v[-1]]
        self.assertEqual(Counter(v.index(v[-1]) + 1 for v in active), {3: 6, 4: 4, 5: 2})
        self.assertEqual(sum(v[-1] for v in active), 186)


if __name__ == "__main__":
    unittest.main()

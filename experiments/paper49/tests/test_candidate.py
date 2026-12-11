"""Regression checks for the published contract and the candidate file gate."""

from __future__ import annotations

import importlib.util
from itertools import combinations, product
import json
from pathlib import Path
import random
import shutil
import subprocess
import sys

import pytest


PACKAGE = Path(__file__).resolve().parents[1]
ROOT = PACKAGE.parents[1]


def load(name, path):
    spec = importlib.util.spec_from_file_location(name, path)
    module = importlib.util.module_from_spec(spec)
    sys.modules[name] = module
    spec.loader.exec_module(module)
    return module


gate = load("paper49_test_gate", PACKAGE / "validation/validate_candidate.py")
replay = load("paper49_test_controls", PACKAGE / "validation/replay_controls.py")
lean = load("paper49_test_lean", PACKAGE / "validation/replay_lean.py")
local = sys.modules["local_restriction"]


@pytest.mark.parametrize("n", range(3, 13))
def test_restriction_blocks_cover_every_edge_pair(n):
    blocks = local.edge_blocks(n)
    assert len(blocks) == (1 if n <= 4 else n * (n - 3) // 2)
    assert len(blocks) == len(set(blocks))
    edges = [{i, (i + 1) % n} for i in range(n)]
    for a, b in combinations(edges, 2):
        assert any(a | b <= set(block) for block in blocks)


@pytest.mark.parametrize("n", (0, 1, 2))
def test_restriction_domain_is_explicit(n):
    with pytest.raises(ValueError, match="at least three"):
        local.edge_blocks(n)


def test_max_push_is_nonexpansive_on_signed_fixtures():
    rng = random.Random(49)
    for targets in product(range(3), repeat=4):
        x = [rng.randint(-9, 9) for _ in targets]
        y = [rng.randint(-9, 9) for _ in targets]
        a, b = (local.max_push(z, targets, 3) for z in (x, y))
        assert sum((u - v) ** 2 for u, v in zip(a, b)) <= sum(
            (u - v) ** 2 for u, v in zip(x, y))


@pytest.mark.parametrize("n", (3, 4, 5))
def test_rotation_permutation_and_collapse_idempotence(n):
    for block in local.LocalRealization(n).blocks:
        assert sorted(block.p) == list(range(len(block.p)))
        assert all(block.d[block.d[i]] == block.d[i] for i in range(len(block.d)))
        for start in range(len(block.p)):
            end = start
            for _ in range(n):
                end = block.p[end]
            assert end == start


def test_complete_bounded_control_matches_retained_result():
    result = replay.compute()
    assert result == json.loads((PACKAGE / "results/local-controls.v1.json").read_text(encoding="utf-8"))
    assert [case["quotient_states"] for case in result["cases"]] == [27, 220, 2025]


@pytest.fixture
def extracted(tmp_path):
    files = gate.inventory(ROOT)
    for relative in (*files, gate.MANIFEST):
        target = tmp_path / relative
        target.parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(ROOT / relative, target)
    assert gate.verify(tmp_path) == len(files)
    return tmp_path


def test_unchanged_extraction_passes(extracted):
    assert gate.verify(extracted) > 100


@pytest.mark.parametrize("change", ("source", "control", "workflow", "missing", "extra", "undeclared-cache"))
def test_changed_or_incomplete_candidate_is_rejected(extracted, change):
    if change == "source":
        path = extracted / "experiments/paper49/lean/WitnessGeometry/ProductVariance.lean"
        path.write_bytes(path.read_bytes() + b"\n")
    elif change == "control":
        path = extracted / "experiments/paper49/controls/upstream/circular_log_quotients.py"
        path.write_bytes(path.read_bytes() + b"\n")
    elif change == "workflow":
        path = extracted / gate.EXECUTION_FILES[0]
        path.write_bytes(path.read_bytes() + b"\n")
    elif change == "missing":
        (extracted / "papers/paper49/references-v1.bib").unlink()
    else:
        relative = ("experiments/paper49/lean/actual_grid/.lake/unexpected" if change == "undeclared-cache"
                    else "papers/paper49/unlisted.txt")
        path = extracted / relative
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_bytes(b"unlisted\n")
    with pytest.raises(ValueError, match="(?:file-set|digest) drift"):
        gate.verify(extracted)


def test_declared_caches_do_not_enter_inventory(extracted):
    for relative in sorted(gate.LAKE_CACHES) + ["experiments/paper49/tests/__pycache__"]:
        path = extracted / relative / "ignored"
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_bytes(b"cache\n")
    assert gate.verify(extracted) > 100


def test_failed_optimized_run_removes_old_receipt(extracted):
    receipt = extracted / gate.RUN_RECEIPT
    receipt.write_text('{"status":"PASS_OLD"}', encoding="utf-8")
    (extracted / "papers/paper49/references-v1.bib").unlink()
    run = subprocess.run([sys.executable, "-O", "-B", "experiments/paper49/validation/validate_candidate.py"],
                         cwd=extracted, text=True, capture_output=True, encoding="utf-8")
    assert run.returncode == 1
    assert "file-set drift" in run.stderr
    assert not receipt.exists()


def test_audit_parser_matches_private_names_without_accepting_other_constants(tmp_path):
    source = tmp_path / "Example.lean"
    source.write_text("private theorem local_step : True := trivial\n#print axioms local_step\n", encoding="utf-8")
    printed = "'_private.Example.0.WitnessGeometry.Example.local_step' depends on axioms: [propext]"
    result = lean.check_audits(source, printed, 1, "WitnessGeometry.Example.")
    assert result[0]["axioms"] == ["propext"]
    for bad in (printed.replace("Example.0.", "Other.0."),
                printed.replace("local_step'", "unrelated'"),
                printed.replace("[propext]", "[sorryAx]")):
        with pytest.raises(ValueError):
            lean.check_audits(source, bad, 1, "WitnessGeometry.Example.")

"""Negative controls for the release gate, including optimized Python."""

import importlib.util
import copy
import json
from pathlib import Path
import shutil
import subprocess
import sys

import pytest


PACKAGE = Path(__file__).resolve().parents[1]
ROOT = PACKAGE.parents[1]
SPEC = importlib.util.spec_from_file_location("paper48_gate", PACKAGE / "validation/validate_candidate.py")
gate = importlib.util.module_from_spec(SPEC)
SPEC.loader.exec_module(gate)
sys.path.insert(0, str(PACKAGE / "validation"))
import write_ci_receipt as ci_receipt


@pytest.fixture
def candidate(tmp_path):
    for owner in gate.OWNED:
        shutil.copytree(ROOT / owner, tmp_path / owner,
                        ignore=shutil.ignore_patterns(*gate.IGNORED_DIRS))
    for relative in gate.EXECUTION_FILES:
        path = tmp_path / relative
        path.parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(ROOT / relative, path)
    return tmp_path


def test_current_candidate_passes():
    assert gate.verify(ROOT) > 100


@pytest.mark.parametrize("mutation", ["changed", "added", "removed"])
def test_owned_inputs_are_closed(candidate, mutation):
    path = candidate / "experiments/paper48/controls/two_packet_depth.py"
    if mutation == "changed":
        path.write_bytes(path.read_bytes() + b"\n# mutation\n")
    elif mutation == "added":
        path.with_name("unlisted.py").write_text("pass\n")
    else:
        path.unlink()
    with pytest.raises(ValueError, match="drift"):
        gate.verify(candidate)


def test_cache_exception_is_narrow(candidate):
    path = candidate / "experiments/paper48/controls/__pycache__"
    path.mkdir()
    (path / "ignored.pyc").write_bytes(b"cache")
    assert gate.verify(candidate) > 100


def test_optimized_cli_rejects_a_mutation(candidate):
    path = candidate / "experiments/paper48/controls/circular_log_quotients.py"
    path.write_bytes(path.read_bytes() + b"\n# mutation\n")
    result = subprocess.run([sys.executable, "-O", "-B",
                             str(candidate / "experiments/paper48/validation/validate_candidate.py")],
                            capture_output=True, text=True)
    assert result.returncode == 1 and "digest drift" in result.stderr
    assert not (candidate / gate.RUN_RECEIPT).exists()


def test_workflow_is_a_bound_execution_input(candidate):
    path = candidate / ".github/workflows/paper48-candidate.yml"
    path.write_bytes(path.read_bytes() + b"\n# mutation\n")
    with pytest.raises(ValueError, match="digest drift"):
        gate.verify(candidate)


def test_matching_fresh_proof_receipt_is_admitted():
    retained = json.loads((PACKAGE / "results/lean-replay.v1.json").read_text(encoding="utf-8"))
    ci_receipt.verify_replay(copy.deepcopy(retained), retained)


@pytest.mark.parametrize("key", ["inputs", "external_dependencies", "audit_count", "audited_declarations"])
def test_runner_receipt_cannot_change_proof_identity(key):
    retained = json.loads((PACKAGE / "results/lean-replay.v1.json").read_text(encoding="utf-8"))
    fresh = copy.deepcopy(retained)
    fresh[key] = {} if key == "inputs" else 29 if key == "audit_count" else []
    with pytest.raises(ValueError, match="runner replay differs"):
        ci_receipt.verify_replay(fresh, retained)

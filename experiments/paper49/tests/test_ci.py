"""CI configuration and fresh-receipt rejection paths for Paper XLIX."""

from __future__ import annotations

from copy import deepcopy
import json
from pathlib import Path
import sys

import pytest
import yaml


PACKAGE = Path(__file__).resolve().parents[1]
ROOT = PACKAGE.parents[1]
sys.path.insert(0, str(PACKAGE / "validation"))
import validate_candidate as gate
import write_ci_receipt as ci


def retained_replay():
    return json.loads((PACKAGE / "results/lean-replay.v1.json").read_text(encoding="utf-8"))


def test_workflow_uses_head_checkout_and_only_fresh_successful_evidence():
    path = ROOT / gate.EXECUTION_FILES[0]
    workflow = yaml.load(path.read_text(encoding="utf-8"), Loader=yaml.BaseLoader)
    assert workflow["permissions"] == {"contents": "read"}
    assert set(workflow["on"]) == {"pull_request", "push", "workflow_dispatch"}
    steps = workflow["jobs"]["finite-controls-and-lean"]["steps"]
    assert steps[0]["with"]["ref"] == "${{ github.event.pull_request.head.sha || github.sha }}"
    runs = [step["run"] for step in steps if "run" in step]
    assert any("python -O -B experiments/paper49/validation/validate_candidate.py" == run for run in runs)
    assert any("replay_controls.py" in run for run in runs)
    assert any('replay_lean.py --receipt "$RUNNER_TEMP/paper49-lean-replay.json"' in run for run in runs)
    assert all("--write-manifest" not in run for run in runs)
    upload = steps[-1]
    assert upload["if"] == "success()"
    assert upload["with"]["if-no-files-found"] == "error"
    assert all(path.startswith("${{ runner.temp }}/paper49-")
               for path in upload["with"]["path"].splitlines())
    assert "results/" not in upload["with"]["path"]


def test_equivalent_linux_replay_is_accepted():
    retained = retained_replay()
    fresh = deepcopy(retained)
    fresh["lean_version"] = fresh["lean_version"].replace("x86_64-w64-windows-gnu", "x86_64-unknown-linux-gnu")
    ci.verify_replay(fresh, retained)


@pytest.mark.parametrize("change", ("status", "inputs", "dependencies", "missing-audit", "axioms", "strictness", "compiler"))
def test_changed_or_incomplete_runner_replay_is_rejected(change):
    retained = retained_replay()
    fresh = deepcopy(retained)
    if change == "status":
        fresh["status"] = "FAIL"
    elif change == "inputs":
        fresh["inputs"][next(iter(fresh["inputs"]))] = "0" * 64
    elif change == "dependencies":
        fresh["external_dependencies"][0]["rev"] = "0" * 40
    elif change == "missing-audit":
        fresh["audited_declarations"].pop()
    elif change == "axioms":
        fresh["audited_declarations"][0]["axioms"] = ["sorryAx"]
    elif change == "strictness":
        fresh["actual_adapter_warnings_as_errors"] = False
    else:
        fresh["lean_version"] = fresh["lean_version"].replace("4.33.0", "4.32.0")
    with pytest.raises(ValueError):
        ci.verify_replay(fresh, retained)


def test_checked_in_receipt_cannot_be_presented_as_fresh_runner_output(tmp_path):
    with pytest.raises(ValueError, match="RUNNER_TEMP"):
        ci.verify_runner_paths(PACKAGE / "results/lean-replay.v1.json", tmp_path / "acceptance.json", tmp_path)
    with pytest.raises(ValueError, match="must differ"):
        ci.verify_runner_paths(tmp_path / "same.json", tmp_path / "same.json", tmp_path)
    ci.verify_runner_paths(tmp_path / "lean.json", tmp_path / "acceptance.json", tmp_path)


def test_abstract_and_affine_theorem_keep_state_gap_and_margin_distinct():
    manuscript = (ROOT / "papers/paper49/Paper XLIX.md").read_text(encoding="utf-8")
    abstract = manuscript.split("## Abstract\n", 1)[1].split("**Keywords:", 1)[0]
    assert "optimal order of normalized affine log-readout margin" in abstract
    assert "The optimal polynomial-dimensional state gap remains open." in abstract
    assert "The latter gap is optimal" not in abstract
    statement = manuscript.split("**Theorem 3 ", 1)[1].split("**Proof.**", 1)[0]
    assert "unit-ball realization satisfying (1)" in statement

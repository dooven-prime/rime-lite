"""Bind fresh successful GitHub-runner proof evidence to the XLIX candidate."""

from __future__ import annotations

import argparse
import json
import os
from pathlib import Path
import subprocess

import validate_candidate as gate


def verify_replay(fresh, retained):
    gate.require(fresh["status"] == "PASS_STRICT_LOCAL_LEAN_REPLAY", "fresh Lean replay did not pass")
    keys = ("inputs", "external_dependencies", "generic_audit_count", "actual_audit_count",
            "audit_count", "audited_declarations", "generic_warnings_as_errors",
            "actual_adapter_warnings_as_errors", "upstream_warning_policy")
    for key in keys:
        gate.require(fresh[key] == retained[key], f"runner replay differs from frozen proof inputs: {key}")
    gate.require(fresh["audit_count"] == 75 and fresh["generic_warnings_as_errors"] and
                 fresh["actual_adapter_warnings_as_errors"], "runner audit is incomplete or not strict")
    gate.require("version 4.33.0," in fresh["lean_version"] and
                 "commit d8b18978322de05a8f3dba51ef03cf5461676c17," in fresh["lean_version"],
                 "unexpected runner Lean version")


def verify_runner_paths(lean_receipt, output, temporary_root):
    root = temporary_root.resolve()
    gate.require(lean_receipt.resolve().is_relative_to(root), "fresh proof receipt must be in RUNNER_TEMP")
    gate.require(output.resolve().is_relative_to(root), "acceptance receipt must be in RUNNER_TEMP")
    gate.require(lean_receipt.resolve() != output.resolve(), "proof and acceptance receipts must differ")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean-receipt", type=Path, required=True)
    parser.add_argument("--output", type=Path, required=True)
    args = parser.parse_args()
    args.output.unlink(missing_ok=True)
    gate.require(os.environ.get("GITHUB_ACTIONS") == "true", "a GitHub runner is required")
    verify_runner_paths(args.lean_receipt, args.output, Path(os.environ["RUNNER_TEMP"]))
    count = gate.verify(gate.ROOT)
    fresh = json.loads(args.lean_receipt.read_text(encoding="utf-8"))
    retained = json.loads((gate.PACKAGE / "results/lean-replay.v1.json").read_text(encoding="utf-8"))
    verify_replay(fresh, retained)
    commit = subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=gate.ROOT, text=True).strip()
    gate.require(commit == os.environ["PAPER49_CANDIDATE_SHA"], "runner checkout differs from the candidate commit")
    run_id, attempt = os.environ["GITHUB_RUN_ID"], os.environ["GITHUB_RUN_ATTEMPT"]
    gate.require(run_id.isdecimal() and attempt.isdecimal(), "unexpected GitHub run identity")
    reader = json.loads((gate.PACKAGE / "results/reader-build.v1.json").read_text(encoding="utf-8"))
    receipt = {
        "status": "PASS_GITHUB_CANDIDATE_REPLAY", "publication_identity": None,
        "commit": commit, "event": os.environ["GITHUB_EVENT_NAME"], "event_commit": os.environ["GITHUB_SHA"],
        "run_id": run_id, "run_attempt": attempt,
        "run_url": f"https://github.com/{os.environ['GITHUB_REPOSITORY']}/actions/runs/{run_id}",
        "manifest_sha256": gate.digest(gate.ROOT / gate.MANIFEST), "bound_files": count,
        "workflow_sha256": gate.digest(gate.ROOT / gate.EXECUTION_FILES[0]),
        "reader_pdf_sha256": reader["reader_pdf_sha256"],
        "fresh_lean_receipt_sha256": gate.digest(args.lean_receipt), "audited_declarations": fresh["audit_count"],
        "scope": "retained reader byte verification, finite controls, fresh strict XLIX build and 75 axiom audits; no CI PDF build or publication claimed",
    }
    args.output.parent.mkdir(parents=True, exist_ok=True)
    args.output.write_text(json.dumps(receipt, indent=2) + "\n", encoding="utf-8", newline="\n")
    print(f"PASS runner acceptance: {commit}, {count} files, 75 audited declarations")


if __name__ == "__main__":
    main()

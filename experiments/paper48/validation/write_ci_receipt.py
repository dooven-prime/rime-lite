"""Bind fresh successful GitHub-runner proof evidence to the frozen candidate."""

from __future__ import annotations

import argparse
import json
import os
from pathlib import Path
import subprocess

import validate_candidate as gate


def verify_replay(fresh, retained):
    gate.require(fresh["status"] == "PASS_LOCAL_LEAN_REPLAY", "fresh Lean replay did not pass")
    for key in ("inputs", "external_dependencies", "audit_count", "audited_declarations"):
        gate.require(fresh[key] == retained[key], f"runner replay differs from frozen proof inputs: {key}")
    gate.require(fresh["audit_count"] == 30, "runner audit is incomplete")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean-receipt", type=Path, required=True)
    parser.add_argument("--output", type=Path, required=True)
    args = parser.parse_args()
    args.output.unlink(missing_ok=True)
    gate.require(os.environ.get("GITHUB_ACTIONS") == "true", "a GitHub runner is required")
    count = gate.verify(gate.ROOT)
    fresh = json.loads(args.lean_receipt.read_text(encoding="utf-8"))
    retained = json.loads((gate.PACKAGE / "results/lean-replay.v1.json").read_text(encoding="utf-8"))
    verify_replay(fresh, retained)
    commit = subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=gate.ROOT, text=True).strip()
    gate.require(commit == os.environ["PAPER48_CANDIDATE_SHA"], "runner checkout does not match the candidate commit")
    run_id = os.environ["GITHUB_RUN_ID"]
    gate.require(run_id.isdecimal(), "unexpected GitHub run identity")
    reader = json.loads((gate.PACKAGE / "results/reader-build.v1.json").read_text(encoding="utf-8"))
    receipt = {
        "status": "PASS_GITHUB_CANDIDATE_REPLAY", "publication_identity": None,
        "commit": commit, "event": os.environ["GITHUB_EVENT_NAME"],
        "event_commit": os.environ["GITHUB_SHA"],
        "run_id": run_id, "run_attempt": os.environ["GITHUB_RUN_ATTEMPT"],
        "run_url": f"https://github.com/{os.environ['GITHUB_REPOSITORY']}/actions/runs/{run_id}",
        "manifest_sha256": gate.digest(gate.ROOT / gate.MANIFEST),
        "bound_files": count, "reader_pdf_sha256": reader["reader_pdf_sha256"],
        "fresh_lean_receipt_sha256": gate.digest(args.lean_receipt),
        "audited_declarations": fresh["audit_count"],
        "scope": "exact retained reader bytes, finite controls and fresh Lean build/audits; not a new PDF build or a Zenodo publication",
    }
    args.output.parent.mkdir(parents=True, exist_ok=True)
    args.output.write_text(json.dumps(receipt, indent=2) + "\n", encoding="utf-8", newline="\n")
    print(f"PASS runner acceptance: {commit}, {count} files, 30 audited declarations")


if __name__ == "__main__":
    main()

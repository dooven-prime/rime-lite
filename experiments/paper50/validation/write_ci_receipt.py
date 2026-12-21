"""Write fresh runner-bound evidence; never upload a retained local PASS as CI evidence."""

from __future__ import annotations

import argparse
import json
import os
from pathlib import Path
import subprocess

import validate_candidate as gate


def verify_fresh(root, fresh, retained):
    for key in ("inputs", "external_dependencies", "warning_count", "local_and_vendored_module_count",
                "audit_count", "audited_declarations", "upstream_xlix_audit_count", "upstream_xlix_audits"):
        gate.require(fresh[key] == retained[key], f"runner replay differs from candidate: {key}")
    record = json.loads((root / gate.source_gate.MANIFEST).read_bytes())
    gate.verify_lean_receipt(root, fresh, record)


def verify_paths(lean_receipt, output, root):
    runtime = root / "output/paper50-ci"
    gate.require(lean_receipt.resolve().is_relative_to(runtime), "fresh Lean receipt must be in output/paper50-ci/")
    gate.require(output.resolve().is_relative_to(runtime), "CI acceptance must be in output/paper50-ci/")
    gate.require(lean_receipt.resolve() != output.resolve(), "proof and acceptance receipts must differ")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean-receipt", type=Path, required=True)
    parser.add_argument("--output", type=Path, required=True)
    args = parser.parse_args()
    verify_paths(args.lean_receipt, args.output, gate.ROOT)
    args.output.unlink(missing_ok=True)
    gate.require(os.environ.get("GITHUB_ACTIONS") == "true", "a GitHub runner is required")
    count = gate.verify(check_git=True)
    fresh = json.loads(args.lean_receipt.read_bytes())
    retained = json.loads((gate.ROOT / gate.PACKAGE / "results/lean-replay.v1.json").read_bytes())
    verify_fresh(gate.ROOT, fresh, retained)
    for suffix, key in ((".build.log", "build_log_sha256"), (".audit.log", "audit_log_sha256"),
                        (".upstream-audit.log", "upstream_audit_log_sha256")):
        gate.require(gate.digest(args.lean_receipt.with_suffix(suffix)) == fresh[key], "fresh runner log differs")
    commit = subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=gate.ROOT, text=True).strip()
    gate.require(commit == os.environ["PAPER50_CANDIDATE_SHA"], "runner checkout differs from candidate commit")
    run_id, attempt = os.environ["GITHUB_RUN_ID"], os.environ["GITHUB_RUN_ATTEMPT"]
    gate.require(run_id.isdecimal() and attempt.isdecimal(), "invalid GitHub run identity")
    reader = json.loads((gate.ROOT / gate.PACKAGE / "results/reader-build.v1.json").read_bytes())
    receipt = {"status": "PASS_GITHUB_CANDIDATE_REPLAY", "publication_identity": None,
               "commit": commit, "event": os.environ["GITHUB_EVENT_NAME"], "event_commit": os.environ["GITHUB_SHA"],
               "run_id": run_id, "run_attempt": attempt,
               "run_url": f"https://github.com/{os.environ['GITHUB_REPOSITORY']}/actions/runs/{run_id}",
               "manifest_sha256": gate.digest(gate.ROOT / gate.MANIFEST), "bound_files": count,
               "workflow_sha256": gate.digest(gate.ROOT / gate.WORKFLOW),
               "reader_pdf_sha256": reader["reader_pdf_sha256"],
               "fresh_lean_receipt_sha256": gate.digest(args.lean_receipt),
               "audit_count": fresh["audit_count"], "upstream_xlix_audit_count": fresh["upstream_xlix_audit_count"],
               "scope": "Retained PDF bytes, finite controls, fresh strict author-source build and axiom audits. No CI PDF build or publication claimed."}
    args.output.parent.mkdir(parents=True, exist_ok=True)
    args.output.write_text(json.dumps(receipt, indent=2) + "\n", encoding="utf-8", newline="\n")
    print(f"PASS runner acceptance: {commit}, {count} files, 120 + 51 axiom audits")


if __name__ == "__main__":
    main()

"""Write fresh GitHub-bound XLV v2 acceptance only after strict replay succeeds."""

import argparse
import json
import os
from pathlib import Path
import subprocess

from validate_v2_candidate import PACKAGE, ROOT, MANIFEST, check_lean_receipt, read_json, sha, validate, require


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean-receipt", type=Path, required=True)
    parser.add_argument("--output", type=Path, required=True)
    args = parser.parse_args()
    output = args.output.resolve()
    require(not output.is_relative_to(ROOT) or output.is_relative_to(ROOT / "output"), "unsafe acceptance output")
    output.unlink(missing_ok=True)
    validate()
    source = args.lean_receipt.resolve()
    require(not source.is_relative_to(ROOT / PACKAGE), "committed evidence cannot stand in for runner evidence")
    retained = read_json(ROOT / PACKAGE / "results/lean-replay.v2.json")
    fresh = read_json(source)
    check_lean_receipt(fresh, retained["inputs"], [row["declaration"] for row in retained["audited_declarations"]])
    require(fresh["audited_declarations"] == retained["audited_declarations"] and
            fresh["external_dependencies"] == retained["external_dependencies"], "runner proof scope differs")
    commit = subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=ROOT, text=True).strip()
    require(os.environ.get("GITHUB_ACTIONS") == "true" and
            os.environ.get("PAPER45_V2_CANDIDATE_SHA") == commit, "runner checkout identity differs")
    keys = ("GITHUB_RUN_ID", "GITHUB_RUN_ATTEMPT", "GITHUB_JOB")
    require(all(os.environ.get(key) for key in keys), "missing runner identity")
    receipt = {"status": "PASS_GITHUB_XLV_V2_REPLAY", "commit": commit,
               "candidate_manifest_sha256": sha(ROOT / MANIFEST), "fresh_lean_receipt_sha256": sha(source),
               "audit_count": fresh["audit_count"], "warning_count": 0,
               "runner": {key: os.environ[key] for key in keys}, "publication_identity": None}
    output.parent.mkdir(parents=True, exist_ok=True)
    output.write_text(json.dumps(receipt, indent=2) + "\n", encoding="utf-8", newline="\n")
    print("PASS fresh GitHub XLV v2 acceptance")


if __name__ == "__main__":
    main()

"""Build Paper II sources and audit all declared targets with a separate runtime receipt."""

from __future__ import annotations

import argparse
import json
import os
from pathlib import Path
import re
import subprocess
import sys

from validate_sources_v3 import MANIFEST, PREFIX, ROOT, require, sha, verify


LEAN = ROOT / PREFIX
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}


def dependencies():
    locked = json.loads((LEAN / "lake-manifest.json").read_bytes())["packages"]
    for item in locked:
        path = LEAN / ".lake/packages" / item["name"]
        require(path.is_dir(), f"missing dependency: {item['name']}; install its pinned cache first")
        actual = subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=path, text=True).strip()
        require(actual == item["rev"], f"dependency revision differs: {item['name']}")
        dirty = subprocess.check_output(["git", "status", "--porcelain"], cwd=path, text=True).strip()
        require(not dirty, f"dependency source checkout is not clean: {item['name']}")
    return locked


def audit_records(output, expected):
    records = re.findall(
        r"'([^']+)' (?:depends on axioms:\s*\[([^]]*)\]|does not depend on any axioms)", output)
    require([name for name, _ in records] == expected and len(set(expected)) == 81,
            "audit must cover exactly the 81 declared targets in order")
    result = []
    for name, text in records:
        axioms = sorted(item.strip() for item in text.split(",") if item.strip())
        require(set(axioms) <= ALLOWED, f"unexpected axiom in {name}: {axioms}")
        result.append({"declaration": name, "axioms": axioms})
    return result


def inputs(record, root=ROOT):
    names = {name for name in record["files"] if name.startswith(PREFIX)}
    names.update((MANIFEST, "experiments/paper2/validation/validate_sources_v3.py",
                  "experiments/paper2/validation/replay_v3_lean.py"))
    return {name: sha((Path(root) / name).read_bytes()) for name in sorted(names)}


def run(command, destination):
    result = subprocess.run(command, cwd=LEAN, text=True, encoding="utf-8",
                            errors="replace", capture_output=True)
    output = result.stdout + result.stderr
    destination.write_text(output, encoding="utf-8", newline="\n")
    require(result.returncode == 0, f"Lean command failed; see {destination}")
    require(not re.search(r"(?im)^warning:|^error:", output), f"Lean diagnostics not clean; see {destination}")
    return output


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lake", default=os.environ.get("RIME_LAKE_EXE", "lake"))
    parser.add_argument("--receipt", type=Path, default=ROOT / "output/paper2-v3/lean-replay.run.json")
    args = parser.parse_args()
    destination = args.receipt.resolve()
    require(destination.is_relative_to(ROOT / "output"), "runtime receipts must remain under root output/")
    destination.parent.mkdir(parents=True, exist_ok=True)
    destination.unlink(missing_ok=True)
    verify()
    record = json.loads((ROOT / MANIFEST).read_bytes())
    before = inputs(record)
    pinned = dependencies()
    cached = (LEAN / ".lake/build").exists()
    version = subprocess.check_output([args.lake, "env", "lean", "--version"], cwd=LEAN,
                                      text=True, encoding="utf-8", errors="replace").strip()
    require("version 4.33.0," in version and
            "commit d8b18978322de05a8f3dba51ef03cf5461676c17," in version,
            f"unexpected compiler: {version}")
    print("Rebuilding Paper II with warnings as errors", flush=True)
    targets = ["RubikSpectralCert", "Paper2", "Paper2AxiomAudit"]
    run([args.lake, "--no-cache", "--wfail", "build", *targets], destination.with_suffix(".build.log"))
    output = run([args.lake, "env", "lean", "-DwarningAsError=true", "Paper2AxiomAudit.lean"],
                 destination.with_suffix(".audit.log"))
    audited = audit_records(output, record["lean"]["audit_targets"])
    verify()
    require(inputs(record) == before and dependencies() == pinned, "proof inputs changed during replay")
    receipt = {
        "status": "PASS_STRICT_PAPER2_V3_LOCAL_REPLAY", "publication_identity": None,
        "lean_version": version, "inputs": before, "external_dependencies": pinned,
        "audit_count": len(audited), "audited_declarations": audited,
        "warnings_as_errors": True, "warning_count": 0,
        "build_targets": targets,
        "build_log_sha256": sha(destination.with_suffix(".build.log").read_bytes()),
        "audit_log_sha256": sha(destination.with_suffix(".audit.log").read_bytes()),
        "local_build_cache_present_at_start": cached,
        "runtime_receipt_separate_from_retained_evidence": True,
        "network_cold_mathlib_build_claimed": False,
        "scope": "Paper II and vendored Paper I sources; 81-target kernel audit, not reader/release acceptance.",
    }
    destination.write_text(json.dumps(receipt, indent=2) + "\n", encoding="utf-8", newline="\n")
    print(f"PASS Paper II v3: strict local build and {len(audited)} axiom audits")


if __name__ == "__main__":
    try:
        main()
    except (OSError, ValueError, KeyError, subprocess.CalledProcessError) as error:
        print(f"FAIL Paper II v3 replay: {error}", file=sys.stderr)
        raise SystemExit(1)

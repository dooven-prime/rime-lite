"""Build the fixed Paper I/II dependencies and audit the Paper IV v3 adaptation."""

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


def dependencies():
    locked = json.loads((LEAN / "lake-manifest.json").read_bytes())["packages"]
    for item in locked:
        path = LEAN / ".lake/packages" / item["name"]
        actual = subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=path, text=True).strip()
        dirty = subprocess.check_output(["git", "status", "--porcelain"], cwd=path, text=True).strip()
        require(actual == item["rev"] and not dirty, f"dependency revision/cleanliness differs: {item['name']}")
    return locked


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lake", default=os.environ.get("RIME_LAKE_EXE", "lake"))
    args = parser.parse_args()
    output = ROOT / "output/paper4-v3"
    output.mkdir(parents=True, exist_ok=True)
    receipt_path = output / "dependency-replay.run.json"
    receipt_path.unlink(missing_ok=True)
    verify()
    record = json.loads((ROOT / MANIFEST).read_bytes())
    names = {path for path in record["files"] if path.startswith(PREFIX)} | {
        MANIFEST, "experiments/paper4/validation/validate_sources_v3.py",
        "experiments/paper4/validation/replay_v3_lean.py"}
    inputs = {path: sha((ROOT / path).read_bytes()) for path in sorted(names)}
    locked = dependencies()
    cached = (LEAN / ".lake/build").exists()
    version = subprocess.check_output([args.lake, "env", "lean", "--version"], cwd=LEAN,
                                      text=True, encoding="utf-8", errors="replace").strip()
    require("version 4.33.0," in version and "commit d8b18978322de05a8f3dba51ef03cf5461676c17," in version,
            f"unexpected compiler: {version}")

    def run(command, suffix):
        path = output / f"dependency-replay.run.{suffix}.log"
        print("Running " + " ".join(command), flush=True)
        with path.open("w", encoding="utf-8", newline="\n") as log:
            result = subprocess.run([args.lake, *command], cwd=LEAN, stdout=log, stderr=subprocess.STDOUT)
        text = path.read_text(encoding="utf-8")
        require(result.returncode == 0 and not re.search(r"(?im)^warning:|^error:", text),
                f"Lean command failed or emitted diagnostics; see {path}")
        return text, sha(path.read_bytes())

    targets = ["RubikSpectralCert", "Paper2", "Paper4", "Paper4AxiomAudit"]
    _, build_hash = run(["--no-cache", "--wfail", "build", *targets], "build")
    text, audit_hash = run(["env", "lean", "-DwarningAsError=true", "Paper4AxiomAudit.lean"], "audit")
    records = re.findall(r"'([^']+)' (?:depends on axioms:\s*\[([^]]*)\]|does not depend on any axioms)", text)
    require([name for name, _ in records] == record["lean"]["audit_targets"] and len(records) == 34,
            "audit declaration coverage differs")
    audited = []
    for name, items in records:
        axioms = sorted(item.strip() for item in items.split(",") if item.strip())
        require(set(axioms) <= {"propext", "Classical.choice", "Quot.sound"}, f"unexpected axioms: {name}")
        audited.append({"declaration": name, "axioms": axioms})
    verify()
    require(dependencies() == locked and inputs == {path: sha((ROOT / path).read_bytes()) for path in inputs},
            "proof inputs changed during replay")
    receipt = {
        "status": "PASS_PAPER4_V3_FIXED_PAPER2_DEPENDENCY_REPLAY", "publication_identity": None,
        "lean_version": version, "inputs": inputs, "upstream": record["upstream"],
        "external_dependencies": locked, "audit_count": len(audited), "audited_declarations": audited,
        "warnings_as_errors": True, "warning_count": 0, "build_targets": targets,
        "build_log_sha256": build_hash, "audit_log_sha256": audit_hash,
        "local_package_build_cache_present_at_start": cached,
        "network_cold_mathlib_build_claimed": False,
        "scope": "Local proof dependency adaptation only; not reader, CI or release acceptance.",
    }
    receipt_path.write_text(json.dumps(receipt, indent=2) + "\n", encoding="utf-8", newline="\n")
    print("PASS Paper IV v3: four library builds, 34 axiom audits, zero warnings.")


if __name__ == "__main__":
    try:
        main()
    except (OSError, ValueError, KeyError, subprocess.CalledProcessError) as error:
        print(f"FAIL Paper IV v3 replay: {error}", file=sys.stderr)
        raise SystemExit(1)

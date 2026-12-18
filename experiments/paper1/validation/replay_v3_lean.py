"""Rebuild the extracted Paper I workspace and retain a separate runtime receipt."""

from __future__ import annotations

import argparse
import json
import os
from pathlib import Path
import re
import subprocess
import sys

from validate_v3_inputs import ALLOWED, MANIFEST, PACKAGE, ROOT, digest, require, verify


LEAN = ROOT / PACKAGE / "lean"


def receipt_destination(path):
    path = path.resolve()
    require(path.is_relative_to(ROOT / "output"), "runtime receipts must remain under root output/")
    return path


def dependencies():
    packages = json.loads((LEAN / "lake-manifest.json").read_bytes())["packages"]
    for item in packages:
        path = LEAN / ".lake/packages" / item["name"]
        require(path.is_dir(), f"missing external dependency: {item['name']}; install the pinned cache first")
        actual = subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=path, text=True).strip()
        require(actual == item["rev"], f"external dependency revision differs: {item['name']}")
    return packages


def audit_records(stdout, expected):
    records = re.findall(r"'([^']+)' (?:depends on axioms:\s*\[([^]]*)\]|does not depend on any axioms)", stdout)
    require([name for name, _ in records] == expected and len(set(expected)) == 48,
            "fresh audit does not cover exactly the declared 48 targets")
    result = []
    for name, dependencies_text in records:
        axioms = sorted(item.strip() for item in dependencies_text.split(",") if item.strip())
        require(set(axioms) <= ALLOWED, f"unexpected axiom in {name}: {axioms}")
        result.append({"declaration": name, "axioms": axioms})
    return result


def run(command, log):
    result = subprocess.run(command, cwd=LEAN, text=True, encoding="utf-8", errors="replace", capture_output=True)
    output = result.stdout + result.stderr
    log.write_text(output, encoding="utf-8", newline="\n")
    require(result.returncode == 0, f"Lean command failed; see {log}")
    require(not re.search(r"(?im)^warning:|^error:", output), f"Lean diagnostics are not clean; see {log}")
    return output


def inputs(manifest, root=ROOT):
    paths = {relative for relative in manifest["files"] if relative.startswith(f"{PACKAGE}/lean/")}
    paths.update((MANIFEST, f"{PACKAGE}/FORMALIZATION_MAP.v3.md"))
    paths.update(f"{PACKAGE}/validation/{name}" for name in (
        "import_v3_sources.py", "validate_v3_inputs.py", "replay_v3_lean.py"))
    return {relative: digest((Path(root) / relative).read_bytes()) for relative in sorted(paths)}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lake", default=os.environ.get("RIME_LAKE_EXE", "lake"))
    parser.add_argument("--receipt", type=Path, default=ROOT / "output/paper1-v3/lean-replay.run.json")
    args = parser.parse_args()
    destination = receipt_destination(args.receipt)
    destination.unlink(missing_ok=True)
    destination.parent.mkdir(parents=True, exist_ok=True)
    manifest = verify(proofs_only=True)
    before = inputs(manifest)
    pinned = dependencies()
    version = subprocess.check_output([args.lake, "env", "lean", "--version"], cwd=LEAN,
                                      text=True, encoding="utf-8", errors="replace").strip()
    require("version 4.33.0," in version and "commit d8b18978322de05a8f3dba51ef03cf5461676c17," in version,
            f"unexpected Lean compiler: {version}")
    print("Building the extracted Paper I proof sources with warnings as errors", flush=True)
    run([args.lake, "--no-cache", "--wfail", "build"], destination.with_suffix(".build.log"))
    output = run([args.lake, "env", "lean", "-DwarningAsError=true", "AxiomAudit.lean"],
                 destination.with_suffix(".audit.log"))
    audited = audit_records(output, manifest["lean"]["audit_declarations"])
    require(inputs(verify(proofs_only=True)) == before and dependencies() == pinned, "inputs changed during replay")
    receipt = {
        "status": "PASS_STRICT_PAPER1_V3_LOCAL_REPLAY", "publication_identity": None,
        "lean_version": version, "inputs": before, "external_dependencies": pinned,
        "audit_count": len(audited), "audited_declarations": audited,
        "warnings_as_errors": True, "warning_count": 0,
        "runtime_receipt_separate_from_retained_evidence": True,
        "paper_files_required_for_replay": False,
        "network_cold_mathlib_build_claimed": False,
        "scope": "Fresh local project build and the declared 48-target audit; not a reader or release acceptance.",
    }
    destination.write_text(json.dumps(receipt, indent=2) + "\n", encoding="utf-8", newline="\n")
    print(f"PASS Paper I v3: strict local build and {len(audited)} axiom audits")


if __name__ == "__main__":
    try:
        main()
    except (OSError, ValueError, KeyError, subprocess.CalledProcessError) as error:
        print(f"FAIL Paper I v3 Lean replay: {error}", file=sys.stderr)
        raise SystemExit(1)

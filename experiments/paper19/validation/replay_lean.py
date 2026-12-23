"""Strictly build the Paper XIX libraries and audit the declared Lean statements."""

from __future__ import annotations

import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys


ROOT = Path(__file__).resolve().parents[3]
PACKAGE = "experiments/paper19"
LEAN = ROOT / PACKAGE / "lean"
AUDIT = LEAN / "TransportCoarseGrainingAxiomAudit.lean"
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
TARGETS = [
    "RubikSpectralCert",
    "Paper2",
    "TransportCoarseGraining",
    "TransportCoarseGrainingAxiomAudit",
]


def require(condition, message):
    if not condition:
        raise ValueError(message)


def sha(data):
    return hashlib.sha256(data).hexdigest()


def audit_targets():
    names = re.findall(r"^#print axioms (\S+)\s*$", AUDIT.read_text(encoding="utf-8"), re.M)
    require(len(names) == len(set(names)) == 116, "audit must declare exactly 116 unique targets")
    return names


def audit_records(output, expected):
    records = re.findall(
        r"'(.+?)' (?:depends on axioms:\s*\[([^]]*)\]|does not depend on any axioms)",
        output,
    )
    require(
        [name for name, _ in records] == expected and len(set(expected)) == 116,
        "audit must cover exactly the 116 declared targets in order",
    )
    result = []
    for name, text in records:
        axioms = sorted(item.strip() for item in text.split(",") if item.strip())
        require(set(axioms) <= ALLOWED, f"unexpected axiom in {name}: {axioms}")
        result.append({"declaration": name, "axioms": axioms})
    return result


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


def lean_inputs():
    names = []
    for parent, dirs, files in os.walk(LEAN, followlinks=False):
        dirs[:] = [name for name in dirs if name != ".lake"]
        for name in files:
            path = Path(parent) / name
            names.append(path.relative_to(ROOT).as_posix())
    names.extend(
        (
            f"{PACKAGE}/FORMALIZATION_MAP.md",
            f"{PACKAGE}/validation/replay_lean.py",
        )
    )
    return {name: sha((ROOT / name).read_bytes()) for name in sorted(names)}


def run(command, destination, *, append=False):
    result = subprocess.run(
        command,
        cwd=LEAN,
        text=True,
        encoding="utf-8",
        errors="replace",
        capture_output=True,
    )
    output = result.stdout + result.stderr
    with destination.open("a" if append else "w", encoding="utf-8", newline="\n") as stream:
        stream.write(output)
    if result.returncode != 0:
        print(output[-16000:], file=sys.stderr, flush=True)
    require(result.returncode == 0, f"Lean command failed; see {destination}")
    require(
        not re.search(r"(?im)^warning:|^error:", output),
        f"Lean diagnostics not clean; see {destination}",
    )
    return output


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lake", default=os.environ.get("RIME_LAKE_EXE", "lake"))
    parser.add_argument("--receipt", type=Path, default=ROOT / "output/paper19-v1/lean-replay.run.json")
    args = parser.parse_args()
    destination = args.receipt.resolve()
    require(destination.is_relative_to(ROOT / "output"), "runtime receipts must remain under root output/")
    destination.parent.mkdir(parents=True, exist_ok=True)
    destination.unlink(missing_ok=True)
    expected = audit_targets()
    before = lean_inputs()
    pinned = dependencies()
    cached = (LEAN / ".lake/build").exists()
    version = subprocess.check_output(
        [args.lake, "env", "lean", "--version"],
        cwd=LEAN,
        text=True,
        encoding="utf-8",
        errors="replace",
    ).strip()
    require(
        "version 4.33.0," in version and "commit d8b18978322de05a8f3dba51ef03cf5461676c17," in version,
        f"unexpected compiler: {version}",
    )
    print("Rebuilding Paper XIX and vendored Paper I/II sources with warnings as errors", flush=True)
    build_log = destination.with_suffix(".build.log")
    build_log.unlink(missing_ok=True)
    run([args.lake, "--no-cache", "--wfail", "build", *TARGETS], build_log)
    output = run(
        [args.lake, "env", "lean", "-j1", "-DwarningAsError=true", "TransportCoarseGrainingAxiomAudit.lean"],
        destination.with_suffix(".audit.log"),
    )
    audited = audit_records(output, expected)
    require(lean_inputs() == before and dependencies() == pinned, "proof inputs changed during replay")
    receipt = {
        "status": "PASS_STRICT_PAPER19_V1_LOCAL_REPLAY",
        "publication_identity": None,
        "lean_version": version,
        "inputs": before,
        "external_dependencies": pinned,
        "audit_count": len(audited),
        "audited_declarations": audited,
        "warnings_as_errors": True,
        "warning_count": 0,
        "build_targets": TARGETS,
        "audit_elaboration_threads": 1,
        "build_log_sha256": sha(destination.with_suffix(".build.log").read_bytes()),
        "audit_log_sha256": sha(destination.with_suffix(".audit.log").read_bytes()),
        "local_build_cache_present_at_start": cached,
        "runtime_receipt_separate_from_retained_evidence": True,
        "network_cold_mathlib_build_claimed": False,
        "scope": "Paper XIX and vendored Paper I/II sources; 116-target kernel audit, not reader or release acceptance.",
    }
    destination.write_text(json.dumps(receipt, indent=2) + "\n", encoding="utf-8", newline="\n")
    print(f"PASS Paper XIX v1: strict local build and {len(audited)} axiom audits")


if __name__ == "__main__":
    try:
        main()
    except (OSError, ValueError, KeyError, subprocess.CalledProcessError) as error:
        print(f"FAIL Paper XIX v1 replay: {error}", file=sys.stderr)
        raise SystemExit(1)

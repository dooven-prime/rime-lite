"""Build Paper III and its published source closure; retain a separate runtime receipt."""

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
    require([name for name, _ in records] == expected and len(set(expected)) == 63,
            "audit must cover exactly the 63 declared targets in order")
    result = []
    for name, text in records:
        axioms = sorted(item.strip() for item in text.split(",") if item.strip())
        require(set(axioms) <= ALLOWED, f"unexpected axiom in {name}: {axioms}")
        result.append({"declaration": name, "axioms": axioms})
    return result


def inputs(record, root=ROOT):
    names = {name for name in record["files"] if name.startswith(PREFIX)}
    names.update((MANIFEST, "experiments/paper3/validation/validate_sources_v3.py",
                  "experiments/paper3/validation/replay_v3_lean.py"))
    return {name: sha((Path(root) / name).read_bytes()) for name in sorted(names)}


def module_order(record, root=ROOT):
    modules = {name.removeprefix(PREFIX).removesuffix(".lean").replace("/", "."): Path(root) / name
               for name in record["files"] if name.startswith(PREFIX) and name.endswith(".lean")}
    ordered, active, done = [], set(), set()

    def visit(name):
        if name in done:
            return
        require(name not in active, f"cyclic local import: {name}")
        active.add(name)
        source = modules[name].read_text(encoding="utf-8-sig")
        for line in re.findall(r"^import\s+([^\n]+)", source, re.M):
            for imported in line.split("--", 1)[0].split():
                if imported in modules:
                    visit(imported)
        active.remove(name)
        done.add(name)
        ordered.append(name)

    for name in sorted(modules):
        visit(name)
    return ordered


def run(command, destination, *, append=False):
    result = subprocess.run(command, cwd=LEAN, text=True, encoding="utf-8",
                            errors="replace", capture_output=True)
    output = result.stdout + result.stderr
    with destination.open("a" if append else "w", encoding="utf-8", newline="\n") as stream:
        stream.write(output)
    if result.returncode != 0:
        print(output[-16000:], file=sys.stderr, flush=True)
    require(result.returncode == 0, f"Lean command failed; see {destination}")
    require(not re.search(r"(?im)^warning:|^error:", output), f"Lean diagnostics not clean; see {destination}")
    return output


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lake", default=os.environ.get("RIME_LAKE_EXE", "lake"))
    parser.add_argument("--receipt", type=Path, default=ROOT / "output/paper3-v3/lean-replay.run.json")
    parser.add_argument("--serial", action="store_true", help="build local modules in import order to limit memory use")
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
    print("Rebuilding Paper III and published dependencies with warnings as errors", flush=True)
    targets = ["RubikSpectralCert", "Paper2", "Paper3", "Paper3AxiomAudit"]
    build_log = destination.with_suffix(".build.log")
    build_log.unlink(missing_ok=True)
    order = module_order(record) if args.serial else []
    for module in order:
        print(f"Building {module}", flush=True)
        run([args.lake, "--no-cache", "--wfail", "build", "+" + module], build_log, append=True)
    run([args.lake, "--no-cache", "--wfail", "build", *targets], build_log, append=args.serial)
    output = run([args.lake, "env", "lean", "-j1", "-DwarningAsError=true", "Paper3AxiomAudit.lean"],
                 destination.with_suffix(".audit.log"))
    audited = audit_records(output, record["lean"]["audit_targets"])
    verify()
    require(inputs(record) == before and dependencies() == pinned, "proof inputs changed during replay")
    receipt = {
        "status": "PASS_STRICT_PAPER3_V3_LOCAL_REPLAY", "publication_identity": None,
        "lean_version": version, "inputs": before, "external_dependencies": pinned,
        "audit_count": len(audited), "audited_declarations": audited,
        "warnings_as_errors": True, "warning_count": 0, "build_targets": targets,
        "serial_local_module_order": order,
        "audit_elaboration_threads": 1,
        "build_log_sha256": sha(destination.with_suffix(".build.log").read_bytes()),
        "audit_log_sha256": sha(destination.with_suffix(".audit.log").read_bytes()),
        "local_build_cache_present_at_start": cached,
        "runtime_receipt_separate_from_retained_evidence": True,
        "network_cold_mathlib_build_claimed": False,
        "scope": "Paper III and published Paper I/II sources; 63-target kernel audit, not reader/release acceptance.",
    }
    destination.write_text(json.dumps(receipt, indent=2) + "\n", encoding="utf-8", newline="\n")
    print(f"PASS Paper III v3: strict local build and {len(audited)} axiom audits")


if __name__ == "__main__":
    try:
        main()
    except (OSError, ValueError, KeyError, subprocess.CalledProcessError) as error:
        print(f"FAIL Paper III v3 replay: {error}", file=sys.stderr)
        raise SystemExit(1)

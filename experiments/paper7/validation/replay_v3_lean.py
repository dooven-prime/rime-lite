"""Strictly rebuild the Paper VII source closure and audit 53 declarations."""

from __future__ import annotations

import argparse
import os
from pathlib import Path
import re
import subprocess
import sys

from release_v3 import (LEAN, MANIFEST, ROOT, TARGETS, audit_records, check_lean,
                        proof_inputs, read, require, runtime, sha, verify, write)


def dependencies(root=ROOT):
    locked = read(root, LEAN + "lake-manifest.json")["packages"]
    for item in locked:
        path = Path(root) / LEAN / ".lake/packages" / item["name"]
        require(path.is_dir(), f"missing pinned dependency: {item['name']}")
        actual = subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=path, text=True).strip()
        require(actual == item["rev"], f"dependency revision differs: {item['name']}")
        dirty = subprocess.check_output(["git", "status", "--porcelain"], cwd=path, text=True).strip()
        require(not dirty, f"dirty dependency source: {item['name']}")
    return locked


def module_order(candidate, root=ROOT):
    modules = {name.removeprefix(LEAN).removesuffix(".lean").replace("/", "."): Path(root) / name
               for name in candidate["files"] if name.startswith(LEAN) and name.endswith(".lean")}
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
    env = dict(os.environ, LEAN_NUM_THREADS="1")
    result = subprocess.run(command, cwd=ROOT / LEAN, env=env, capture_output=True,
                            text=True, encoding="utf-8", errors="replace")
    output = result.stdout + result.stderr
    with destination.open("a" if append else "w", encoding="utf-8", newline="\n") as stream:
        stream.write(output)
    if result.returncode != 0:
        print(output[-16000:], file=sys.stderr, flush=True)
    require(result.returncode == 0, f"Lean command failed; see {destination}")
    require(not re.search(r"(?im)^.*\b(?:warning|error):", output), f"Lean diagnostics; see {destination}")
    return output


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lake", default=os.environ.get("RIME_LAKE_EXE", "lake"))
    parser.add_argument("--receipt", type=Path, default=runtime() / "lean.run.json")
    parser.add_argument("--serial", action="store_true", help="build local modules in import order")
    args = parser.parse_args()
    destination = args.receipt.resolve()
    require(destination.is_relative_to(ROOT / "output"), "runtime receipts must remain under output/")
    destination.parent.mkdir(parents=True, exist_ok=True)
    destination.unlink(missing_ok=True)
    verify()
    candidate = read(ROOT, MANIFEST)
    before = proof_inputs(ROOT, candidate)
    pinned = dependencies()
    version = subprocess.check_output([args.lake, "env", "lean", "--version"], cwd=ROOT / LEAN,
                                      text=True, encoding="utf-8", errors="replace").strip()
    require("version 4.33.0," in version and
            "commit d8b18978322de05a8f3dba51ef03cf5461676c17," in version,
            f"unexpected compiler: {version}")
    cached = (ROOT / LEAN / ".lake/build").exists()
    build_log = destination.with_suffix(".build.log")
    build_log.unlink(missing_ok=True)
    order = module_order(candidate) if args.serial else []
    for module in order:
        print(f"Building {module}", flush=True)
        run([args.lake, "--no-cache", "--wfail", "build", "+" + module], build_log, append=True)
    run([args.lake, "--no-cache", "--wfail", "build", *TARGETS], build_log, append=args.serial)
    audit_log = destination.with_suffix(".audit.log")
    output = run([args.lake, "env", "lean", "-j1", "-DwarningAsError=true", "Paper7AxiomAudit.lean"], audit_log)
    audited = audit_records(output, candidate["audit_targets"])
    verify()
    require(proof_inputs(ROOT, candidate) == before and dependencies() == pinned,
            "proof inputs changed during replay")
    receipt = {
        "status": "PASS_STRICT_PAPER7_V3_REPLAY", "publication_identity": None,
        "lean_version": version, "inputs": before, "external_dependencies": pinned,
        "audit_count": len(audited), "audited_declarations": audited,
        "warnings_as_errors": True, "warning_count": 0, "build_targets": TARGETS,
        "serial_local_module_order": order, "audit_elaboration_threads": 1,
        "build_log_sha256": sha(build_log.read_bytes()), "audit_log_sha256": sha(audit_log.read_bytes()),
        "local_build_cache_present_at_start": cached,
        "runtime_receipt_separate_from_retained_evidence": True,
        "network_cold_mathlib_build_claimed": False,
    }
    check_lean(receipt, ROOT, candidate)
    write(destination, receipt)
    print(f"PASS Paper VII v3: strict five-library build and {len(audited)} audited declarations")


if __name__ == "__main__":
    try:
        main()
    except (OSError, ValueError, KeyError, TypeError, subprocess.CalledProcessError) as error:
        print(f"FAIL Paper VII v3 Lean replay: {error}", file=sys.stderr)
        raise SystemExit(1)

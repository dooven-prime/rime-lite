"""Verify or rebuild the extracted Paper VII v3.0 Lean-only companion."""

from __future__ import annotations

import argparse
import hashlib
import json
import os
from pathlib import Path, PurePosixPath
import re
import subprocess
import sys
import tomllib


ROOT = Path(__file__).resolve().parent
PROJECT = "experiments/paper7/lean/"
SOURCE_COMMIT = "be455ee1453593c63ce8b08cffeaacbb6edb3f1f"
MATHLIB = "db584cd6d46c92f209a44c0f1c829460d327499d"
TARGETS = ["RubikSpectralCert", "Paper2", "Paper3", "Paper7", "Paper7AxiomAudit"]
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}


def require(condition, message):
    if not condition:
        raise ValueError(message)


def sha(data):
    return hashlib.sha256(data).hexdigest()


def read(name):
    return json.loads((ROOT / name).read_bytes())


def safe_name(name):
    require(isinstance(name, str) and bool(name), "empty source path")
    path = PurePosixPath(name)
    require(not path.is_absolute() and ".." not in path.parts and "\\" not in name and
            ":" not in name and path.as_posix() == name, f"unsafe source path: {name}")


def inventory():
    found = set()
    for parent, dirs, names in os.walk(ROOT, followlinks=False):
        kept = []
        for name in dirs:
            path = Path(parent) / name
            relative = path.relative_to(ROOT).as_posix()
            if relative in {"output", PROJECT + ".lake"} or name in {"__pycache__", ".pytest_cache"}:
                continue
            require(not path.is_symlink() and not path.is_junction(), f"linked source directory: {path}")
            kept.append(name)
        dirs[:] = kept
        for name in names:
            path = Path(parent) / name
            require(not path.is_symlink(), f"linked source file: {path}")
            found.add(path.relative_to(ROOT).as_posix())
    return found


def verify():
    manifest = read("source-manifest.json")
    require(manifest["schema"] == "rime.paper7.lean-companion.v3" and
            manifest["version"] == "3.0" and manifest["source_commit"] == SOURCE_COMMIT and
            manifest["software_publication_identity"] is None, "wrong companion identity")
    require(manifest["paper"] == {"doi": "10.5281/zenodo.25708565", "included": False} and
            manifest["runtime_exceptions"] == ["output/", PROJECT + ".lake/", "__pycache__/", ".pytest_cache/"],
            "wrong archive scope")
    files = manifest["files"]
    require(inventory() == set(files) | {"source-manifest.json"}, "extracted file-set differs")
    for name, digest in files.items():
        safe_name(name)
        require(not name.startswith("papers/") and PurePosixPath(name).suffix.lower() not in
                {".pdf", ".olean", ".ilean", ".zip"}, f"paper or compiled artifact in source archive: {name}")
        require(sha((ROOT / name).read_bytes()) == digest, f"source digest drift: {name}")
    provenance = read("PROVENANCE.json")
    require(provenance["schema"] == "rime.paper7.lean-companion-provenance.v3" and
            provenance["source_commit"] == SOURCE_COMMIT and provenance["lean_module_count"] == 34 and
            provenance["vendored_module_count"] == 28 and provenance["paper_owned_module_count"] == 6,
            "wrong proof provenance")
    lean = {name: digest for name, digest in files.items() if name.startswith(PROJECT)}
    require(lean == provenance["lean_files"] and len(lean) == 37 and
            sum(name.endswith(".lean") for name in lean) == 34, "Lean source/configuration inventory differs")
    modules = {name.removeprefix(PROJECT).removesuffix(".lean").replace("/", ".")
               for name in lean if name.endswith(".lean")}
    for name in lean:
        if name.endswith(".lean"):
            text = (ROOT / name).read_text(encoding="utf-8-sig")
            for line in re.findall(r"^import\s+([^\n]+)", text, re.M):
                for imported in line.split("--", 1)[0].split():
                    require(imported in modules or imported.split(".")[0] in {"Mathlib", "Lean", "Std"},
                            f"unclosed Lean import: {name}: {imported}")
    expected = re.findall(r"^#print axioms\s+(\S+)\s*$",
                          (ROOT / PROJECT / "Paper7AxiomAudit.lean").read_text(encoding="utf-8"), re.M)
    require(expected == provenance["audit_targets"] and len(expected) == len(set(expected)) == 53,
            "audit target inventory differs")
    require(set(provenance["upstream"]) == {"RubikSpectralCert", "Paper2", "Paper3"}, "upstream owners differ")
    for owner in provenance["upstream"].values():
        for name, row in owner["files"].items():
            require(lean.get(name) == row["sha256"], f"upstream source binding differs: {name}")
    folder = ROOT / PROJECT
    config = tomllib.loads((folder / "lakefile.toml").read_text(encoding="utf-8"))
    require({item["name"] for item in config["lean_lib"]} == set(TARGETS) and
            config["defaultTargets"] == ["Paper7", "Paper7AxiomAudit"] and config["weakLeanArgs"] == ["-j1"],
            "library or elaboration contract differs")
    require(config["require"] == [{"name": "mathlib", "git": "https://github.com/leanprover-community/mathlib4.git",
                                   "rev": MATHLIB}], "Mathlib revision differs")
    require((folder / "lean-toolchain").read_text().strip() == "leanprover/lean4:v4.33.0", "Lean version differs")
    lock = read(PROJECT + "lake-manifest.json")["packages"]
    require(len(lock) == 9 and all(item["type"] == "git" and re.fullmatch(r"[0-9a-f]{40}", item["rev"])
                                  for item in lock), "external dependency lock is not fully pinned")
    require(next(item["rev"] for item in lock if item["name"] == "mathlib") == MATHLIB, "Mathlib lock differs")
    return manifest


def dependencies():
    locked = read(PROJECT + "lake-manifest.json")["packages"]
    for item in locked:
        path = ROOT / PROJECT / ".lake/packages" / item["name"]
        require(path.is_dir(), f"missing dependency {item['name']}; fetch its pinned cache first")
        actual = subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=path, text=True).strip()
        require(actual == item["rev"], f"dependency revision differs: {item['name']}")
        dirty = subprocess.check_output(["git", "status", "--porcelain"], cwd=path, text=True).strip()
        require(not dirty, f"dirty dependency sources: {item['name']}")
    return locked


def module_order(manifest):
    modules = {name.removeprefix(PROJECT).removesuffix(".lean").replace("/", "."): ROOT / name
               for name in manifest["files"] if name.startswith(PROJECT) and name.endswith(".lean")}
    ordered, active, done = [], set(), set()

    def visit(name):
        if name in done:
            return
        require(name not in active, f"cyclic local import: {name}")
        active.add(name)
        for line in re.findall(r"^import\s+([^\n]+)", modules[name].read_text(encoding="utf-8-sig"), re.M):
            for imported in line.split("--", 1)[0].split():
                if imported in modules:
                    visit(imported)
        active.remove(name)
        done.add(name)
        ordered.append(name)

    for name in sorted(modules):
        visit(name)
    return ordered


def audit_records(output, expected):
    rows = re.findall(r"'([^']+)' (?:depends on axioms:\s*\[([^]]*)\]|does not depend on any axioms)", output)
    require([name for name, _ in rows] == expected and len(set(expected)) == 53,
            "audit must cover exactly 53 targets in order")
    result = []
    for name, text in rows:
        axioms = sorted(item.strip() for item in text.split(",") if item.strip())
        require(set(axioms) <= ALLOWED, f"unexpected axiom in {name}: {axioms}")
        result.append({"declaration": name, "axioms": axioms})
    return result


def run(command, log, *, append=False):
    result = subprocess.run(command, cwd=ROOT / PROJECT, env=dict(os.environ, LEAN_NUM_THREADS="1"),
                            capture_output=True, text=True, encoding="utf-8", errors="replace")
    output = result.stdout + result.stderr
    with log.open("a" if append else "w", encoding="utf-8", newline="\n") as stream:
        stream.write(output)
    if result.returncode:
        print(output[-16000:], file=sys.stderr, flush=True)
    require(result.returncode == 0, f"Lean command failed; see {log}")
    require(not re.search(r"(?im)^.*\b(?:warning|error):", output), f"Lean diagnostics; see {log}")
    return output


def replay(lake):
    manifest = verify()
    manifest_sha = sha((ROOT / "source-manifest.json").read_bytes())
    output = (ROOT / "output/lean-replay.run.json").resolve()
    require(output.is_relative_to(ROOT / "output"), "runtime receipt escaped output/")
    output.parent.mkdir(parents=True, exist_ok=True)
    output.unlink(missing_ok=True)
    pinned = dependencies()
    version = subprocess.check_output([lake, "env", "lean", "--version"], cwd=ROOT / PROJECT,
                                      text=True, encoding="utf-8", errors="replace").strip()
    require("version 4.33.0," in version and
            "commit d8b18978322de05a8f3dba51ef03cf5461676c17," in version, f"unexpected compiler: {version}")
    cached = (ROOT / PROJECT / ".lake/build").exists()
    order = module_order(manifest)
    build_log = output.with_suffix(".build.log")
    build_log.unlink(missing_ok=True)
    for module in order:
        print(f"Building {module}", flush=True)
        run([lake, "--no-cache", "--wfail", "build", "+" + module], build_log, append=True)
    run([lake, "--no-cache", "--wfail", "build", *TARGETS], build_log, append=True)
    audit_log = output.with_suffix(".audit.log")
    text = run([lake, "env", "lean", "-j1", "-DwarningAsError=true", "Paper7AxiomAudit.lean"], audit_log)
    audited = audit_records(text, read("PROVENANCE.json")["audit_targets"])
    require(verify() == manifest and dependencies() == pinned and
            sha((ROOT / "source-manifest.json").read_bytes()) == manifest_sha, "inputs changed during replay")
    receipt = {
        "status": "PASS_STRICT_PAPER7_V3_EXTRACTED_COMPANION", "source_commit": SOURCE_COMMIT,
        "lean_version": version, "external_dependencies": pinned, "build_targets": TARGETS,
        "serial_module_order": order, "manifest_sha256": manifest_sha,
        "audit_count": len(audited), "audited_declarations": audited,
        "warning_count": 0, "warnings_as_errors": True, "audit_elaboration_threads": 1,
        "build_log_sha256": sha(build_log.read_bytes()), "audit_log_sha256": sha(audit_log.read_bytes()),
        "local_build_cache_present_at_start": cached, "network_cold_mathlib_build_claimed": False,
        "runtime_receipt_separate_from_source_archive": True,
    }
    output.write_text(json.dumps(receipt, indent=2) + "\n", encoding="utf-8", newline="\n")
    print("PASS extracted Paper VII companion: five strict libraries, 53 audited declarations", flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--verify-only", action="store_true")
    parser.add_argument("--lake", default=os.environ.get("RIME_LAKE_EXE", "lake"))
    args = parser.parse_args()
    if args.verify_only:
        manifest = verify()
        print(f"PASS extracted source inventory: {len(manifest['files'])} bound files")
    else:
        replay(args.lake)


if __name__ == "__main__":
    try:
        main()
    except (OSError, ValueError, KeyError, TypeError, subprocess.CalledProcessError) as error:
        print(f"FAIL Paper VII companion: {error}", file=sys.stderr)
        raise SystemExit(1)

"""Verify or rebuild the extracted Paper III v3 Lean companion."""

from __future__ import annotations

import argparse
import hashlib
import json
import os
from pathlib import Path, PurePosixPath
import re
import subprocess
import sys


ROOT = Path(__file__).resolve().parents[3]
PACKAGE = "experiments/paper3"
COMPANION = f"{PACKAGE}/companion-manifest.v3.json"
PROVENANCE = f"{PACKAGE}/companion-provenance.v3.json"
TAGGED_MANIFEST = f"{PACKAGE}/source-manifest.v3.json"
LEAN = ROOT / PACKAGE / "lean"
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
TARGETS = ["RubikSpectralCert", "Paper2", "Paper3", "Paper3AxiomAudit"]
COMMIT = "15529e0cd8e848d13dde339bd7bfd032eba37e4d"


def require(condition, message):
    if not condition:
        raise ValueError(message)


def sha(data):
    return hashlib.sha256(data).hexdigest()


def read(name):
    return json.loads((ROOT / name).read_bytes())


def safe_path(name):
    path = PurePosixPath(name)
    require(bool(path.parts) and not path.is_absolute() and ".." not in path.parts
            and "\\" not in name and ":" not in name, f"unsafe archive path: {name}")


def files_under(root):
    result = set()
    for parent, dirs, names in os.walk(root, followlinks=False):
        kept = []
        for name in dirs:
            path = Path(parent) / name
            relative = path.relative_to(root).as_posix()
            if relative in {"output", f"{PACKAGE}/lean/.lake"} or name in {"__pycache__", ".pytest_cache"}:
                continue
            require(not path.is_symlink() and not path.is_junction(), f"linked archive directory: {path}")
            kept.append(name)
        dirs[:] = kept
        for name in names:
            path = Path(parent) / name
            require(not path.is_symlink(), f"linked archive file: {path}")
            result.add(path.relative_to(root).as_posix())
    return result


def verify():
    manifest = read(COMPANION)
    require(manifest["schema"] == "rime.paper3.lean-companion.v3" and manifest["paper_version"] == "3.0"
            and manifest["status"] == "SOURCE_COMPANION_CANDIDATE"
            and manifest["publication_identity"] is None
            and manifest["source_tag"] == "paper3-v3.0"
            and manifest["source_commit"] == COMMIT
            and manifest["formalization_entrypoint"] == f"{PACKAGE}/FORMALIZATION_MAP.v3.md"
            and manifest["provenance_entrypoint"] == PROVENANCE,
            "wrong extracted source identity")
    require(manifest["runtime_exceptions"] == ["output/", f"{PACKAGE}/lean/.lake/",
            "__pycache__/", ".pytest_cache/"], "undeclared source runtime exception")
    actual = {name for name in files_under(ROOT) if not name.startswith("output/")}
    require(actual == set(manifest["files"]) | {COMPANION}, "extracted file-set differs")
    for name, expected in manifest["files"].items():
        safe_path(name)
        require(not name.startswith("papers/") and PurePosixPath(name).suffix.lower() not in
                {".pdf", ".olean", ".ilean"}, f"paper/cache file in Lean archive: {name}")
        data = (ROOT / name).read_bytes()
        require(sha(data) == expected, f"extracted digest drift: {name}")
        if not name.endswith(".py"):
            text = data.decode("utf-8")
            require("E:\\Downloads" not in text and "E:/Downloads" not in text
                    and "E:\\Documents" not in text and "E:/Documents" not in text
                    and "PycharmProjects" not in text,
                    f"local filesystem path in archive member: {name}")
    lean_files = [name for name in manifest["files"] if name.startswith(f"{PACKAGE}/lean/") and name.endswith(".lean")]
    require(len(lean_files) == 29, "Lean source inventory differs")
    require(TAGGED_MANIFEST not in manifest["files"] and PROVENANCE in manifest["files"],
            "companion provenance inventory differs")
    provenance = read(PROVENANCE)
    require(provenance["schema"] == "rime.paper3.lean-companion-provenance.v3"
            and provenance["paper_version"] == "3.0"
            and provenance["status"] == "SOURCE_COMPANION_CANDIDATE"
            and provenance["publication_identity"] is None
            and provenance["source_commit"] == COMMIT
            and provenance["tagged_git_manifest"]["included"] is False
            and "path" not in provenance["archive_origin"]
            and provenance["lean"]["local_module_count"] == 29
            and provenance["lean"]["vendor_module_count"] == 23
            and provenance["lean"]["paper_owned_module_count"] == 6
            and len(provenance["lean"]["audit_targets"]) == len(set(provenance["lean"]["audit_targets"])) == 63,
            "extracted companion provenance differs")
    expected_lean = {name: digest for name, digest in manifest["files"].items()
                     if name.startswith(f"{PACKAGE}/lean/")}
    require(len(expected_lean) == 32 and provenance["lean"]["files"] == expected_lean,
            "provenance must cover exactly the Lean sources and three configurations")
    for name, expected in expected_lean.items():
        require(sha((ROOT / name).read_bytes()) == expected, f"provenance Lean digest differs: {name}")
    for upstream in provenance["upstream"].values():
        for name, record in upstream["files"].items():
            require(expected_lean.get(name) == record["sha256"], f"upstream proof digest differs: {name}")
    return manifest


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


def module_order(provenance):
    modules = {name.removeprefix(f"{PACKAGE}/lean/").removesuffix(".lean").replace("/", "."):
               ROOT / name for name in provenance["lean"]["files"] if name.endswith(".lean")}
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


def replay(lake):
    verify()
    destination = (ROOT / "output/paper3-v3/lean-replay.run.json").resolve()
    require(destination.is_relative_to(ROOT / "output"), "runtime receipts must remain under root output/")
    destination.parent.mkdir(parents=True, exist_ok=True)
    destination.unlink(missing_ok=True)
    origin = read(PROVENANCE)
    pinned = dependencies()
    cached = (LEAN / ".lake/build").exists()
    version = subprocess.check_output([lake, "env", "lean", "--version"], cwd=LEAN,
                                      text=True, encoding="utf-8", errors="replace").strip()
    require("version 4.33.0," in version and
            "commit d8b18978322de05a8f3dba51ef03cf5461676c17," in version,
            f"unexpected compiler: {version}")
    print("Rebuilding Paper III companion sources with warnings as errors", flush=True)
    order = module_order(origin)
    build_log = destination.with_suffix(".build.log")
    build_log.unlink(missing_ok=True)
    for module in order:
        print(f"Building {module}", flush=True)
        run([lake, "--no-cache", "--wfail", "build", "+" + module], build_log, append=True)
    run([lake, "--no-cache", "--wfail", "build", *TARGETS], build_log, append=True)
    output = run([lake, "env", "lean", "-j1", "-DwarningAsError=true", "Paper3AxiomAudit.lean"],
                 destination.with_suffix(".audit.log"))
    audited = audit_records(output, origin["lean"]["audit_targets"])
    verify()
    require(dependencies() == pinned, "proof inputs changed during replay")
    receipt = {
        "status": "PASS_STRICT_PAPER3_V3_COMPANION_REPLAY", "publication_identity": None,
        "lean_version": version, "external_dependencies": pinned,
        "audit_count": len(audited), "audited_declarations": audited,
        "warnings_as_errors": True, "warning_count": 0, "build_targets": TARGETS,
        "serial_local_module_order": order, "audit_elaboration_threads": 1,
        "manifest_sha256": sha((ROOT / COMPANION).read_bytes()),
        "source_commit": COMMIT,
        "build_log_sha256": sha(destination.with_suffix(".build.log").read_bytes()),
        "audit_log_sha256": sha(destination.with_suffix(".audit.log").read_bytes()),
        "local_build_cache_present_at_start": cached,
        "runtime_receipt_separate_from_retained_evidence": True,
        "network_cold_mathlib_build_claimed": False,
        "scope": "Extracted Paper III Lean companion; 63-target kernel audit, not paper or DOI acceptance.",
    }
    destination.write_text(json.dumps(receipt, indent=2) + "\n", encoding="utf-8", newline="\n")
    print(f"PASS Paper III v3 companion: strict build and {len(audited)} axiom audits")
    return receipt


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--verify-only", action="store_true")
    parser.add_argument("--lake", default=os.environ.get("RIME_LAKE_EXE", "lake"))
    args = parser.parse_args()
    if args.verify_only:
        checked = verify()
        print(f"PASS separate Lean source: {len(checked['files'])} exact inputs")
    else:
        replay(args.lake)


if __name__ == "__main__":
    try:
        main()
    except (OSError, ValueError, KeyError, subprocess.CalledProcessError) as error:
        print(f"FAIL Paper III v3 companion: {error}", file=sys.stderr)
        raise SystemExit(1)

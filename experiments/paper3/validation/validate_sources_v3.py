"""Check the editable Paper III v3 intake and its published proof dependencies."""

from __future__ import annotations

import argparse
import hashlib
import json
import os
from pathlib import Path, PurePosixPath
import re
import subprocess
import sys
import tarfile
import tomllib


ROOT = Path(__file__).resolve().parents[3]
MANIFEST = "experiments/paper3/source-manifest.v3.json"
PREFIX = "experiments/paper3/lean/"
CONFIGS = {"lakefile.toml", "lake-manifest.json", "lean-toolchain"}
CONTROL = "experiments/paper3/validation/transport_regression_v3.py"
OWNERS = {
    "paper1_v3": ("paper1-v3.0", "e12eabe6f1bd44ce534cd6d93b5cf4ba156a5c13", 16),
    "paper2_v3": ("paper2-v3.0", "c09b83d97ac8f21b0ab7e681f99cad98e2fcfede", 7),
}
EDITABLE = {
    "papers/paper3/Paper III.md": "editable_manuscript",
    "papers/paper3/references-v3.bib": "editable_bibliography",
    "experiments/paper3/FORMALIZATION_MAP.v3.md": "editable_companion_document",
    "experiments/paper3/RELEASE_NOTES.v3.md": "editable_companion_document",
}


def require(condition, message):
    if not condition:
        raise ValueError(message)


def sha(data):
    return hashlib.sha256(data).hexdigest()


def safe_name(name):
    path = PurePosixPath(name)
    require(not path.is_absolute() and ".." not in path.parts and
            "\\" not in name and ":" not in name, f"unsafe source path: {name}")


def verify(root=ROOT, *, check_git=True, editorial_baseline=False,
           archive_path=None, research_root=None):
    root = Path(root).resolve()
    record = json.loads((root / MANIFEST).read_bytes())
    require(record["schema"] == "rime.paper3.source-extraction.v3" and
            record["status"] == "LOCAL_PREPARATION_NOT_RELEASE_CANDIDATE" and
            record["publication_identity"] is None, "unexpected intake identity")
    require(record["research_origin"]["source_git_commit"] is None,
            "uncommitted research must not acquire an invented Git identity")
    require("path" not in record["archive_origin"] and "path" not in record["research_origin"],
            "private input directories must not be publication dependencies")
    require(len(record["files"]) == 37 and set(EDITABLE) | {CONTROL} <= record["files"].keys(),
            "source intake inventory differs")
    for name, row in record["files"].items():
        safe_name(name)
        relative = name.removeprefix(PREFIX)
        role = EDITABLE.get(name)
        if name == CONTROL:
            role = "numerical_control"
        if name.startswith(PREFIX):
            role = "lean_source" if relative.endswith(".lean") else (
                "lean_configuration" if relative in CONFIGS else None)
        require(role is not None and row["role"] == role, f"source role differs: {name}")
        target = root / name
        require(target.is_file() and not target.is_symlink(), f"missing or linked source: {name}")
        require(row["source_sha256"] == row["sha256"] or bool(row.get("adaptation")),
                f"unrecorded source adaptation: {name}")
        if name not in EDITABLE or editorial_baseline:
            data = target.read_bytes()
            require(sha(data) == row["sha256"] and len(data) == row["bytes"], f"intake byte drift: {name}")
        member = row["archive_member"]
        require(member is None or record["archive_inventory"][member]["sha256"] == row["archive_sha256"],
                f"archive baseline differs: {name}")
        if row["source_kind"] == "UNCOMMITTED_RESEARCH_INPUT":
            require(row["source_git_commit"] is None and
                    record["research_inventory"][row["source_path"]]["sha256"] == row["source_sha256"],
                    f"latest research identity differs: {name}")
    lean = root / PREFIX
    expected = {name.removeprefix(PREFIX) for name in record["files"] if name.startswith(PREFIX)}
    found = set()
    for parent, dirs, names in os.walk(lean, followlinks=False):
        dirs[:] = [name for name in dirs if name not in {".lake", "__pycache__"}]
        for name in dirs:
            path = Path(parent) / name
            require(not path.is_symlink() and not path.is_junction(), f"linked source directory: {path}")
        for name in names:
            path = Path(parent) / name
            require(not path.is_symlink(), f"linked source: {path}")
            found.add(path.relative_to(lean).as_posix())
    require(found == expected, "Lean intake has missing or extra source/configuration files")
    modules = {name.removesuffix(".lean").replace("/", ".") for name in found if name.endswith(".lean")}
    require(len(modules) == record["lean"]["local_module_count"] == 29, "Lean module count differs")
    require(not any(name.startswith("Paper4") for name in modules), "Paper IV development dependency returned")
    for name in found:
        if not name.endswith(".lean"):
            continue
        source = (lean / name).read_text(encoding="utf-8-sig")
        for line in re.findall(r"^import\s+([^\n]+)", source, re.M):
            for imported in line.split("--", 1)[0].split():
                require(imported in modules or imported.split(".")[0] in {"Mathlib", "Lean", "Std"},
                        f"unclosed Lean import: {name}: {imported}")
    for name in ("RubikObstructions", "DisjointPairCensus"):
        source = (lean / f"Paper3/{name}.lean").read_text(encoding="utf-8")
        require("import Paper2.Interface\n" in source, "Paper III must consume the published Paper II interface")
    config = tomllib.loads((lean / "lakefile.toml").read_text(encoding="utf-8"))
    require(config["defaultTargets"] == record["lean"]["default_targets"] == ["Paper3", "Paper3AxiomAudit"]
            and {item["name"] for item in config["lean_lib"]} ==
            {"RubikSpectralCert", "Paper2", "Paper3", "Paper3AxiomAudit"}, "library targets differ")
    require(config.get("weakLeanArgs") == ["-j1"], "single-file elaboration thread bound differs")
    require(config["require"] == [{"name": "mathlib", "git": "https://github.com/leanprover-community/mathlib4.git",
                                   "rev": record["lean"]["mathlib_revision"]}], "dependency is not fixed Mathlib")
    require((lean / "lean-toolchain").read_text().strip() == record["lean"]["toolchain"] ==
            "leanprover/lean4:v4.33.0", "compiler identity differs")
    lock = json.loads((lean / "lake-manifest.json").read_bytes())["packages"]
    require(len(lock) == 9 and all(item["type"] == "git" and re.fullmatch(r"[0-9a-f]{40}", item["rev"])
                                 for item in lock), "dependency lock is not fully pinned")
    require(next(item["rev"] for item in lock if item["name"] == "mathlib") ==
            record["lean"]["mathlib_revision"] == "db584cd6d46c92f209a44c0f1c829460d327499d",
            "Mathlib source revision differs")
    targets = re.findall(r"^#print axioms (\S+)\s*$", (lean / "Paper3AxiomAudit.lean").read_text(encoding="utf-8"), re.M)
    require(targets == record["lean"]["audit_targets"] and len(targets) == len(set(targets)) == 63,
            "declared audit inventory differs")
    for key, (tag, commit, count) in OWNERS.items():
        owner = record["upstream"][key]
        require(owner["tag"] == tag and owner["commit"] == commit and len(owner["files"]) == count,
                f"proof owner differs: {key}")
        if check_git:
            actual = subprocess.check_output(["git", "rev-parse", f"refs/tags/{tag}^{{commit}}"], cwd=root, text=True).strip()
            require(actual == commit, f"upstream tag moved: {tag}")
        for name, row in owner["files"].items():
            require(name in record["files"] and sha((root / name).read_bytes()) == row["sha256"],
                    f"upstream source drift: {name}")
            if check_git:
                data = subprocess.check_output(["git", "show", f"{commit}:{row['path']}"], cwd=root)
                require(sha(data) == row["sha256"], f"upstream Git object differs: {name}")
    relocated = record.get("legacy_relocations", {})
    require(relocated == {"papers/paper3/paper3_arxiv.pdf": "papers/paper3/paper3_v2_arxiv.pdf"},
            "unexpected historical reader relocation")
    for name, digest in record["unchanged_legacy_inputs"].items():
        safe_name(name)
        require(sha((root / relocated.get(name, name)).read_bytes()) == digest, f"legacy input drift: {name}")
    historical = record["historical_legacy_inputs"]
    require(set(historical) == {"tests/test_transport.py"}, "historical shared test inventory differs")
    for name, row in historical.items():
        require(row["source_commit"] == record["base_commit"], "historical shared test owner differs")
        if check_git:
            data = subprocess.check_output(["git", "show", f"{row['source_commit']}:{name}"], cwd=root)
            require(sha(data) == row["sha256"], "historical shared test Git source differs")
    control = record["files"][CONTROL]
    require(control["source_git_commit"] == record["base_commit"] and
            control["source_path"] == "tests/test_transport.py" and
            control["source_sha256"] == historical["tests/test_transport.py"]["sha256"],
            "package regression source owner differs")
    retired = record["retired_legacy_inputs"]
    require(len(retired) == 15 and all(name.startswith("experiments/paper3/archive/") or
                                     name == "tests/archive/test_generator_families.py" for name in retired),
            "retired v1 inventory differs")
    for name, row in retired.items():
        safe_name(name)
        require(not (root / name).exists(), f"retired v1 source returned: {name}")
        require(row["source_commit"] == record["base_commit"], f"historical owner differs: {name}")
        if check_git:
            data = subprocess.check_output(["git", "show", f"{row['source_commit']}:{name}"], cwd=root)
            require(sha(data) == row["sha256"], f"retired Git source differs: {name}")
    require(record["lean"]["fresh_build"] == record["lean"]["fresh_axiom_audit"] ==
            record["reader"]["fresh_pdf_build"] == "NOT_RUN", "intake is not a fresh acceptance record")
    if archive_path is not None:
        path = Path(archive_path)
        require(sha(path.read_bytes()) == record["archive_origin"]["sha256"], "original archive drift")
        with tarfile.open(path, "r:gz") as archive:
            members = [member for member in archive.getmembers() if member.isfile()]
            require(len(members) == len(record["archive_inventory"]) == 39 and
                    {member.name for member in members} == set(record["archive_inventory"]), "archive inventory differs")
            for member in members:
                row = record["archive_inventory"][member.name]
                data = archive.extractfile(member).read()
                require(sha(data) == row["sha256"] and len(data) == row["bytes"],
                        f"original archive member drift: {member.name}")
    if research_root is not None:
        research = Path(research_root)
        for name, row in record["research_inventory"].items():
            safe_name(name)
            data = (research / name).read_bytes()
            require(sha(data) == row["sha256"] and len(data) == row["bytes"], f"research input drift: {name}")
    return {"files": len(record["files"]), "lean_modules": len(modules),
            "upstream_modules": 23, "audit_requests": len(targets)}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check-archive", type=Path, metavar="FILE")
    parser.add_argument("--check-research", type=Path, metavar="DIRECTORY")
    parser.add_argument("--check-editorial-baseline", action="store_true")
    parser.add_argument("--no-git", action="store_true")
    args = parser.parse_args()
    result = verify(check_git=not args.no_git, editorial_baseline=args.check_editorial_baseline,
                    archive_path=args.check_archive, research_root=args.check_research)
    print("PASS Paper III v3 static sources: " + json.dumps(result))
    print("Intake provenance only; fresh builds and reader acceptance have separate receipts.")


if __name__ == "__main__":
    try:
        main()
    except (OSError, ValueError, KeyError, subprocess.CalledProcessError) as error:
        print(f"FAIL Paper III v3 sources: {error}", file=sys.stderr)
        raise SystemExit(1)

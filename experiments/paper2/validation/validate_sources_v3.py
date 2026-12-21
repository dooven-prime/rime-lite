"""Check the Paper II v3 source intake, without claiming a build or freezing prose."""

from __future__ import annotations

import argparse
import hashlib
import json
import os
from pathlib import Path, PurePosixPath
import re
import subprocess
import tarfile
import tomllib


ROOT = Path(__file__).resolve().parents[3]
MANIFEST = "experiments/paper2/source-manifest.v3.json"
PREFIX = "experiments/paper2/lean/"
EDITABLE = {"editable_manuscript", "editable_bibliography", "editable_companion_document"}
CONFIGS = {"lakefile.toml", "lake-manifest.json", "lean-toolchain"}


def require(condition, message):
    if not condition:
        raise ValueError(message)


def sha(data):
    return hashlib.sha256(data).hexdigest()


def verify(root=ROOT, *, check_git=True, editorial_baseline=False, check_archive=False):
    root = Path(root).resolve()
    record = json.loads((root / MANIFEST).read_bytes())
    require(record["schema"] == "rime.paper2.source-extraction.v3" and
            record["status"] == "LOCAL_PREPARATION_NOT_RELEASE_CANDIDATE" and
            record["publication_identity"] is None, "unexpected intake identity")
    require(record["research_origin"]["source_git_commit"] is None,
            "uncommitted research inputs must not acquire an invented commit")
    for name, row in record["files"].items():
        path = PurePosixPath(name)
        require(not path.is_absolute() and ".." not in path.parts and "\\" not in name and ":" not in name,
                f"unsafe intake path: {name}")
        relative = name.removeprefix(PREFIX)
        role = None
        if name.startswith(PREFIX):
            if relative.endswith(".lean"):
                role = "lean_source"
            elif relative in CONFIGS:
                role = "lean_configuration"
        elif name == "papers/paper2/Paper II.md":
            role = "editable_manuscript"
        elif name == "papers/paper2/references-v3.bib":
            role = "editable_bibliography"
        elif name in {"experiments/paper2/FORMALIZATION_MAP.v3.md", "experiments/paper2/RELEASE_NOTES.v3.md"}:
            role = "editable_companion_document"
        require(role is not None and row["role"] == role, f"source role differs: {name}")
        target = root / name
        require(target.is_file() and not target.is_symlink(), f"missing or linked intake input: {name}")
        require(row["source_sha256"] == row["sha256"] and row["source_git_commit"] is None,
                f"unrecorded source adaptation: {name}")
        if editorial_baseline or row["role"] not in EDITABLE:
            data = target.read_bytes()
            require(sha(data) == row["sha256"] and len(data) == row["bytes"], f"intake byte drift: {name}")
    lean = root / PREFIX
    expected = {name.removeprefix(PREFIX) for name in record["files"] if name.startswith(PREFIX)}
    found = set()
    for parent, dirs, names in os.walk(lean, followlinks=False):
        kept = []
        for name in dirs:
            if name in {".lake", ".git", "__pycache__"}:
                continue
            folder = Path(parent) / name
            require(not folder.is_symlink() and not folder.is_junction(), f"linked source directory: {folder}")
            kept.append(name)
        dirs[:] = kept
        for name in names:
            path = Path(parent) / name
            require(not path.is_symlink(), f"linked source file: {path}")
            found.add(path.relative_to(lean).as_posix())
    require(found == expected, "Lean intake has missing or extra source/configuration files")
    modules = {name.removesuffix(".lean").replace("/", ".") for name in found if name.endswith(".lean")}
    require(len(modules) == record["lean"]["local_module_count"] == 24, "Lean module count differs")
    for name in found:
        if not name.endswith(".lean"):
            continue
        text = (lean / name).read_text(encoding="utf-8-sig")
        for line in re.findall(r"^import\s+([^\n]+)", text, re.M):
            for imported in line.split("--", 1)[0].split():
                require(imported in modules or imported.split(".")[0] in {"Mathlib", "Lean", "Std"},
                        f"unclosed Lean import: {name}: {imported}")
    config = tomllib.loads((lean / "lakefile.toml").read_text(encoding="utf-8"))
    require(config["defaultTargets"] == ["Paper2", "Paper2AxiomAudit"] and
            {row["name"] for row in config["lean_lib"]} == {"Paper2", "RubikSpectralCert", "Paper2AxiomAudit"},
            "declared library targets differ")
    require(config["require"] == [{"name": "mathlib", "git": "https://github.com/leanprover-community/mathlib4.git",
                                   "rev": record["lean"]["mathlib_revision"]}], "dependency is not the pinned standalone Mathlib")
    require((lean / "lean-toolchain").read_text().strip() == record["lean"]["toolchain"], "compiler identity differs")
    lock = json.loads((lean / "lake-manifest.json").read_bytes())
    require(len(lock["packages"]) == 9 and all(row["type"] == "git" and
            re.fullmatch(r"[0-9a-f]{40}", row["rev"]) for row in lock["packages"]), "dependency lock is not fully pinned")
    targets = re.findall(r"^#print axioms (\S+)\s*$", (lean / "Paper2AxiomAudit.lean").read_text(encoding="utf-8"), re.M)
    require(targets == record["lean"]["audit_targets"] and len(targets) == len(set(targets)) == 81,
            "declared audit inventory differs")
    owner = record["upstream"]["paper1_v3"]
    require(owner["tag"] == "paper1-v3.0" and owner["commit"] == "e12eabe6f1bd44ce534cd6d93b5cf4ba156a5c13"
            and len(owner["files"]) == 16, "Paper I proof ownership differs")
    if check_git:
        commit = subprocess.check_output(["git", "rev-parse", f"refs/tags/{owner['tag']}^{{commit}}"], cwd=root, text=True).strip()
        require(commit == owner["commit"], "Paper I source tag moved")
    for name, row in owner["files"].items():
        require(sha((root / name).read_bytes()) == row["sha256"], f"vendored source drift: {name}")
        if check_git:
            original = subprocess.check_output(["git", "show", f"{owner['commit']}:{row['path']}"], cwd=root)
            require(sha(original) == row["sha256"], f"Paper I Git source differs: {name}")
    relocated = record["legacy_relocations"]
    require(relocated == {"papers/paper2/paper2_arxiv.pdf": "papers/paper2/paper2_v2_arxiv.pdf"},
            "unexpected historical reader relocation")
    for name, digest in record["unchanged_legacy_inputs"].items():
        require(sha((root / relocated.get(name, name)).read_bytes()) == digest,
                f"legacy numerical/input drift: {name}")
    for name, row in record["historical_reader_additions"].items():
        require(name == "papers/paper2/paper2_v1_arxiv.pdf" and
                row["source"] == "USER_SUPPLIED_HISTORICAL_READER" and row["source_git_commit"] is None,
                "unexpected historical reader addition")
        require(sha((root / name).read_bytes()) == row["sha256"], f"historical reader drift: {name}")
    require(record["lean"]["fresh_build"] == record["lean"]["fresh_axiom_audit"] == "NOT_RUN"
            and record["reader"]["fresh_pdf_build"] == "NOT_RUN", "source intake is not a fresh acceptance record")
    if check_archive:
        archive_path = Path(record["archive_origin"]["path"])
        require(sha(archive_path.read_bytes()) == record["archive_origin"]["sha256"], "original archive drift")
        with tarfile.open(archive_path, "r:gz") as archive:
            for name, row in record["files"].items():
                payload = archive.extractfile(row["archive_member"]).read()
                require(sha(payload) == row["source_sha256"], f"original archive member drift: {name}")
    return {"imported_files": len(record["files"]), "lean_modules": len(modules),
            "vendor_modules": len(owner["files"]), "declared_audit_requests": len(targets)}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check-archive", action="store_true")
    parser.add_argument("--check-editorial-baseline", action="store_true")
    parser.add_argument("--no-git", action="store_true")
    args = parser.parse_args()
    summary = verify(check_git=not args.no_git, editorial_baseline=args.check_editorial_baseline,
                     check_archive=args.check_archive)
    print("PASS Paper II v3 static source intake: " + json.dumps(summary))
    print("Source intake only: fresh Lean acceptance and reader builds require separate evidence.")


if __name__ == "__main__":
    main()

"""Explicitly separate the unpublished Paper L sources and tagged dependencies."""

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
PACKAGE = "experiments/paper50"
ORIGIN = "experiments/exploratory/composable_witness_geometry"
DRAFT = "papers/unnumbered/composable_witness_geometry"
MANIFEST = f"{PACKAGE}/source-manifest.v1.json"
CONFIGS = {"lakefile.toml", "lake-manifest.json", "lean-toolchain"}
UPSTREAM = {
    "paper48": ("paper48-v1.0", "47894d37dd082e809287d72300c4bf79c53a456f"),
    "paper49": ("paper49-v1.0", "d95f414e2a8b2996481e3a1c1ed1f17b324ad938"),
}


def require(condition, message):
    if not condition:
        raise ValueError(message)


def sha(data):
    return hashlib.sha256(data).hexdigest()


def git(*args, root=ROOT):
    return subprocess.check_output(["git", *args], cwd=root)


def lean_paths(root):
    paths = []
    for parent, dirs, names in os.walk(root, followlinks=False):
        dirs[:] = [name for name in dirs if name not in {".lake", "__pycache__", ".pytest_cache"}]
        for name in names:
            path = Path(parent) / name
            if path.suffix == ".lean" or name in CONFIGS:
                require(not path.is_symlink(), f"linked source: {path}")
                paths.append(path.relative_to(root).as_posix())
    return sorted(paths)


def upstream_paths(name, commit):
    prefix = f"experiments/{name}/lean/"
    names = git("ls-tree", "-r", "--name-only", commit, prefix).decode().splitlines()
    result = []
    for path in names:
        relative = path.removeprefix(prefix)
        if name == "paper49" and relative.startswith("upstream/"):
            continue
        if relative.endswith(".lean") or Path(relative).name in CONFIGS:
            result.append((f"{PACKAGE}/lean/upstream/{name}/{relative}", path))
    return result


def substitute(data, old, new, count):
    require(data.count(old.encode()) == count, f"unexpected relocation count: {old}")
    return data.replace(old.encode(), new.encode()), {"old": old, "new": new, "count": count}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--research-root", type=Path, required=True)
    args = parser.parse_args()
    research = args.research_root.resolve(strict=True)
    require(not (ROOT / MANIFEST).exists(), "source extraction already exists; do not overwrite it")
    source_map = {
        "papers/paper50/Paper L.md": f"{DRAFT}/MANUSCRIPT.md",
        f"{PACKAGE}/FORMALIZATION_MAP.md": f"{DRAFT}/FORMALIZATION_MAP.md",
        f"{PACKAGE}/controls/check_factorial_contexts.py": f"{ORIGIN}/controls/check_factorial_contexts.py",
    }
    source_map.update({f"{PACKAGE}/lean/{name}": f"{ORIGIN}/lean/{name}"
                       for name in lean_paths(research / ORIGIN / "lean")})
    before = {name: (research / name).read_bytes() for name in source_map.values()}
    rows = {}

    def retain(target, original, data, *, commit=None, tag=None, changes=()):
        path = ROOT / target
        require(not path.exists(), f"refusing to replace existing input: {target}")
        original_data = data
        applied = []
        for old, new, count in changes:
            data, change = substitute(data, old, new, count)
            applied.append(change)
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_bytes(data)
        rows[target] = {"source_path": original, "source_git_commit": commit, "source_tag": tag,
                        "source_sha256": sha(original_data), "sha256": sha(data), "bytes": len(data),
                        "substitutions": applied}

    for target, original in source_map.items():
        changes = []
        if target == "papers/paper50/Paper L.md":
            changes = [
                ("*RIME manuscript draft v0.2. Working designation: Paper L.*",
                 "*RIME Paper L. Unpublished working draft (from draft v0.2).*", 1),
                ("[formalization map](FORMALIZATION_MAP.md)",
                 "[formalization map](../../experiments/paper50/FORMALIZATION_MAP.md)", 1),
            ]
        elif target.endswith("/FORMALIZATION_MAP.md"):
            prefix = "]: ../../../experiments/exploratory/composable_witness_geometry/lean/"
            changes = [
                ("[v0.2 manuscript](MANUSCRIPT.md)", "[working manuscript](../../papers/paper50/Paper%20L.md)", 1),
                (prefix, "]: lean/", before[original].count(prefix.encode())),
                ("[lean]: lean/README.md", "[lean]: README.md#lean", 1),
            ]
        elif target == f"{PACKAGE}/lean/lakefile.toml":
            changes = [
                ("../../../paper48/lean", "upstream/paper48", 1),
                ("../../../paper49/lean", "upstream/paper49", 2),
                ('name = "witness_geometry"', 'name = "witnessGeometry"', 1),
                ("to this exploratory package", "to this package", 1),
            ]
        elif target == f"{PACKAGE}/lean/lake-manifest.json":
            changes = [
                ("../../../paper48/lean", "upstream/paper48", 1),
                ("../../../paper49/lean", "upstream/paper49", 1),
                ('"name": "witness_geometry"', '"name": "witnessGeometry"', 1),
            ]
        retain(target, original, before[original], changes=changes)

    upstream = {}
    for name, (tag, commit) in UPSTREAM.items():
        require(git("rev-parse", f"refs/tags/{tag}^{{commit}}").decode().strip() == commit,
                f"upstream tag moved: {tag}")
        paths = upstream_paths(name, commit)
        upstream[name] = {"tag": tag, "commit": commit, "files": len(paths),
                          "selection": "Lean sources and compiler/build locks; Paper49's duplicate upstream tree is omitted."}
        for target, original in paths:
            retain(target, original, git("show", f"{commit}:{original}"), commit=commit, tag=tag)

    audits = []
    for name in sorted(rows):
        if name.startswith(f"{PACKAGE}/lean/") and "/upstream/" not in name and name.endswith(".lean"):
            audits.extend(re.findall(r"#print\s+axioms\s+([^\s/]+)", (ROOT / name).read_text(encoding="utf-8-sig")))
    require(len(audits) == len(set(audits)), "source audit target names are not unique")
    control = subprocess.run([sys.executable, "-O", "-B", f"{PACKAGE}/controls/check_factorial_contexts.py"],
                             cwd=ROOT, capture_output=True, text=True, encoding="utf-8", check=True)
    cases = json.loads(control.stdout)
    result_path = f"{PACKAGE}/results/factorial-contexts.v1.json"
    result = (json.dumps(cases, indent=2) + "\n").encode()
    (ROOT / result_path).parent.mkdir(parents=True, exist_ok=True)
    (ROOT / result_path).write_bytes(result)
    omitted = []
    for owner in (DRAFT, ORIGIN):
        for path in sorted((research / owner).glob("*.md")):
            relative = path.relative_to(research).as_posix()
            if relative not in before:
                omitted.append({"path": relative, "sha256": sha(path.read_bytes()),
                                "disposition": "Retained only in the original research directory."})
    for name, data in before.items():
        require((research / name).read_bytes() == data, f"research input changed during extraction: {name}")
    manuscript_path = "papers/paper50/Paper L.md"
    manuscript_row = rows.pop(manuscript_path)
    manuscript_origin = {
        "path": manuscript_path, "source_path": manuscript_row["source_path"],
        "source_git_commit": None, "source_sha256": manuscript_row["source_sha256"],
        "initial_extraction_sha256": manuscript_row["sha256"],
        "initial_extraction_bytes": manuscript_row["bytes"],
        "initial_substitutions": manuscript_row["substitutions"],
        "binding": "Extraction provenance only; current manuscript and bibliography bytes are recorded by the reader build, not the proof-source manifest.",
    }
    record = {
        "schema": "rime.paper50.source-extraction.v1", "paper_id": "PAPER50",
        "status": "LOCAL_PREPARATION_NOT_RELEASE_CANDIDATE", "publication_identity": None,
        "extracted_on": "2026-12-20", "base_commit": git("rev-parse", "HEAD").decode().strip(),
        "research_origin": {"source_git_commit": None, "kind": "UNCOMMITTED_RESEARCH_INPUTS",
                            "observed_checkout_head": git("rev-parse", "HEAD", root=research).decode().strip()},
        "manuscript_origin": manuscript_origin,
        "files": dict(sorted(rows.items())), "upstream": upstream, "omitted_notes": omitted,
        "control": {"path": result_path, "sha256": sha(result), "sizes": [4, 5, 6],
                    "scope": "Bounded raw-letter consistency check, not an all-size proof."},
        "lean": {"toolchain": "leanprover/lean4:v4.33.0",
                 "mathlib_revision": "db584cd6d46c92f209a44c0f1c829460d327499d",
                 "own_source_files": sum(name.endswith(".lean") and "/upstream/" not in name for name in rows),
                 "audit_targets": audits, "extraction_build": "NOT_RUN", "extraction_axiom_audit": "NOT_RUN"},
        "scope": "Source extraction and finite-control replay only; not a publication manifest or Lean acceptance receipt.",
    }
    (ROOT / MANIFEST).write_text(json.dumps(record, indent=2) + "\n", encoding="utf-8", newline="\n")
    print(f"Separated {len(rows)} inputs; {record['lean']['own_source_files']} unchanged local Lean files; "
          f"{len(audits)} source-declared audit targets, not replayed")


if __name__ == "__main__":
    main()

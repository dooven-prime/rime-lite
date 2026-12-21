"""Verify Paper L extraction, local import closure and bounded control results."""

from __future__ import annotations

import argparse
import json
import math
import os
from pathlib import Path, PurePosixPath
import re
import subprocess
import sys
import tomllib
from urllib.parse import unquote

from prepare_sources import CONFIGS, MANIFEST, PACKAGE, ROOT, UPSTREAM, git, require, sha, upstream_paths


MATHLIB = "db584cd6d46c92f209a44c0f1c829460d327499d"
EXTERNAL = {"Mathlib", "Lean", "Std", "Batteries", "Aesop", "Qq", "Plausible", "Cli",
            "ProofWidgets", "ImportGraph", "LeanSearchClient"}


def lean_inventory(root):
    paths = set()
    for parent, dirs, names in os.walk(root, followlinks=False):
        kept = []
        for name in dirs:
            if name in {".lake", "__pycache__", ".pytest_cache"}:
                continue
            path = Path(parent) / name
            require(not path.is_symlink() and not path.is_junction(), f"linked source directory: {path}")
            kept.append(name)
        dirs[:] = kept
        for name in names:
            path = Path(parent) / name
            require(not path.is_symlink(), f"linked source file: {path}")
            if path.suffix == ".lean" or name in CONFIGS:
                paths.add(path.relative_to(root).as_posix())
    return paths


def check_imports(root, paths):
    modules = {}
    for relative in sorted(name for name in paths if name.endswith(".lean")):
        name = relative
        if name.startswith("upstream/paper48/"):
            name = name.removeprefix("upstream/paper48/")
        elif name.startswith("upstream/paper49/"):
            name = name.removeprefix("upstream/paper49/").removeprefix("actual_grid/")
        module = name.removesuffix(".lean").replace("/", ".")
        require(module not in modules, f"ambiguous local Lean module: {module}")
        modules[module] = relative
    for relative in modules.values():
        text = (root / relative).read_text(encoding="utf-8-sig")
        for line in re.findall(r"^import ([^\n]+)", text, re.M):
            for module in line.split("--", 1)[0].split():
                require(module.split(".")[0] in EXTERNAL or module in modules,
                        f"unclosed local Lean import: {relative}: {module}")
    return len(modules)


def check_links(root, *, reader_required=True):
    for name in ("papers/paper50/Paper L.md", f"{PACKAGE}/FORMALIZATION_MAP.md",
                 "papers/paper50/README.md", f"{PACKAGE}/README.md"):
        if not reader_required and name.startswith("papers/paper50/"):
            continue
        path = root / name
        text = path.read_text(encoding="utf-8-sig")
        links = re.findall(r"\]\(([^)]+)\)", text)
        links += re.findall(r"(?m)^\[[^]]+\]:\s+(\S+)", text)
        for link in links:
            if link.startswith(("http:", "https:", "mailto:", "#")):
                continue
            target = (path.parent / unquote(link.split("#", 1)[0])).resolve()
            if not reader_required and target.is_relative_to(root / "papers/paper50"):
                continue
            require(target.is_relative_to(root) and target.is_file(), f"missing local document link: {name}: {link}")


def verify(root=ROOT, *, check_git=True, reader_required=True):
    root = Path(root).resolve()
    record = json.loads((root / MANIFEST).read_bytes())
    require(record["schema"] == "rime.paper50.source-extraction.v1" and record["paper_id"] == "PAPER50"
            and record["status"] == "LOCAL_PREPARATION_NOT_RELEASE_CANDIDATE"
            and record["publication_identity"] is None, "unexpected extraction identity")
    require(record["research_origin"]["source_git_commit"] is None, "research provenance has an invented commit")
    origin = record["manuscript_origin"]
    require(origin["path"] == "papers/paper50/Paper L.md" and
            origin["path"] not in record["files"] and origin["source_git_commit"] is None and
            all(re.fullmatch(r"[0-9a-f]{64}", origin[key]) for key in
                ("source_sha256", "initial_extraction_sha256")),
            "reader provenance must remain separate from proof-source binding")
    extensions = set(record["lean"].get("extensions", []))
    require(all(name.startswith(f"{PACKAGE}/lean/") and "/upstream/" not in name
                and name.endswith(".lean") for name in extensions), "invalid paper-local extension path")
    for name, row in record["files"].items():
        path = PurePosixPath(name)
        require(not path.is_absolute() and ".." not in path.parts and "\\" not in name and ":" not in name,
                f"unsafe extraction path: {name}")
        require((root / name).is_file(), f"missing extracted input: {name}")
        data = (root / name).read_bytes()
        require(sha(data) == row["sha256"] and len(data) == row["bytes"], f"source digest drift: {name}")
        if row.get("change_kind") == "PAPER50_EDITED_DOCUMENT":
            require(name == f"{PACKAGE}/FORMALIZATION_MAP.md" and
                    row["source_path"] == "papers/unnumbered/composable_witness_geometry/FORMALIZATION_MAP.md"
                    and row["source_git_commit"] is None and
                    re.fullmatch(r"[0-9a-f]{64}", row["source_sha256"]),
                    "invalid editorial correspondence-map derivation")
            continue
        if name in extensions:
            require(row["change_kind"] == "PAPER50_EXTENSION" and row["source_path"] is None and
                    row["source_git_commit"] is None and row["source_sha256"] is None and
                    not row["substitutions"], "new proof source must not invent a historical owner")
            continue
        if row.get("change_kind") == "LINT_ONLY_BACKPORT":
            require(name.startswith(f"{PACKAGE}/lean/upstream/paper48/") and name.endswith(".lean")
                    and not row["substitutions"] and "lint_backport" in row,
                    "invalid upstream lint adaptation")
            require(not re.search(r"set_option\s+(?:linter\.\S+|warningAsError)\s+false",
                                  data.decode("utf-8-sig")), "upstream lint suppression is forbidden")
            continue
        restored = data
        for change in reversed(row["substitutions"]):
            old, new = change["old"].encode(), change["new"].encode()
            require(restored.count(new) == change["count"], f"relocation count drift: {name}")
            restored = restored.replace(new, old)
        require(sha(restored) == row["source_sha256"], f"original source cannot be recovered: {name}")
        if name.endswith(".lean"):
            if row.get("change_kind") == "IMPORT_ONLY_EXTENSION":
                require(name in {f"{PACKAGE}/lean/ActualGrid.lean",
                                 f"{PACKAGE}/lean/ComposableWitnessGeometry.lean"} and
                        all(change["new"].startswith(change["old"]) and
                            all(line.startswith("import ") for line in
                                change["new"].removeprefix(change["old"]).strip().splitlines())
                            for change in row["substitutions"]), "invalid aggregator-only change")
            else:
                require(not row["substitutions"] and row["sha256"] == row["source_sha256"],
                        f"proof source was modified: {name}")
    lean = root / PACKAGE / "lean"
    prefix = f"{PACKAGE}/lean/"
    expected = {name.removeprefix(prefix) for name in record["files"] if name.startswith(prefix)}
    require(lean_inventory(lean) == expected, "Lean workspace has missing or extra sources/configuration")
    count = check_imports(lean, expected)
    config = tomllib.loads((lean / "lakefile.toml").read_text(encoding="utf-8"))
    require(config["defaultTargets"] == ["ComposableWitnessGeometry", "ActualGrid"], "default targets differ")
    require(config["require"] == [
        {"name": "mathlib", "git": "https://github.com/leanprover-community/mathlib4.git", "rev": MATHLIB},
        {"name": "paper48_companion", "path": "upstream/paper48"},
        {"name": "witnessGeometry", "path": "upstream/paper49"},
    ], "dependency paths or identities differ")
    for name in ("ComposableWitnessGeometry", "ActualGrid"):
        library = next(item for item in config["lean_lib"] if item["name"] == name)
        require(library["moreLeanArgs"] == ["-DwarningAsError=true"], "local warning gate differs")
    bridge = next(item for item in config["lean_lib"] if item["name"] == "ActualComparisonGrid")
    require(bridge["srcDir"] == "upstream/paper49/actual_grid", "actual-grid source root is external")
    require(bridge["roots"] == ["ActualComparisonGrid", "DynamicalLowerBound", "ActualRankBudget",
                                "DynamicalDimensionScale", "ActualBranchingVariance"],
            "retained XLIX adapter inventory differs")
    lock = json.loads((lean / "lake-manifest.json").read_bytes())
    paths = {row["name"]: row["dir"] for row in lock["packages"] if row["type"] == "path"}
    require(paths == {"paper48_companion": "upstream/paper48", "witnessGeometry": "upstream/paper49"},
            "locked local dependency differs")
    locked_git = [row for row in lock["packages"] if row["type"] == "git"]
    require(len(locked_git) == 9 and all(re.fullmatch(r"[0-9a-f]{40}", row["rev"]) for row in locked_git),
            "external dependency revision is not pinned")
    git_identity = {row["name"]: (row["url"], row["rev"]) for row in locked_git}
    require(git_identity.get("mathlib") == ("https://github.com/leanprover-community/mathlib4.git", MATHLIB),
            "locked Mathlib revision differs")
    require((lean / "lean-toolchain").read_text().strip() == "leanprover/lean4:v4.33.0", "wrong Lean toolchain")
    for name, (tag, commit) in UPSTREAM.items():
        require(record["upstream"][name]["tag"] == tag and record["upstream"][name]["commit"] == commit,
                "upstream owner identity differs")
        upstream = lean / "upstream" / name
        inherited_config = tomllib.loads((upstream / "lakefile.toml").read_text(encoding="utf-8"))
        require(inherited_config["require"] == [config["require"][0]], "upstream has an external path dependency")
        inherited_lock = json.loads((upstream / "lake-manifest.json").read_bytes())
        require(all(row["type"] == "git" for row in inherited_lock["packages"]) and
                {row["name"]: (row["url"], row["rev"]) for row in inherited_lock["packages"]} == git_identity,
                "upstream external dependency lock differs")
        require((upstream / "lean-toolchain").read_text().strip() == record["lean"]["toolchain"],
                "upstream compiler differs")
        if check_git:
            require(git("rev-parse", f"refs/tags/{tag}^{{commit}}").decode().strip() == commit, "upstream tag moved")
            paths = upstream_paths(name, commit)
            actual = {path for path in record["files"] if path.startswith(f"{PACKAGE}/lean/upstream/{name}/")}
            require(actual == {path for path, _ in paths}, "inherited source inventory differs")
            for path, original in paths:
                row = record["files"][path]
                require(row["source_git_commit"] == commit and row["source_tag"] == tag and
                        row["source_path"] == original and sha(git("show", f"{commit}:{original}")) == row["source_sha256"],
                        f"inherited Git source differs: {path}")
                if row.get("change_kind") == "LINT_ONLY_BACKPORT":
                    backport = row["lint_backport"]
                    require(backport["commit"] == "87861777a9fab135b2b9a8a8e2f5cceed2aa899d" and
                            backport["path"] == original.replace("experiments/paper48/lean/",
                                                                 "experiments/paper45/lean/", 1) and
                            sha(git("show", f"{backport['commit']}:{backport['path']}")) == row["sha256"],
                            f"lint backport Git source differs: {path}")
    audits = []
    local = sorted(name for name in expected if name.endswith(".lean") and not name.startswith("upstream/"))
    for name in local:
        audits.extend(re.findall(r"#print\s+axioms\s+([^\s/]+)", (lean / name).read_text(encoding="utf-8-sig")))
    extension_audits = sum(len(re.findall(r"#print\s+axioms\s+([^\s/]+)",
                                        (root / name).read_text(encoding="utf-8-sig"))) for name in extensions)
    require(len(local) == record["lean"]["own_source_files"] == 47 + len(extensions) and
            audits == record["lean"]["audit_targets"] and len(audits) == len(set(audits)) == 110 + extension_audits,
            "local source or declared-audit inventory differs")
    require(record["lean"]["extraction_build"] == record["lean"]["extraction_axiom_audit"] == "NOT_RUN",
            "source extraction must not be promoted to kernel acceptance")
    control = record["control"]
    data = (root / control["path"]).read_bytes()
    require(sha(data) == control["sha256"] and control["sizes"] == [4, 5, 6], "bounded result identity differs")
    cases = json.loads(data)
    require([row["n"] for row in cases] == [4, 5, 6] and
            all(row["terminal_logs"] == math.factorial(row["n"]) and
                row["witness_histories"] == math.factorial(row["n"] // 2) and
                row["all_witness_histories_pairwise_separated"] is True for row in cases),
            "bounded control scope differs")
    check_links(root, reader_required=reader_required)
    return record, count


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--replay-controls", action="store_true")
    parser.add_argument("--source-archive", action="store_true",
                        help="verify an extracted proof companion without Git history or paper materials")
    args = parser.parse_args()
    record, count = verify(check_git=not args.source_archive, reader_required=not args.source_archive)
    if args.replay_controls:
        expected = json.loads((ROOT / record["control"]["path"]).read_bytes())
        result = subprocess.run([sys.executable, "-O", "-B", f"{PACKAGE}/controls/check_factorial_contexts.py"],
                                cwd=ROOT, capture_output=True, text=True, encoding="utf-8", check=True)
        require(json.loads(result.stdout) == expected, "fresh bounded controls differ")
        for name, row in record["files"].items():
            require(sha((ROOT / name).read_bytes()) == row["sha256"], f"input changed during finite replay: {name}")
    print(f"PASS Paper L extraction: {len(record['files'])} inputs, {count} local/vendored Lean modules, "
          f"{record['lean']['own_source_files']} own Lean files; bounded replay={args.replay_controls}")
    print("Kernel acceptance is recorded separately from extraction provenance.")


if __name__ == "__main__":
    try:
        main()
    except (OSError, ValueError, KeyError, subprocess.CalledProcessError) as error:
        raise SystemExit(f"FAIL Paper L extraction: {error}")

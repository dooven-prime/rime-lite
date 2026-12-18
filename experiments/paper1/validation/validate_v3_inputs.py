"""Check the local v3 extraction without refreshing inputs or claiming publication."""

from __future__ import annotations

import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tomllib

from import_v3_sources import MANIFEST, PACKAGE, ROOT, source_mapping


ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
TOOLCHAIN = "leanprover/lean4:v4.33.0"
MATHLIB = "db584cd6d46c92f209a44c0f1c829460d327499d"


def require(condition, message):
    if not condition:
        raise ValueError(message)


def digest(data):
    return hashlib.sha256(data).hexdigest()


def lean_inventory(directory):
    paths = set()
    for parent, dirs, files in os.walk(directory, followlinks=False):
        dirs[:] = [name for name in dirs if name != ".lake"]
        for name in dirs:
            path = Path(parent) / name
            require(not path.is_symlink() and not path.is_junction(), "linked project source directory")
        for name in files:
            path = Path(parent) / name
            require(not path.is_symlink(), "linked project source file")
            paths.add(path.relative_to(directory).as_posix())
    return paths


def verify(root=ROOT, *, proofs_only=False):
    root = Path(root).resolve()
    manifest = json.loads((root / MANIFEST).read_bytes())
    require(manifest["schema"] == "rime.paper1.source-extraction.v3" and
            manifest["version"] == "3.0", "unexpected extraction identity")
    require(manifest["status"] == "LOCAL_PREPARATION_NOT_RELEASE_CANDIDATE" and
            manifest["publication_identity"] is None, "extraction is not a publication receipt")
    require(manifest["research_origin"]["source_git_commit"] is None,
            "uncommitted research inputs must not be assigned a source commit")
    expected = source_mapping()
    require(set(manifest["files"]) == set(expected), "selected source inventory differs")
    for relative, original in expected.items():
        if proofs_only and not relative.startswith(f"{PACKAGE}/lean/"):
            continue
        row = manifest["files"][relative]
        require(row["source_path"] == original and row["source_git_commit"] is None,
                f"source identity differs: {relative}")
        data = (root / relative).read_bytes()
        require(digest(data) == row["sha256"] and len(data) == row["bytes"],
                f"input digest drift: {relative}")
        restored = data
        for change in reversed(row["path_substitutions"]):
            old, new = change["old"].encode(), change["new"].encode()
            require(restored.count(new) == change["count"], "path-only substitution count differs")
            restored = restored.replace(new, old)
        require(digest(restored) == row["source_sha256"], f"source bytes cannot be recovered: {relative}")
        require(not row["path_substitutions"] and row["sha256"] == row["source_sha256"],
                f"research proof/provenance source was modified: {relative}")
    reader_paths = {
        "papers/paper1/Paper I.md", "papers/paper1/references-v3.bib",
        f"{PACKAGE}/reader-profile.v3.json", f"{PACKAGE}/validation/build_v3_reader.py",
        "figures/paper1/render.py", "figures/style.py", f"{PACKAGE}/results/figure_data.json",
        "figures/paper1/fig1_spectral_collapse_v3.pdf",
        "figures/paper1/fig1_spectral_collapse_v3.png",
    }
    require(set(manifest["reader_inputs"]) == reader_paths, "unexpected reader source inventory")
    if not proofs_only:
        for relative, expected_digest in manifest["reader_inputs"].items():
            require(digest((root / relative).read_bytes()) == expected_digest,
                    f"reader input digest drift: {relative}")
    lean = root / PACKAGE / "lean"
    prefix = f"{PACKAGE}/lean/"
    inventory = {path.removeprefix(prefix) for path in expected if path.startswith(prefix)}
    require(lean_inventory(lean) == inventory, "Lean workspace contains missing or extra project files")
    for name in sorted(path for path in inventory if path.endswith(".lean")):
        text = (lean / name).read_text(encoding="utf-8-sig")
        for module in re.findall(r"^import (\S+)", text, re.M):
            if module == "Mathlib" or module.startswith("Mathlib."):
                continue
            require(module == "RubikSpectralCert" or module.startswith("RubikSpectralCert."),
                    f"unexpected project dependency: {module}")
            require(module.replace(".", "/") + ".lean" in inventory,
                    f"project import is not local: {module}")
    config = tomllib.loads((lean / "lakefile.toml").read_text(encoding="utf-8"))
    require(config["require"] == [{"name": "mathlib",
            "git": "https://github.com/leanprover-community/mathlib4.git", "rev": MATHLIB}],
            "unexpected Lake dependency or external path")
    lock = json.loads((lean / "lake-manifest.json").read_bytes())
    packages = lock["packages"]
    require(len(packages) == 9 and all(item["type"] == "git" and
            re.fullmatch(r"[0-9a-f]{40}", item["rev"]) for item in packages),
            "expected nine Git-locked external dependencies")
    require(any(item["name"] == "mathlib" and item["rev"] == MATHLIB for item in packages),
            "Mathlib revision differs")
    require((lean / "lean-toolchain").read_text().strip() == TOOLCHAIN, "compiler specification differs")
    audit = (lean / "AxiomAudit.lean").read_text(encoding="utf-8-sig")
    names = re.findall(r"^#print axioms (\S+)\s*$", audit, re.M)
    require(len(names) == len(set(names)) == 48 and names == manifest["lean"]["audit_declarations"],
            "axiom audit inventory differs")
    require(set(manifest["lean"]["allowed_axioms"]) == ALLOWED and
            manifest["lean"]["toolchain"] == TOOLCHAIN and
            manifest["lean"]["mathlib_revision"] == MATHLIB, "declared proof policy differs")
    relocated = manifest.get("retained_file_relocations", {})
    require(not relocated or relocated == {
        "papers/paper1/paper1_arxiv.pdf": "papers/paper1/paper1_v2_arxiv.pdf"},
        "unexpected retained file relocation")
    for relative, expected_digest in manifest["unchanged_base_files"].items():
        if proofs_only:
            continue
        require(digest((root / relocated.get(relative, relative)).read_bytes()) == expected_digest,
                f"retained earlier input changed: {relative}")
    return manifest


def verify_history(manifest):
    previous = manifest["previous_manuscript"]
    require(previous["source_commit"] == manifest["base_commit"], "earlier source owner differs")
    rows = dict(manifest["unchanged_base_files"])
    rows[previous["path"]] = previous["sha256"]
    for relative, expected in rows.items():
        data = subprocess.check_output(["git", "show", f"{manifest['base_commit']}:{relative}"], cwd=ROOT)
        require(digest(data) == expected, f"earlier Git bytes differ: {relative}")


if __name__ == "__main__":
    try:
        checked = verify()
        verify_history(checked)
        print(f"PASS Paper I v3 extraction: {len(checked['files'])} inputs, 17 Lean files, 48 audit targets")
        print("Source/inventory verification only; this command does not run Lean")
    except (OSError, ValueError, KeyError, subprocess.CalledProcessError) as error:
        print(f"FAIL Paper I v3 extraction: {error}", file=sys.stderr)
        raise SystemExit(1)

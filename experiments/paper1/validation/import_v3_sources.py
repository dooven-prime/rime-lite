"""Explicit one-time extraction of the selected, unpublished Paper I v3 inputs."""

from __future__ import annotations

import argparse
import hashlib
import json
from pathlib import Path
import re
import subprocess


ROOT = Path(__file__).resolve().parents[3]
PACKAGE = "experiments/paper1"
SOURCE = "experiments/exploratory/rubik_spectral_cert"
DRAFT = "papers/paper1/v3.0-draft"
MANIFEST = f"{PACKAGE}/source-manifest.v3.json"
MODULES = (
    "RepoData", "Moves", "Blocks", "Certificates", "DiagLemma", "CoreSpectra",
    "Full", "CommutantBase", "CommutantData", "Commutant", "Paper1Interface",
    "MatrixCoefficientWalk", "EOEigenvector", "EOGroupWalk", "RightWalkSpectrum",
)
GENERATORS = (
    "extract_repo.py", "gen_certs.py", "gen_core.py", "gen_commutant.py",
    "gen_commutant_main.py",
)
REPLACEMENTS = (
    ("../../../experiments/exploratory/rubik_spectral_cert/RubikSpectralCert/",
     "../../experiments/paper1/lean/RubikSpectralCert/"),
    ("../../../experiments/exploratory/rubik_spectral_cert/tools/extract_repo.py",
     "../../experiments/paper1/provenance/generators/extract_repo.py"),
    ("../../../figures/paper1/", "../../figures/paper1/"),
    ("\\path{../exploratory/rubik_spectral_cert/RubikSpectralCert/",
     "\\path{lean/RubikSpectralCert/"),
    ("\\path{experiments/exploratory/rubik_spectral_cert/}",
     "\\path{experiments/paper1/lean/}"),
)


def require(condition, message):
    if not condition:
        raise ValueError(message)


def digest(data):
    return hashlib.sha256(data).hexdigest()


def git_bytes(*args, cwd=ROOT):
    return subprocess.check_output(["git", *args], cwd=cwd)


def source_mapping():
    mapping = {f"{PACKAGE}/lean/{name}": f"{SOURCE}/{name}" for name in (
        "RubikSpectralCert.lean", "AxiomAudit.lean", "lakefile.toml",
        "lake-manifest.json", "lean-toolchain",
    )}
    mapping.update({f"{PACKAGE}/lean/RubikSpectralCert/{name}.lean":
                    f"{SOURCE}/RubikSpectralCert/{name}.lean" for name in MODULES})
    mapping.update({f"{PACKAGE}/provenance/generators/{name}": f"{SOURCE}/tools/{name}"
                    for name in GENERATORS})
    return dict(sorted(mapping.items()))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--source-root", type=Path, required=True)
    args = parser.parse_args()
    source = args.source_root.resolve()
    require(source != ROOT, "source and destination checkouts must differ")
    require(not (ROOT / MANIFEST).exists(), "extraction already exists; do not overwrite a working revision")
    base = git_bytes("rev-parse", "HEAD").decode().strip()
    observed_head = git_bytes("rev-parse", "HEAD", cwd=source).decode().strip()
    mapping = source_mapping()
    manuscript = "papers/paper1/Paper I.md"
    mapping[manuscript] = f"{DRAFT}/MANUSCRIPT.md"
    prepared = {}
    for target, original in sorted(mapping.items()):
        raw = (source / original).read_bytes()
        tracked = subprocess.run(["git", "ls-files", "--error-unmatch", "--", original],
                                 cwd=source, capture_output=True)
        require(tracked.returncode != 0, f"unexpected tracked research input: {original}")
        destination = ROOT / target
        changes = []
        data = raw
        if target == manuscript:
            require(destination.read_bytes() == git_bytes("show", f"{base}:{target}"),
                    "canonical manuscript has local changes")
            for old, new in REPLACEMENTS:
                count = data.count(old.encode())
                if count:
                    data = data.replace(old.encode(), new.encode())
                    changes.append({"old": old, "new": new, "count": count})
        else:
            require(not destination.exists(), f"destination already exists: {target}")
        prepared[target] = (data, {
            "source_path": original, "source_git_commit": None,
            "source_sha256": digest(raw), "sha256": digest(data),
            "bytes": len(data), "path_substitutions": changes,
        })
    preserved = {}
    existing = git_bytes("ls-tree", "-r", "--name-only", base, "--",
                         "papers/paper1", "experiments/paper1").decode().splitlines()
    for relative in existing:
        if relative in {manuscript, f"{PACKAGE}/README.md"}:
            continue
        expected = git_bytes("show", f"{base}:{relative}")
        require((ROOT / relative).read_bytes() == expected, f"baseline already changed: {relative}")
        preserved[relative] = digest(expected)
    for relative, (data, _) in prepared.items():
        destination = ROOT / relative
        destination.parent.mkdir(parents=True, exist_ok=True)
        destination.write_bytes(data)
    audit = (ROOT / PACKAGE / "lean/AxiomAudit.lean").read_text(encoding="utf-8")
    names = re.findall(r"^#print axioms (\S+)\s*$", audit, re.M)
    require(len(names) == len(set(names)) == 48, "unexpected axiom target inventory")
    manifest = {
        "schema": "rime.paper1.source-extraction.v3",
        "status": "LOCAL_PREPARATION_NOT_RELEASE_CANDIDATE",
        "version": "3.0", "publication_identity": None,
        "extracted_on": "2026-12-18", "base_commit": base,
        "research_origin": {
            "kind": "UNCOMMITTED_RESEARCH_INPUTS", "source_git_commit": None,
            "observed_checkout_head": observed_head,
            "note": "The observed HEAD is context, not a commit containing the imported files.",
        },
        "files": {relative: row for relative, (_, row) in prepared.items() if relative != manuscript},
        "manuscript_origin": {
            "source_path": prepared[manuscript][1]["source_path"], "source_git_commit": None,
            "source_sha256": prepared[manuscript][1]["source_sha256"],
            "initial_import_sha256": prepared[manuscript][1]["sha256"],
            "initial_path_substitutions": prepared[manuscript][1]["path_substitutions"],
        },
        "reader_inputs": {manuscript: prepared[manuscript][1]["sha256"]},
        "omitted_source_notes": [{
            "source_path": f"{DRAFT}/{name}",
            "source_sha256": digest((source / DRAFT / name).read_bytes()),
            "disposition": "Scope consolidated in experiments/paper1/README.md; source note not copied.",
        } for name in ("SCOPE.md", "SPECTRAL_REVISIONS.md")],
        "unchanged_base_files": preserved,
        "retained_file_relocations": {},
        "previous_manuscript": {
            "source_commit": base, "path": manuscript,
            "sha256": digest(git_bytes("show", f"{base}:{manuscript}")),
        },
        "lean": {
            "toolchain": "leanprover/lean4:v4.33.0",
            "mathlib_revision": "db584cd6d46c92f209a44c0f1c829460d327499d",
            "audit_declarations": names,
            "allowed_axioms": ["propext", "Classical.choice", "Quot.sound"],
        },
        "excluded": ["full_group_sos_workbench/", "tools/rubik_*.py",
                     "results/", "logs/", ".lake/", "archive/"],
        "scope": [
            "Source extraction and path relocation only; no new publication or reader PDF.",
            "Exact represented spectra and the one-sided full-group bound lambda_2 >= 8/9.",
            "No matching full-group upper bound and no Paper XIX SOS result are imported.",
            "Historical numerical controls and the earlier PDF remain unchanged.",
        ],
    }
    (ROOT / MANIFEST).write_text(json.dumps(manifest, indent=2, ensure_ascii=True) + "\n",
                               encoding="utf-8", newline="\n")
    print(f"Imported {len(prepared) - 1} proof/provenance inputs and the working manuscript")


if __name__ == "__main__":
    main()

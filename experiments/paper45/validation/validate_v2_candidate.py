"""Verify the complete owned XLV v2 review candidate without writing receipts."""

from __future__ import annotations

import hashlib
import json
import os
from pathlib import Path, PurePosixPath
import re
import tomllib

from verify_v2_companion import MANIFEST as COMPANION_MANIFEST, make_manifest, source_map


ROOT = Path(__file__).resolve().parents[3]
PACKAGE = "experiments/paper45"
MANIFEST = f"{PACKAGE}/candidate-manifest.v2.json"
OWNERS = (PACKAGE, "papers/paper45")
CACHE = f"{PACKAGE}/lean/.lake"
WORKFLOWS = {".github/workflows/paper45-v2-candidate.yml", ".github/workflows/paper45-candidate.yml"}
ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}


def require(condition, message):
    if not condition:
        raise ValueError(message)


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def read_json(path):
    return json.loads(path.read_text(encoding="utf-8"))


def inventory(root):
    result = set(WORKFLOWS)
    for owner in OWNERS:
        for parent, dirs, files in os.walk(root / owner, followlinks=False):
            kept = []
            for name in dirs:
                path = Path(parent) / name
                relative = path.relative_to(root).as_posix()
                if relative == CACHE or name in {"__pycache__", ".pytest_cache"}:
                    continue
                require(not path.is_symlink() and not path.is_junction(), f"unexpected directory link: {relative}")
                kept.append(name)
            dirs[:] = kept
            for name in files:
                path = Path(parent) / name
                relative = path.relative_to(root).as_posix()
                if relative != MANIFEST:
                    require(not path.is_symlink(), f"unexpected file link: {relative}")
                    result.add(relative)
    return result


def check_lean_receipt(receipt, expected_inputs=None, expected_names=None):
    require(receipt["status"] == "PASS_STRICT_XLV_V2_LEAN" and receipt["paper_version"] == "2.0",
            "wrong Lean receipt status or version")
    require(receipt["warnings_as_errors"] is True and receipt["warning_count"] == 0,
            "Lean build was not strict and warning-free")
    require(receipt["runtime_receipt_separate_from_retained_evidence"] is True, "unsafe receipt routing")
    require("version 4.33.0," in receipt["lean_version"] and
            "commit d8b18978322de05a8f3dba51ef03cf5461676c17," in receipt["lean_version"], "wrong compiler")
    rows = receipt["audited_declarations"]
    require(receipt["audit_count"] == len(rows) == len({row["declaration"] for row in rows}) == 484,
            "incomplete or duplicate axiom audit")
    require(all(set(row["axioms"]) <= ALLOWED_AXIOMS for row in rows), "unexpected Lean axiom")
    if expected_names is not None:
        require([row["declaration"] for row in rows] == expected_names, "audit declaration set differs")
    if expected_inputs is not None:
        require(receipt["inputs"] == expected_inputs, "fresh Lean receipt has different proof inputs")


def validate(root=ROOT):
    root = Path(root).resolve()
    manifest = read_json(root / MANIFEST)
    require(manifest["schema"] == "rime.paper45.review-candidate.v2" and manifest["paper_version"] == "2.0",
            "wrong candidate identity")
    require(manifest["publication_identity"] is None and manifest["status"] == "LOCAL_REVIEW_CANDIDATE",
            "review candidate must not claim publication")
    require(manifest["formalization_entrypoint"] == f"{PACKAGE}/FORMALIZATION_MAP.v2.md",
            "v2 formalization entry point differs")
    require(manifest["separate_archives"] == {"paper": "papers/paper45/paper45_v2_arxiv.pdf",
                                            "source_manifest": COMPANION_MANIFEST},
            "paper and source archive identities must remain separate")
    expected = manifest["files"]
    require(set(expected) == inventory(root), "owned file-set differs from the candidate manifest")
    for relative, digest in expected.items():
        path = PurePosixPath(relative)
        require(not path.is_absolute() and ".." not in path.parts and "\\" not in relative,
                f"unsafe manifest path: {relative}")
        require(sha(root / relative) == digest, f"candidate digest drift: {relative}")
    required = {
        "papers/paper45/Paper XLV.md", "papers/paper45/references-v2.bib", "papers/paper45/paper45_v2_arxiv.pdf",
        f"{PACKAGE}/claim-map.v2.json", f"{PACKAGE}/source-provenance.v2.json",
        f"{PACKAGE}/controls/joint_radius_control.py", f"{PACKAGE}/validation/replay_v2_lean.py",
        f"{PACKAGE}/validation/replay_v2_controls.py", f"{PACKAGE}/validation/write_v2_ci_receipt.py",
        f"{PACKAGE}/results/lean-replay.v2.json", f"{PACKAGE}/results/finite-controls.v2.json",
        f"{PACKAGE}/results/reader-build.v2.json",
    }
    require(required <= set(expected), "substantive implementation or retained evidence is missing")
    lean = root / PACKAGE / "lean"
    config = tomllib.loads((lean / "lakefile.toml").read_text(encoding="utf-8"))
    require(len(config["require"]) == 1 and config["require"][0]["name"] == "mathlib"
            and "path" not in config["require"][0], "local proof workspace must have no external path dependency")
    require(config["require"][0]["rev"] == "db584cd6d46c92f209a44c0f1c829460d327499d", "wrong Mathlib pin")
    lock = read_json(lean / "lake-manifest.json")
    require(len(lock["packages"]) == 9 and all(row["type"] == "git" and re.fullmatch(r"[a-f0-9]{40}", row["rev"])
                                             for row in lock["packages"]), "unlocked external dependencies")
    provenance = read_json(root / PACKAGE / "source-provenance.v2.json")
    sources = [row["path"] for row in provenance["files"]]
    actual_sources = {path for path in expected if path.startswith(f"{PACKAGE}/lean/") and path.endswith(".lean")}
    require(len(sources) == len(set(sources)) and set(sources) == actual_sources, "incomplete proof-source provenance")
    for row in provenance["files"]:
        require(row["sha256"] == expected[row["path"]], f"provenance drift: {row['path']}")
    external = {"Mathlib", "Lean", "Std", "Batteries", "Aesop", "Qq", "Plausible", "Cli", "ProofWidgets",
                "ImportGraph", "LeanSearchClient"}
    for relative in actual_sources:
        for imports in re.findall(r"^import ([^\n]+)", (root / relative).read_text(encoding="utf-8-sig"), re.M):
            for module in imports.split():
                if module.split(".")[0] not in external:
                    require((lean / (module.replace(".", "/") + ".lean")).is_file(), f"unclosed local import: {module}")
    receipt = read_json(root / PACKAGE / "results/lean-replay.v2.json")
    audit_names = []
    for relative in ("FusionLogEn/AxiomAudit.lean", "FusionLogAllR/AxiomAudit.lean", "InheritedAudit.lean"):
        audit_names += re.findall(r"^#print axioms (\S+)$", (lean / relative).read_text(encoding="utf-8-sig"), re.M)
    check_lean_receipt(receipt, expected_names=audit_names)
    require(receipt["external_dependencies"] == lock["packages"], "Lean receipt uses another lock")
    for relative, digest in receipt["inputs"].items():
        require(expected.get(relative) == digest, f"retained Lean input differs: {relative}")
    names = {row["declaration"] for row in receipt["audited_declarations"]}
    for claim in read_json(root / PACKAGE / "claim-map.v2.json")["claims"]:
        if claim["evidence"] == "lean":
            require(claim["declarations"] and set(claim["declarations"]) <= names, f"unaudited claim: {claim['claim']}")
        else:
            require(claim["evidence"] == "paper-consequence" and not claim["declarations"], "claim promotion")
    reader = read_json(root / PACKAGE / "results/reader-build.v2.json")
    require(reader["status"] == "PASS_LOCAL_READER_V2" and reader["version"] == "2.0", "wrong reader receipt")
    require(reader["max_overfull_pt"] <= 0.5 and reader["named_statements"] == 21 and reader["proof_blocks"] == 22,
            "reader layout or proof structure differs")
    require(expected[reader["reader_pdf"]] == reader["reader_pdf_sha256"], "reader PDF binding differs")
    for relative, digest in reader["inputs"].items():
        if relative.startswith((PACKAGE + "/", "papers/paper45/")):
            require(expected.get(relative) == digest, f"reader input differs: {relative}")
    controls = read_json(root / PACKAGE / "results/finite-controls.v2.json")
    require(controls["status"] == "PASS_BOUNDED_JOINT_RADIUS" and
            [(row["n"], row["joint_objects"], row["radius"]) for row in controls["cases"]] ==
            [(3, 39, 10), (4, 292, 20), (5, 2505, 33), (6, 24306, 49)], "bounded control scope differs")
    require(set(source_map(root).values()) <= set(expected), "unbound source-archive implementation dependency")
    require(read_json(root / COMPANION_MANIFEST) == make_manifest(root), "source companion manifest differs")
    return manifest


if __name__ == "__main__":
    try:
        checked = validate()
        print(f"PASS Paper XLV v2 candidate: {len(checked['files'])} bound files, complete owned inventory")
    except (OSError, ValueError, KeyError) as error:
        raise SystemExit(f"FAIL Paper XLV v2 candidate: {error}")

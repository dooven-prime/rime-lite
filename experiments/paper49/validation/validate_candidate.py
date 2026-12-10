"""Check the closed XLIX candidate inventory and its retained evidence inputs."""

from __future__ import annotations

import argparse
import hashlib
import json
import os
from pathlib import Path
import sys


ROOT = Path(__file__).resolve().parents[3]
PACKAGE = ROOT / "experiments/paper49"
OWNED = ("papers/paper49", "experiments/paper49")
EXECUTION_FILES = (".github/workflows/paper49-candidate.yml",)
MANIFEST = "experiments/paper49/candidate-manifest.v1.json"
RUN_RECEIPT = "experiments/paper49/results/candidate-validation.run.json"
LAKE_CACHES = {"experiments/paper49/lean/.lake", "experiments/paper49/lean/upstream/paper48/.lake"}
CACHE_NAMES = {"__pycache__", ".pytest_cache"}


def require(condition, message):
    if not condition:
        raise ValueError(message)


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def inventory(root):
    files = {}
    for owner in OWNED:
        for parent, dirs, names in os.walk(root / owner, followlinks=False):
            kept = []
            for name in sorted(dirs):
                path = Path(parent) / name
                relative = path.relative_to(root).as_posix()
                if name in CACHE_NAMES or relative in LAKE_CACHES:
                    continue
                require(not path.is_symlink() and not path.is_junction(), f"unexpected directory link: {relative}")
                kept.append(name)
            dirs[:] = kept
            for name in names:
                path = Path(parent) / name
                relative = path.relative_to(root).as_posix()
                if relative in {MANIFEST, RUN_RECEIPT}:
                    continue
                require(not path.is_symlink(), f"unexpected source link: {relative}")
                files[relative] = digest(path)
    for relative in EXECUTION_FILES:
        path = root / relative
        require(path.is_file() and not path.is_symlink(), f"missing candidate execution input: {relative}")
        files[relative] = digest(path)
    return dict(sorted(files.items()))


def verify_evidence(root):
    package = root / "experiments/paper49"
    provenance = json.loads((package / "source-provenance.v1.json").read_text(encoding="utf-8"))
    require(provenance["upstream_commit"] == "47894d37dd082e809287d72300c4bf79c53a456f", "unexpected XLVIII pin")
    for item in provenance["files"]:
        if "role" not in item:
            require(digest(root / item["path"]) == item["sha256"], f"extracted source drift: {item['path']}")
    receipts = (("reader-build.v1.json", "PASS_LOCAL_READER_BUILD"),
                ("lean-replay.v1.json", "PASS_STRICT_LOCAL_LEAN_REPLAY"),
                ("local-controls.v1.json", "PASS_FINITE_LOCAL_CONTROLS"))
    for name, status in receipts:
        receipt = json.loads((package / "results" / name).read_text(encoding="utf-8"))
        require(receipt["status"] == status, f"unsuccessful evidence: {name}")
        for path, expected in receipt["inputs"].items():
            require(digest(root / path) == expected, f"stale evidence input: {path}")
        if name.startswith("reader"):
            require(receipt["proof_count"] == 4 and len(receipt["named_statements"]) == 4,
                    "reader statement/proof conversion incomplete")
            require(digest(root / receipt["reader_pdf"]) == receipt["reader_pdf_sha256"], "reader PDF drift")
        elif name.startswith("lean"):
            require(receipt["generic_warnings_as_errors"] and receipt["actual_adapter_warnings_as_errors"],
                    "strict compilation policy was not applied")
            require(receipt["generic_audit_count"] == 51 and receipt["actual_audit_count"] == 24 and
                    receipt["audit_count"] == len(receipt["audited_declarations"]) == 75,
                    "incomplete axiom audit")
            require(len({x["declaration"] for x in receipt["audited_declarations"]}) == 75,
                    "duplicate audited declaration")
            for item in receipt["audited_declarations"]:
                require(set(item["axioms"]) <= {"propext", "Classical.choice", "Quot.sound"},
                        f"unexpected axiom set: {item['declaration']}")
        else:
            require([x["n"] for x in receipt["cases"]] == [3, 4, 5] and
                    [x["quotient_states"] for x in receipt["cases"]] == [27, 220, 2025],
                    "unexpected finite control domain or counts")


def verify(root):
    expected = json.loads((root / MANIFEST).read_text(encoding="utf-8"))["files"]
    actual = inventory(root)
    require(actual.keys() == expected.keys(),
            f"candidate file-set drift; added={sorted(actual.keys()-expected.keys())}; "
            f"missing={sorted(expected.keys()-actual.keys())}")
    for path, value in actual.items():
        require(value == expected[path], f"candidate digest drift: {path}")
    verify_evidence(root)
    return len(actual)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write-manifest", action="store_true")
    args = parser.parse_args()
    receipt_path = ROOT / RUN_RECEIPT
    receipt_path.unlink(missing_ok=True)
    if args.write_manifest:
        verify_evidence(ROOT)
        manifest = {"schema": "paper49-numbered-candidate-v1", "paper": "XLIX", "version": "1.0",
                    "status": "LOCAL_CANDIDATE_NOT_PUBLISHED", "publication_identity": None,
                    "files": inventory(ROOT), "excluded_files": [MANIFEST, RUN_RECEIPT],
                    "excluded_cache_directories": sorted(LAKE_CACHES),
                    "python_cache_directory_names": sorted(CACHE_NAMES),
                    "proof_boundary": "continuous-ball extensions, local and hybrid constructions, and matching affine-margin lower bound are paper proofs"}
        (ROOT / MANIFEST).write_text(json.dumps(manifest, indent=2) + "\n", encoding="utf-8", newline="\n")
    count = verify(ROOT)
    receipt_path.write_text(json.dumps({"status": "PASS_LOCAL_CANDIDATE", "file_count": count,
                                       "manifest_sha256": digest(ROOT / MANIFEST)}, indent=2) + "\n",
                            encoding="utf-8", newline="\n")
    print(f"PASS Paper XLIX candidate: {count} bound files, exact owned inventory")


if __name__ == "__main__":
    try:
        main()
    except (OSError, KeyError, ValueError) as error:
        print(f"FAIL Paper XLIX candidate: {error}", file=sys.stderr)
        raise SystemExit(1)

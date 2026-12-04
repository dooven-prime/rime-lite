"""Validate the exact paper-owned candidate set, including saved evidence inputs."""

from __future__ import annotations

import argparse
import hashlib
import json
import os
from pathlib import Path
import sys


ROOT = Path(__file__).resolve().parents[3]
PACKAGE = ROOT / "experiments/paper48"
MANIFEST = "experiments/paper48/candidate-manifest.v1.json"
RUN_RECEIPT = "experiments/paper48/results/candidate-validation.run.json"
OWNED = ("papers/paper48", "experiments/paper48")
EXECUTION_FILES = (".github/workflows/.gitattributes", ".github/workflows/paper48-candidate.yml")
IGNORED_DIRS = {".lake", "__pycache__", ".pytest_cache"}


def require(condition, message):
    if not condition:
        raise ValueError(message)


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def inventory(root):
    files = {}
    for owner in OWNED:
        for parent, dirs, names in os.walk(root / owner, followlinks=False):
            retained = []
            for directory in sorted(dirs):
                path = Path(parent) / directory
                relative = path.relative_to(root).as_posix()
                if directory in {"__pycache__", ".pytest_cache"} or relative == "experiments/paper48/lean/.lake":
                    continue
                require(not path.is_symlink() and not path.is_junction(),
                        f"unexpected source directory link: {relative}")
                retained.append(directory)
            dirs[:] = retained
            for name in names:
                path = Path(parent) / name
                relative = path.relative_to(root).as_posix()
                if relative in {MANIFEST, RUN_RECEIPT}:
                    continue
                require(not path.is_symlink(), f"unexpected source symlink: {relative}")
                files[relative] = digest(path)
    for relative in EXECUTION_FILES:
        require((root / relative).is_file(), f"missing candidate execution input: {relative}")
        files[relative] = digest(root / relative)
    return dict(sorted(files.items()))


def verify_evidence(root):
    package = root / "experiments/paper48"
    provenance = json.loads((package / "source-provenance.v1.json").read_text(encoding="utf-8"))
    require(provenance["upstream_commit"] == "364d088753a736b0bee7fa59492eb7cd7b031326",
            "unexpected XLV source pin")
    for item in provenance["files"]:
        if "role" not in item:
            require(digest(root / item["path"]) == item["sha256"],
                    f"extracted source drift: {item['path']}")
    for name, status in (("reader-build.v1.json", "PASS_LOCAL_READER_BUILD"),
                         ("lean-replay.v1.json", "PASS_LOCAL_LEAN_REPLAY")):
        receipt = json.loads((package / "results" / name).read_text(encoding="utf-8"))
        require(receipt["status"] == status, f"missing successful evidence: {name}")
        for path, expected in receipt["inputs"].items():
            require(digest(root / path) == expected, f"stale evidence input: {path}")
        if name.startswith("reader"):
            require(digest(root / receipt["reader_pdf"]) == receipt["reader_pdf_sha256"],
                    "reader PDF is not the built candidate")
            require(receipt["proof_count"] == 7 and len(receipt["named_statements"]) == 7,
                    "incomplete reader proof conversion")
        else:
            require(receipt["audit_count"] == len(receipt["audited_declarations"]) == 30,
                    "incomplete Lean audit")
    controls = json.loads((package / "results/finite-controls.v1.json").read_text(encoding="utf-8"))
    require([x["sites"] for x in controls["joint_depth"]] == list(range(3, 8)),
            "incomplete whole-system control range")
    require([x["right_depth"] for x in controls["joint_depth"]] == [3, 4, 6, 8, 9],
            "unexpected whole-system distinguishing depths")


def verify(root):
    manifest = json.loads((root / MANIFEST).read_text(encoding="utf-8"))
    actual = inventory(root)
    expected = manifest["files"]
    require(actual.keys() == expected.keys(),
            f"candidate file-set drift; added={sorted(actual.keys() - expected.keys())}; "
            f"missing={sorted(expected.keys() - actual.keys())}")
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
        manifest = {"schema": "paper48-numbered-candidate-v1", "paper": "XLVIII",
                    "version": "1.0", "status": "LOCAL_CANDIDATE_NOT_PUBLISHED",
                    "publication_identity": None, "files": inventory(ROOT),
                    "ignored_directories": sorted(IGNORED_DIRS),
                    "excluded_files": [MANIFEST, RUN_RECEIPT],
                    "shared_builder": "fixed Git objects recorded in reader-profile.json; mutable global files are not candidate inputs"}
        (ROOT / MANIFEST).write_text(json.dumps(manifest, indent=2) + "\n", encoding="utf-8", newline="\n")
    count = verify(ROOT)
    receipt_path.write_text(json.dumps({"status": "PASS_LOCAL_CANDIDATE", "file_count": count,
                                       "manifest_sha256": digest(ROOT / MANIFEST)}, indent=2) + "\n",
                            encoding="utf-8", newline="\n")
    print(f"PASS Paper XLVIII candidate: {count} bound files; exact owned file set")


if __name__ == "__main__":
    try:
        main()
    except (ValueError, KeyError, OSError) as error:
        print(f"FAIL Paper XLVIII candidate: {error}", file=sys.stderr)
        raise SystemExit(1)

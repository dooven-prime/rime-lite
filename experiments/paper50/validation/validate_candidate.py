"""Verify the closed Paper L candidate without refreshing any expected input."""

from __future__ import annotations

import argparse
import hashlib
import json
import os
from pathlib import Path, PurePosixPath
import re
import subprocess
import sys

import validate_sources as source_gate
from replay_lean import ALLOWED_AXIOMS, audit_requests


ROOT = Path(__file__).resolve().parents[3]
PACKAGE = "experiments/paper50"
MANIFEST = f"{PACKAGE}/candidate-manifest.v1.json"
WORKFLOW = ".github/workflows/paper50-candidate.yml"
PDF = "papers/paper50/paper50_v1_arxiv.pdf"
OWNERS = ("papers/paper50", PACKAGE)
LAKE_CACHES = {f"{PACKAGE}/lean/.lake", f"{PACKAGE}/lean/upstream/paper48/.lake",
               f"{PACKAGE}/lean/upstream/paper49/.lake"}
require = source_gate.require


def reader_only(name):
    return name.startswith(("papers/paper50/", f"{PACKAGE}/reader-build/")) or name in {
        f"{PACKAGE}/reader-profile.v1.json", f"{PACKAGE}/validation/build_reader.py",
        f"{PACKAGE}/tests/test_reader.py", f"{PACKAGE}/results/reader-build.v1.json",
    }


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def inventory(root, *, companion=False):
    files = {}
    for owner in OWNERS:
        for parent, dirs, names in os.walk(root / owner, followlinks=False):
            kept = []
            for name in sorted(dirs):
                path = Path(parent) / name
                relative = path.relative_to(root).as_posix()
                if name in {"__pycache__", ".pytest_cache"} or relative in LAKE_CACHES:
                    continue
                require(not path.is_symlink() and not path.is_junction(), f"unexpected directory link: {relative}")
                kept.append(name)
            dirs[:] = kept
            for name in names:
                path = Path(parent) / name
                relative = path.relative_to(root).as_posix()
                if relative == MANIFEST or companion and reader_only(relative):
                    continue
                require(not path.is_symlink(), f"unexpected source link: {relative}")
                files[relative] = digest(path)
    require((root / WORKFLOW).is_file() and not (root / WORKFLOW).is_symlink(), "candidate workflow missing")
    files[WORKFLOW] = digest(root / WORKFLOW)
    return dict(sorted(files.items()))


def check_inputs(root, inputs):
    for name, expected in inputs.items():
        path = PurePosixPath(name)
        require(not path.is_absolute() and ".." not in path.parts and "\\" not in name and ":" not in name,
                f"unsafe evidence input: {name}")
        require((root / name).is_file() and digest(root / name) == expected, f"stale evidence input: {name}")


def verify_lean_receipt(root, receipt, record):
    require(receipt["status"] == "PASS_STRICT_LOCAL_LEAN_REPLAY" and receipt["warning_count"] == 0,
            "strict Lean replay did not pass without warnings")
    require(receipt["local_and_vendored_module_count"] == 157, "incomplete author-source build")
    command = receipt["build_command"]
    prefix = f"{PACKAGE}/lean/upstream/paper48/"
    targets = ["@paper48_companion/+" + name.removeprefix(prefix).removesuffix(".lean").replace("/", ".")
               for name in record["files"] if name.startswith(prefix) and name.endswith(".lean")]
    require(command[1:] == ["--rehash", "--no-cache", "--wfail", "build", *targets,
                            "@witnessGeometry/WitnessGeometry", "ComposableWitnessGeometry", "ActualGrid", "ActualComparisonGrid"],
            "strict author-source build target or warning gate differs")
    require("version 4.33.0," in receipt["lean_version"] and
            "commit d8b18978322de05a8f3dba51ef03cf5461676c17," in receipt["lean_version"],
            "unexpected Lean compiler")
    check_inputs(root, receipt["inputs"])
    _, expected = audit_requests(record, root=root)
    inherited = root / PACKAGE / "lean/upstream/paper49/Audit.lean"
    upstream = re.findall(r"^#print axioms (\S+)$", inherited.read_text(encoding="utf-8"), re.M)
    for rows, names, count in ((receipt["audited_declarations"], expected, receipt["audit_count"]),
                              (receipt["upstream_xlix_audits"], upstream, receipt["upstream_xlix_audit_count"])):
        require([row["declaration"] for row in rows] == names and len(rows) == count == len(set(names)),
                "incomplete or duplicate axiom audit")
        require(all(set(row["axioms"]) <= ALLOWED_AXIOMS for row in rows), "unexpected axiom set")
    require(receipt["audit_count"] == 120 and receipt["upstream_xlix_audit_count"] == 51,
            "unexpected audit coverage")
    lock = json.loads((root / PACKAGE / "lean/lake-manifest.json").read_bytes())
    dependencies = [{key: row[key] for key in ("name", "url", "rev")}
                    for row in lock["packages"] if row["type"] == "git"]
    require(receipt["external_dependencies"] == dependencies, "replay dependency identities differ")


def verify_evidence(root, *, companion=False, check_git=False):
    record, _ = source_gate.verify(root, check_git=check_git, reader_required=not companion)
    retained = root / PACKAGE / "results"
    if not companion:
        reader = json.loads((retained / "reader-build.v1.json").read_bytes())
        require(reader["status"] == "PASS_LOCAL_PAPER50_READER_BUILD", "reader build did not pass")
        check_inputs(root, reader["inputs"])
        require(reader["display_math_count"] == 27 and reader["proof_blocks"] == 8 and
                reader["named_statements"] == 9 and reader["bibliography_entries"] == 12 and
                reader["max_overfull_pt"] <= 0.5 and reader["reader_pdf"] == PDF,
                "reader scope or conversion differs")
        require(digest(root / PDF) == reader["reader_pdf_sha256"], "reader PDF drift")
    else:
        require(not (root / "papers/paper50").exists(), "companion archive must not include paper materials")
    lean = json.loads((retained / "lean-replay.v1.json").read_bytes())
    verify_lean_receipt(root, lean, record)
    for name, key in (("lean-build.v1.log", "build_log_sha256"),
                      ("lean-axioms.v1.log", "audit_log_sha256"),
                      ("xlix-axioms.v1.log", "upstream_audit_log_sha256")):
        require(digest(retained / name) == lean[key], f"retained proof log drift: {name}")
    if not companion:
        snapshot = json.loads((root / PACKAGE / "reader-build/provenance.v1.json").read_bytes())
        for name, row in snapshot["files"].items():
            require(digest(root / PACKAGE / "reader-build" / name) == row["sha256"], "reader builder snapshot drift")
            if check_git:
                data = subprocess.check_output(["git", "show", f"{row['source_commit']}:{row['source_path']}"], cwd=root)
                require(hashlib.sha256(data).hexdigest() == row["sha256"], "reader builder Git source differs")


def verify(root=ROOT, *, companion=False, check_git=False):
    root = Path(root).resolve()
    manifest = json.loads((root / MANIFEST).read_bytes())
    require(manifest["schema"] == "paper50-numbered-candidate-v1" and manifest["version"] == "1.0"
            and manifest["paper"] == "L" and manifest["publication_identity"] is None
            and manifest["status"] == "PREPUBLICATION_CANDIDATE", "unexpected candidate identity")
    expected = dict(manifest["files"])
    excluded = sorted(name for name in expected if reader_only(name))
    require(manifest["companion_excludes"] == excluded, "companion exclusion policy differs")
    if companion:
        expected = {name: value for name, value in expected.items() if not reader_only(name)}
    actual = inventory(root, companion=companion)
    require(actual.keys() == expected.keys(),
            f"candidate file-set drift; added={sorted(actual.keys()-expected.keys())}; "
            f"missing={sorted(expected.keys()-actual.keys())}")
    for name, value in actual.items():
        require(value == expected[name], f"candidate digest drift: {name}")
    verify_evidence(root, companion=companion, check_git=check_git)
    return len(actual)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write-manifest", action="store_true", help="explicitly prepare a new local candidate inventory")
    parser.add_argument("--source-archive", action="store_true")
    parser.add_argument("--check-git", action="store_true")
    parser.add_argument("--receipt", type=Path, default=ROOT / "output/paper50-v1/candidate-validation.run.json")
    args = parser.parse_args()
    receipt = args.receipt.resolve()
    require(receipt.is_relative_to(ROOT / "output"), "runtime receipt must stay under output/")
    receipt.parent.mkdir(parents=True, exist_ok=True)
    receipt.unlink(missing_ok=True)
    if args.write_manifest:
        require(not args.source_archive, "an extracted archive must never refresh candidate hashes")
        verify_evidence(ROOT, check_git=args.check_git)
        value = {"schema": "paper50-numbered-candidate-v1", "paper": "L", "version": "1.0",
                 "status": "PREPUBLICATION_CANDIDATE", "publication_identity": None,
                 "files": inventory(ROOT), "excluded_manifest": MANIFEST,
                 "excluded_cache_directories": sorted(LAKE_CACHES),
                 "companion_excludes": sorted(name for name in inventory(ROOT) if reader_only(name)),
                 "scope": "Reader and proof-source candidate; no remote CI, tag or public archive claimed."}
        (ROOT / MANIFEST).write_text(json.dumps(value, indent=2) + "\n", encoding="utf-8", newline="\n")
    count = verify(ROOT, companion=args.source_archive, check_git=args.check_git)
    receipt.write_text(json.dumps({"status": "PASS_LOCAL_CANDIDATE", "bound_files": count,
                                   "manifest_sha256": digest(ROOT / MANIFEST),
                                   "source_archive": args.source_archive}, indent=2) + "\n",
                       encoding="utf-8", newline="\n")
    print(f"PASS Paper L candidate: {count} bound files; source archive={args.source_archive}")


if __name__ == "__main__":
    try:
        main()
    except (OSError, KeyError, ValueError, subprocess.CalledProcessError) as error:
        print(f"FAIL Paper L candidate: {error}", file=sys.stderr)
        raise SystemExit(1)

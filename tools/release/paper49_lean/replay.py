"""Verify and rebuild the standalone Paper XLIX code/Lean companion."""

from __future__ import annotations

import argparse
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys


ROOT = Path(__file__).resolve().parent
PACKAGE = "experiments/paper49"
MANIFEST = "source-manifest.v1.json"
KERNEL_RECEIPT = "replay-output/lean-replay.run.json"
RUN_RECEIPT = "replay-output/companion-replay.run.json"
CACHES = {f"{PACKAGE}/lean/.lake", f"{PACKAGE}/lean/upstream/paper48/.lake"}
AXIOMS = {"propext", "Classical.choice", "Quot.sound"}


def require(condition, message):
    if not condition:
        raise ValueError(message)


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def read_json(path):
    return json.loads(path.read_text(encoding="utf-8"))


def inventory(root):
    result = {}
    for parent, dirs, names in os.walk(root, followlinks=False):
        kept = []
        for name in sorted(dirs):
            path = Path(parent) / name
            relative = path.relative_to(root).as_posix()
            if relative in CACHES or name in {"__pycache__", ".pytest_cache"}:
                continue
            require(not path.is_symlink() and not path.is_junction(), f"unexpected directory link: {relative}")
            kept.append(name)
        dirs[:] = kept
        for name in names:
            path = Path(parent) / name
            relative = path.relative_to(root).as_posix()
            if relative in {MANIFEST, KERNEL_RECEIPT, RUN_RECEIPT}:
                continue
            require(not path.is_symlink(), f"unexpected file link: {relative}")
            require(path.suffix.lower() != ".pdf", "the code companion must not contain a PDF")
            result[relative] = digest(path)
    return dict(sorted(result.items()))


def verify_audit(receipt):
    require(receipt["status"] == "PASS_STRICT_LOCAL_LEAN_REPLAY", "unsuccessful Lean evidence")
    require(receipt["generic_audit_count"] == 51 and receipt["actual_audit_count"] == 24 and
            receipt["audit_count"] == len(receipt["audited_declarations"]) == 75, "incomplete audit")
    require(len({r["declaration"] for r in receipt["audited_declarations"]}) == 75, "duplicate audit entry")
    require(receipt["generic_warnings_as_errors"] and receipt["actual_adapter_warnings_as_errors"],
            "the XLIX build was not strict")
    require("version 4.33.0," in receipt["lean_version"] and
            "commit d8b18978322de05a8f3dba51ef03cf5461676c17," in receipt["lean_version"],
            "unexpected Lean compiler")
    for item in receipt["audited_declarations"]:
        require(set(item["axioms"]) <= AXIOMS, f"unexpected axioms: {item['declaration']}")


def compare_replays(fresh, retained):
    verify_audit(fresh)
    verify_audit(retained)
    for key in ("inputs", "external_dependencies", "audited_declarations", "upstream_warning_policy"):
        require(fresh[key] == retained[key], f"replay differs from frozen proof evidence: {key}")


def verify(root):
    manifest = read_json(root / MANIFEST)
    expected = manifest["files"]
    actual = inventory(root)
    require(actual.keys() == expected.keys(),
            f"file-set drift; added={sorted(actual.keys()-expected.keys())}; missing={sorted(expected.keys()-actual.keys())}")
    for path, value in actual.items():
        require(value == expected[path], f"digest drift: {path}")
    provenance = read_json(root / PACKAGE / "source-provenance.v1.json")
    for item in provenance["files"]:
        if "role" not in item:
            require(expected.get(item["path"]) == item["sha256"], f"proof provenance drift: {item['path']}")
    retained = read_json(root / PACKAGE / "results/lean-replay.v1.json")
    finite = read_json(root / PACKAGE / "results/local-controls.v1.json")
    fresh_ci = read_json(root / "evidence/github-lean-replay.json")
    acceptance = read_json(root / "evidence/github-ci-acceptance.json")
    for receipt in (retained, finite, fresh_ci):
        for path, value in receipt["inputs"].items():
            require(expected.get(path) == value, f"evidence input not present or changed: {path}")
    compare_replays(fresh_ci, retained)
    require(finite["status"] == "PASS_FINITE_LOCAL_CONTROLS" and
            [c["quotient_states"] for c in finite["cases"]] == [27, 220, 2025], "unexpected finite evidence")
    require(acceptance["status"] == "PASS_GITHUB_CANDIDATE_REPLAY" and
            acceptance["commit"] == manifest["proof_source_git_commit"] and
            acceptance["manifest_sha256"] == manifest["candidate_manifest_sha256"] and
            acceptance["fresh_lean_receipt_sha256"] == expected["evidence/github-lean-replay.json"],
            "GitHub evidence identity drift")
    return len(actual)


def use_dependency_cache(root, cache):
    cache = cache.resolve(strict=True)
    for relative in ("lean", "lean/upstream/paper48"):
        link = root / PACKAGE / relative / ".lake/packages"
        if link.exists():
            require(link.resolve() == cache, f"existing dependency directory is not the requested cache: {link}")
            continue
        link.parent.mkdir(parents=True, exist_ok=True)
        if os.name == "nt":
            subprocess.run(["cmd", "/c", "mklink", "/J", str(link), str(cache)], check=True)
        else:
            link.symlink_to(cache, target_is_directory=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--verify-inputs-only", action="store_true")
    mode.add_argument("--controls-only", action="store_true")
    parser.add_argument("--lake", default=os.environ.get("RIME_LAKE_EXE", "lake"))
    parser.add_argument("--dependency-cache", type=Path)
    args = parser.parse_args()
    output = ROOT / RUN_RECEIPT
    output.unlink(missing_ok=True)
    count = verify(ROOT)
    print(f"PASS companion inputs: {count} files; no paper PDF", flush=True)
    if args.verify_inputs_only:
        return
    subprocess.run([sys.executable, "-O", "-B", f"{PACKAGE}/validation/replay_controls.py"], cwd=ROOT, check=True)
    if args.controls_only:
        print("PASS companion finite controls; Lean was not rebuilt in this run")
        return
    if args.dependency_cache:
        use_dependency_cache(ROOT, args.dependency_cache)
    subprocess.run([sys.executable, "-O", "-B", f"{PACKAGE}/validation/replay_lean.py",
                    "--lake", args.lake, "--receipt", str(ROOT / KERNEL_RECEIPT)], cwd=ROOT, check=True)
    compare_replays(read_json(ROOT / KERNEL_RECEIPT), read_json(ROOT / PACKAGE / "results/lean-replay.v1.json"))
    verify(ROOT)
    receipt = {"status": "PASS_COMPANION_KERNEL_AND_CONTROLS", "bound_files": count,
               "source_manifest_sha256": digest(ROOT / MANIFEST),
               "fresh_kernel_receipt_sha256": digest(ROOT / KERNEL_RECEIPT), "audit_count": 75,
               "scope": "fresh strict XLIX library and actual adapters plus bounded controls; external dependency caches may be reused"}
    output.parent.mkdir(parents=True, exist_ok=True)
    output.write_text(json.dumps(receipt, indent=2) + "\n", encoding="utf-8", newline="\n")
    print("PASS independent companion replay: 75 audited declarations")


if __name__ == "__main__":
    try:
        main()
    except (OSError, ValueError, KeyError, subprocess.CalledProcessError) as error:
        print(f"FAIL companion: {error}", file=sys.stderr)
        raise SystemExit(1)

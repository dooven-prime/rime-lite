"""Capture and validate the Paper II v3 PDF-only publication candidate and runner evidence."""

from __future__ import annotations

import argparse
import json
import os
from pathlib import Path, PurePosixPath
import re
import subprocess
import sys

import replay_v3_lean as replay
from validate_sources_v3 import MANIFEST as ORIGIN, PREFIX, ROOT, require, sha, verify as verify_sources


PACKAGE = "experiments/paper2"
CANDIDATE = f"{PACKAGE}/candidate-manifest.v3.json"
WORKFLOW = ".github/workflows/paper2-v3-candidate.yml"
PDF = "papers/paper2/paper2_v3_arxiv.pdf"
READER = f"{PACKAGE}/results/reader-build.v3.json"
LEAN = f"{PACKAGE}/results/lean-replay.v3.json"
EP = f"{PACKAGE}/results/ep-algebra.v3.json"
OWNERS = (PACKAGE, "papers/paper2")
SHARED = {"papers/tex/_build.py", "papers/tex/_postprocess.py", "papers/tex/_clean_hrule.py",
          "figures/paper2/fig1_k_heatmap.png"}
EP_INPUTS = {f"{PACKAGE}/validation/check_ep_algebra_v3.py",
             f"{PREFIX}RubikSpectralCert/RepoData.lean", f"{PREFIX}RubikSpectralCert/Blocks.lean",
             f"{PREFIX}Paper2/CommutatorSupport.lean"}
TARGETS = ["RubikSpectralCert", "Paper2", "Paper2AxiomAudit"]
RUNTIME_NAMES = ("acceptance.run.json", "ep.run.json", "lean.run.json",
                 "lean.run.build.log", "lean.run.audit.log")


def read(root, name):
    return json.loads((Path(root) / name).read_bytes())


def write(path, value):
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(json.dumps(value, indent=2, ensure_ascii=True) + "\n", encoding="utf-8", newline="\n")


def safe_path(name):
    path = PurePosixPath(name)
    require(bool(path.parts) and not path.is_absolute() and ".." not in path.parts
            and "\\" not in name and ":" not in name, f"unsafe candidate path: {name}")


def inventory(root):
    root = Path(root)
    names = {WORKFLOW}
    for owner in OWNERS:
        for parent, dirs, files in os.walk(root / owner, followlinks=False):
            kept = []
            for name in dirs:
                path = Path(parent) / name
                if name in {".lake", "__pycache__", ".pytest_cache"}:
                    continue
                require(not path.is_symlink() and not path.is_junction(), f"linked candidate directory: {path}")
                kept.append(name)
            dirs[:] = kept
            for name in files:
                path = Path(parent) / name
                require(not path.is_symlink(), f"linked candidate file: {path}")
                names.add(path.relative_to(root).as_posix())
    return names - {CANDIDATE}


def check_lean(receipt, origin, root):
    require(receipt["status"] == "PASS_STRICT_PAPER2_V3_LOCAL_REPLAY", "wrong Lean replay status")
    require(receipt["warnings_as_errors"] is True and receipt["warning_count"] == 0
            and receipt["build_targets"] == TARGETS, "Lean replay is not a strict full-library build")
    require(receipt["runtime_receipt_separate_from_retained_evidence"] is True
            and receipt["network_cold_mathlib_build_claimed"] is False, "wrong Lean replay boundary")
    require("version 4.33.0," in receipt["lean_version"] and
            "commit d8b18978322de05a8f3dba51ef03cf5461676c17," in receipt["lean_version"],
            "wrong Lean compiler")
    rows = receipt["audited_declarations"]
    require([row["declaration"] for row in rows] == origin["lean"]["audit_targets"]
            and len(rows) == receipt["audit_count"] == 81, "incomplete retained Lean audit")
    require(all(set(row["axioms"]) <= replay.ALLOWED for row in rows), "unaccepted retained Lean axiom")
    require(receipt["inputs"] == replay.inputs(origin, root), "Lean receipt source binding differs")
    require(receipt["external_dependencies"] == read(root, f"{PREFIX}lake-manifest.json")["packages"],
            "Lean receipt dependency lock differs")
    for key in ("build_log_sha256", "audit_log_sha256"):
        require(re.fullmatch(r"[0-9a-f]{64}", receipt[key]), "missing retained Lean log digest")


def check_ep(receipt, root):
    require(receipt["status"] == "PASS_EXACT_RATIONAL_EP_ALGEBRA_CHECK"
            and receipt["algebra_dimension"] == 20 and receipt["center_dimension"] == 8
            and receipt["all_m2_components_family_noncommutative"] is True, "wrong EP check result")
    require(receipt["inputs"] == {name: sha((Path(root) / name).read_bytes()) for name in EP_INPUTS},
            "EP check source binding differs")
    require(receipt["sympy_version"] == "1.13.1" and len(receipt["components"]) == 8,
            "wrong EP arithmetic or component inventory")


def check_reader(receipt, files, historical):
    require(receipt["status"] == "PASS_LOCAL_PAPER2_V3_READER_BUILD" and receipt["version"] == "3.0"
            and receipt["named_statements"] == 6 and receipt["proof_blocks"] == 4
            and receipt["figure_count"] == 1 and receipt["bibliography_entries"] == 10
            and receipt["max_overfull_pt"] <= 0.5, "wrong retained reader evidence")
    require(receipt["reader_pdf"] == PDF and receipt["reader_pdf_sha256"] == files[PDF],
            "reader PDF binding differs")
    require(set(historical) == SHARED and
            historical == {name: value for name, value in receipt["inputs"].items() if name not in files},
            "historical reader-input set differs")
    for name, expected in receipt["inputs"].items():
        require(files.get(name, historical.get(name)) == expected, f"reader input binding differs: {name}")


def git_hash(root, commit, name):
    return sha(subprocess.check_output(["git", "show", f"{commit}:{name}"], cwd=root))


def verify(root=ROOT, *, check_git=True):
    root = Path(root)
    verify_sources(root, check_git=check_git)
    origin = read(root, ORIGIN)
    candidate = read(root, CANDIDATE)
    require(candidate["schema"] == "rime.paper2.review-candidate.v3"
            and candidate["paper_version"] == "3.0"
            and candidate["status"] == "REVIEW_CANDIDATE_NOT_PUBLISHED"
            and candidate["publication_identity"] is None, "wrong candidate identity")
    require(candidate["publication_package"] == {"kind": "PDF_ONLY", "pdf": PDF, "lean_archive": False}
            and candidate["formalization_entrypoint"] == f"{PACKAGE}/FORMALIZATION_MAP.v3.md",
            "wrong publication contract")
    files = candidate["files"]
    require(set(files) == inventory(root), "candidate file-set differs")
    for name, expected in files.items():
        safe_path(name)
        require(sha((root / name).read_bytes()) == expected, f"candidate digest drift: {name}")
    historical = candidate["historical_build_inputs"]
    require(historical["source_commit"] == origin["base_commit"], "historical reader owner differs")
    check_reader(read(root, READER), files, historical["files"])
    check_lean(read(root, LEAN), origin, root)
    check_ep(read(root, EP), root)
    if check_git:
        for name, expected in historical["files"].items():
            require(git_hash(root, origin["base_commit"], name) == expected,
                    f"historical reader Git object drift: {name}")
        for name, expected in origin["unchanged_legacy_inputs"].items():
            require(git_hash(root, origin["base_commit"], name) == expected,
                    f"historical legacy Git object drift: {name}")
    return len(files)


def capture():
    verify_sources()
    origin = read(ROOT, ORIGIN)
    fresh_lean = read(ROOT, "output/paper2-v3/lean-replay.run.json")
    fresh_ep = read(ROOT, "output/paper2-v3/ep-algebra.run.json")
    reader = read(ROOT, "output/paper2-v3/reader-build.run.json")
    check_lean(fresh_lean, origin, ROOT)
    check_ep(fresh_ep, ROOT)
    for name, expected in reader["inputs"].items():
        require(sha((ROOT / name).read_bytes()) == expected, f"stale local reader build: {name}")
    for name, value in ((LEAN, fresh_lean), (EP, fresh_ep), (READER, reader)):
        write(ROOT / name, value)
    files = {name: sha((ROOT / name).read_bytes()) for name in sorted(inventory(ROOT))}
    historical = {name: value for name, value in reader["inputs"].items() if name not in files}
    check_reader(reader, files, historical)
    candidate = {
        "schema": "rime.paper2.review-candidate.v3", "paper_version": "3.0",
        "status": "REVIEW_CANDIDATE_NOT_PUBLISHED", "publication_identity": None,
        "publication_package": {"kind": "PDF_ONLY", "pdf": PDF, "lean_archive": False},
        "formalization_entrypoint": f"{PACKAGE}/FORMALIZATION_MAP.v3.md",
        "historical_build_inputs": {"source_commit": origin["base_commit"], "files": historical},
        "files": files,
    }
    write(ROOT / CANDIDATE, candidate)
    print(f"Captured Paper II v3 PDF-only candidate: {verify()} files")


def runtime(root):
    root = Path(root).resolve()
    path = (root / "output/paper2-ci").resolve()
    require(path.is_relative_to(root / "output"), "runner evidence must remain under root output/")
    return path


def clear_ci(root=ROOT):
    path = runtime(root)
    path.mkdir(parents=True, exist_ok=True)
    for name in RUNTIME_NAMES:
        target = path / name
        require(target.resolve().is_relative_to(path), "linked runner output escapes its directory")
        target.unlink(missing_ok=True)


def verify_fresh(root, lean_path, ep_path):
    root = Path(root)
    require(lean_path.resolve() == runtime(root) / "lean.run.json"
            and ep_path.resolve() == runtime(root) / "ep.run.json", "runner receipt path differs")
    origin = read(root, ORIGIN)
    fresh = json.loads(lean_path.read_bytes())
    check_lean(fresh, origin, root)
    retained = read(root, LEAN)
    for key in ("inputs", "external_dependencies", "build_targets", "audit_count", "audited_declarations",
                "warnings_as_errors", "warning_count"):
        require(fresh[key] == retained[key], f"runner Lean result differs: {key}")
    for suffix, key in ((".build.log", "build_log_sha256"), (".audit.log", "audit_log_sha256")):
        require(sha(lean_path.with_suffix(suffix).read_bytes()) == fresh[key], "runner Lean log binding differs")
    output = lean_path.with_suffix(".audit.log").read_text(encoding="utf-8")
    require(replay.audit_records(output, origin["lean"]["audit_targets"]) == fresh["audited_declarations"],
            "runner audit output differs")
    ep = json.loads(ep_path.read_bytes())
    check_ep(ep, root)
    require(ep == read(root, EP), "runner exact EP result differs")
    return fresh


def ci_receipt():
    output = runtime(ROOT) / "acceptance.run.json"
    output.unlink(missing_ok=True)
    require(os.environ.get("GITHUB_ACTIONS") == "true", "GitHub runner context required")
    count = verify()
    lean_path, ep_path = output.parent / "lean.run.json", output.parent / "ep.run.json"
    fresh = verify_fresh(ROOT, lean_path, ep_path)
    commit = subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=ROOT, text=True).strip()
    require(commit == os.environ["PAPER2_V3_CANDIDATE_SHA"], "runner checkout differs from candidate SHA")
    run_id, attempt = os.environ["GITHUB_RUN_ID"], os.environ["GITHUB_RUN_ATTEMPT"]
    require(run_id.isdecimal() and attempt.isdecimal(), "invalid GitHub run identity")
    write(output, {
        "status": "PASS_GITHUB_PAPER2_V3_CANDIDATE", "publication_identity": None,
        "commit": commit, "run_id": run_id, "run_attempt": attempt,
        "run_url": f"https://github.com/{os.environ['GITHUB_REPOSITORY']}/actions/runs/{run_id}",
        "manifest_sha256": sha((ROOT / CANDIDATE).read_bytes()), "bound_files": count,
        "reader_pdf_sha256": read(ROOT, READER)["reader_pdf_sha256"],
        "fresh_lean_receipt_sha256": sha(lean_path.read_bytes()),
        "fresh_ep_result_sha256": sha(ep_path.read_bytes()), "audit_count": fresh["audit_count"],
        "scope": "Retained PDF bytes, exact EP control, strict three-library build and 81-target audit; no CI PDF build or Lean ZIP.",
    })
    print(f"PASS runner acceptance: {commit}, {count} files, 81 axiom audits")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("action", choices=("capture", "verify", "clear-ci", "ci-receipt"))
    args = parser.parse_args()
    if args.action == "capture":
        capture()
    elif args.action == "clear-ci":
        clear_ci()
    elif args.action == "ci-receipt":
        ci_receipt()
    else:
        print(f"PASS Paper II v3 PDF-only candidate: {verify()} files")


if __name__ == "__main__":
    try:
        main()
    except (OSError, ValueError, KeyError, subprocess.CalledProcessError) as error:
        print(f"FAIL Paper II v3 candidate: {error}", file=sys.stderr)
        raise SystemExit(1)

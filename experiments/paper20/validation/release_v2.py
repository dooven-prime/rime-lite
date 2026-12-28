"""Bind the Paper XX v2 reader candidate and require fresh runner proof evidence."""

from __future__ import annotations

import argparse
import hashlib
import json
import os
from pathlib import Path, PurePosixPath
import subprocess
import sys

import replay_lean as replay


ROOT = Path(__file__).resolve().parents[3]
PACKAGE = "experiments/paper20"
CANDIDATE = f"{PACKAGE}/candidate-manifest.v2.json"
WORKFLOW = ".github/workflows/paper20-v2-candidate.yml"
PDF = "papers/paper20/paper20_v2_arxiv.pdf"
HISTORICAL_PDF = "papers/paper20/paper20_v1_arxiv.pdf"
TAGGED_PDF = "papers/paper20/paper20_arxiv.pdf"
RECEIPT = f"{PACKAGE}/results/carrier_accessibility_v1.release-receipt.json"
READER = f"{PACKAGE}/results/reader-build.v2.json"
RELEASE_REF = "paper20-v1.0"
OWNERS = (PACKAGE, "papers/paper20", "figures/paper20")
SHARED = (
    "papers/tex/_build.py",
    "papers/tex/_postprocess.py",
    "papers/tex/_clean_hrule.py",
)
RUNTIME_NAMES = (
    "acceptance.run.json",
    "controls.run.json",
    "controls.run.log",
    "lean.run.json",
    "lean.run.build.log",
    "lean.run.audit.log",
)


def require(condition, message):
    if not condition:
        raise ValueError(message)


def sha(data):
    return hashlib.sha256(data).hexdigest()


def read(root, name):
    return json.loads((Path(root) / name).read_bytes())


def write(path, value):
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(json.dumps(value, indent=2, ensure_ascii=True) + "\n", encoding="utf-8", newline="\n")


def safe_name(name):
    path = PurePosixPath(name)
    require(
        not path.is_absolute() and ".." not in path.parts and "\\" not in name and ":" not in name,
        f"unsafe candidate path: {name}",
    )


def git_bytes(root, ref, name):
    safe_name(name)
    return subprocess.check_output(["git", "show", f"{ref}:{name}"], cwd=root)


def inventory(root):
    root = Path(root)
    names = {WORKFLOW, *SHARED}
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


def check_reader(receipt, files):
    require(
        receipt["status"] == "PASS_LOCAL_PAPER20_V2_READER_BUILD"
        and receipt["version"] == "2.0"
        and receipt["named_statements"] == 14
        and receipt["proof_blocks"] == 13
        and receipt["figure_count"] == 2
        and receipt["bibliography_entries"] == 10
        and receipt["bibliography_style"] == "plainurl"
        and receipt["margin_mm"] == 22
        and receipt["max_overfull_pt"] <= 0.5,
        "wrong retained reader evidence",
    )
    require(receipt["lean_acceptance"] == "NOT_ASSESSED_BY_READER_BUILD", "reader is not proof acceptance")
    require(receipt["reader_pdf"] == PDF and receipt["reader_pdf_sha256"] == files[PDF], "reader PDF binding differs")
    expected = set(SHARED) | {
        "papers/paper20/Paper XX.md",
        "papers/paper20/references-v2.bib",
        "figures/paper20/fig1_carrier_survivor_gate.pdf",
        "figures/paper20/fig2_scalar_matrix_activity.pdf",
        f"{PACKAGE}/reader-profile.v2.json",
        f"{PACKAGE}/validation/build_v2_reader.py",
    }
    require(set(receipt["inputs"]) == expected, "reader input inventory differs")
    for name, digest in receipt["inputs"].items():
        require(files.get(name) == digest, f"reader input binding differs: {name}")


def check_historical(root):
    root = Path(root)
    require(
        (root / HISTORICAL_PDF).read_bytes() == git_bytes(root, RELEASE_REF, TAGGED_PDF),
        "historical v1 reader bytes differ from the published tag",
    )
    require(
        (root / RECEIPT).read_bytes() == git_bytes(root, RELEASE_REF, RECEIPT),
        "historical v1 receipt bytes differ from the published tag",
    )
    require(not (root / TAGGED_PDF).exists(), "published v1 reader path must remain the historical tag name only")


def verify(root=ROOT):
    root = Path(root)
    candidate = read(root, CANDIDATE)
    require(
        candidate["schema"] == "rime.paper20.review-candidate.v2"
        and candidate["paper_version"] == "2.0"
        and candidate["status"] == "REVIEW_CANDIDATE_NOT_PUBLISHED"
        and candidate["publication_identity"] is None,
        "wrong candidate identity",
    )
    require(
        candidate["publication_package"] == {"kind": "PDF_ONLY", "pdf": PDF, "lean_archive": False}
        and candidate["formalization_entrypoint"] == f"{PACKAGE}/FORMALIZATION_MAP.v2.md",
        "wrong publication contract",
    )
    require(
        candidate["local_lean_acceptance"] == "NOT_RUN",
        "uncompleted local replay must not be relabelled as passed",
    )
    files = candidate["files"]
    require(set(files) == inventory(root), "candidate file-set differs")
    for name, expected in files.items():
        safe_name(name)
        require(sha((root / name).read_bytes()) == expected, f"candidate digest drift: {name}")
    check_reader(read(root, READER), files)
    check_historical(root)
    require(replay.audit_targets() == candidate["lean"]["audit_targets"], "declared Lean audit targets differ")
    require(candidate["lean"]["audit_count"] == 51, "candidate audit count differs")
    companion = " ".join((root / PACKAGE / "README.md").read_text(encoding="utf-8").split())
    require(
        "Paper XXI is not a corollary of the carrier factorization proved here" in companion,
        "Paper XXI corollary boundary is missing",
    )
    return len(files)


def capture():
    reader = read(ROOT, "output/paper20-v2/reader-build.run.json")
    for name, expected in reader["inputs"].items():
        require(sha((ROOT / name).read_bytes()) == expected, f"stale reader build: {name}")
    write(ROOT / READER, reader)
    files = {name: sha((ROOT / name).read_bytes()) for name in sorted(inventory(ROOT))}
    check_reader(reader, files)
    write(
        ROOT / CANDIDATE,
        {
            "schema": "rime.paper20.review-candidate.v2",
            "paper_version": "2.0",
            "status": "REVIEW_CANDIDATE_NOT_PUBLISHED",
            "publication_identity": None,
            "publication_package": {"kind": "PDF_ONLY", "pdf": PDF, "lean_archive": False},
            "formalization_entrypoint": f"{PACKAGE}/FORMALIZATION_MAP.v2.md",
            "local_lean_acceptance": "NOT_RUN",
            "lean": {"audit_count": 51, "audit_targets": replay.audit_targets()},
            "files": files,
        },
    )
    print(f"Captured Paper XX v2 candidate: {verify()} files; full Lean acceptance requires CI")


def runtime(root=ROOT):
    root = Path(root).resolve()
    path = (root / "output/paper20-ci").resolve()
    require(path.is_relative_to(root / "output"), "runner evidence must remain under root output/")
    return path


def clear_ci(root=ROOT):
    path = runtime(root)
    path.mkdir(parents=True, exist_ok=True)
    for name in RUNTIME_NAMES:
        target = path / name
        require(target.resolve().is_relative_to(path), "linked runner output escapes its directory")
        target.unlink(missing_ok=True)


def check_lean(receipt, root):
    require(receipt["status"] == "PASS_STRICT_PAPER20_V2_LOCAL_REPLAY", "wrong Lean replay status")
    require(
        receipt["warnings_as_errors"] is True
        and receipt["warning_count"] == 0
        and receipt["build_targets"] == replay.TARGETS
        and receipt["audit_elaboration_threads"] == 1,
        "Lean replay is not a strict full-library build",
    )
    require(
        receipt["runtime_receipt_separate_from_retained_evidence"] is True
        and receipt["network_cold_mathlib_build_claimed"] is False,
        "wrong Lean replay boundary",
    )
    require(
        "version 4.33.0," in receipt["lean_version"]
        and "commit d8b18978322de05a8f3dba51ef03cf5461676c17," in receipt["lean_version"],
        "wrong Lean compiler",
    )
    candidate = read(root, CANDIDATE)
    rows = receipt["audited_declarations"]
    require(
        [row["declaration"] for row in rows] == candidate["lean"]["audit_targets"]
        and len(rows) == receipt["audit_count"] == 51,
        "incomplete Lean audit",
    )
    require(all(set(row["axioms"]) <= replay.ALLOWED for row in rows), "unaccepted Lean axiom")
    require(receipt["inputs"] == replay.lean_inputs(), "Lean receipt source binding differs")
    require(
        receipt["external_dependencies"] == read(root, f"{PACKAGE}/lean/lake-manifest.json")["packages"],
        "Lean receipt dependency lock differs",
    )


def check_controls(receipt, root):
    candidate = read(root, CANDIDATE)
    require(
        receipt["status"] == "PASS_PAPER20_V2_RETAINED_CONTROLS"
        and receipt["assertions_enabled"] is True,
        "incomplete retained-control replay",
    )
    require(
        receipt["candidate_manifest_sha256"] == sha((Path(root) / CANDIDATE).read_bytes()),
        "control replay candidate binding differs",
    )
    require(
        receipt["historical_receipt_sha256"] == candidate["files"][RECEIPT],
        "historical receipt binding differs",
    )


def verify_fresh(root, lean_path, controls_path):
    root = Path(root)
    require(
        lean_path.resolve() == runtime(root) / "lean.run.json"
        and controls_path.resolve() == runtime(root) / "controls.run.json",
        "runner receipt path differs",
    )
    fresh = json.loads(lean_path.read_bytes())
    check_lean(fresh, root)
    for suffix, key in ((".build.log", "build_log_sha256"), (".audit.log", "audit_log_sha256")):
        require(sha(lean_path.with_suffix(suffix).read_bytes()) == fresh[key], "runner Lean log binding differs")
    output = lean_path.with_suffix(".audit.log").read_text(encoding="utf-8")
    require(
        replay.audit_records(output, read(root, CANDIDATE)["lean"]["audit_targets"])
        == fresh["audited_declarations"],
        "runner audit output differs",
    )
    controls = json.loads(controls_path.read_bytes())
    check_controls(controls, root)
    require(
        sha((runtime(root) / "controls.run.log").read_bytes()) == controls["runtime_log_sha256"],
        "runner control log binding differs",
    )
    return fresh


def ci_receipt():
    output = runtime() / "acceptance.run.json"
    output.unlink(missing_ok=True)
    require(os.environ.get("GITHUB_ACTIONS") == "true", "GitHub runner context required")
    count = verify()
    fresh = verify_fresh(ROOT, output.parent / "lean.run.json", output.parent / "controls.run.json")
    commit = subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=ROOT, text=True).strip()
    require(commit == os.environ["PAPER20_V2_CANDIDATE_SHA"], "runner checkout differs from candidate SHA")
    run_id, attempt = os.environ["GITHUB_RUN_ID"], os.environ["GITHUB_RUN_ATTEMPT"]
    require(run_id.isdecimal() and attempt.isdecimal(), "invalid GitHub run identity")
    write(
        output,
        {
            "status": "PASS_GITHUB_PAPER20_V2_CANDIDATE",
            "publication_identity": None,
            "commit": commit,
            "run_id": run_id,
            "run_attempt": attempt,
            "run_url": f"https://github.com/{os.environ['GITHUB_REPOSITORY']}/actions/runs/{run_id}",
            "manifest_sha256": sha((ROOT / CANDIDATE).read_bytes()),
            "bound_files": count,
            "reader_pdf_sha256": read(ROOT, READER)["reader_pdf_sha256"],
            "fresh_lean_receipt_sha256": sha((output.parent / "lean.run.json").read_bytes()),
            "fresh_control_receipt_sha256": sha((output.parent / "controls.run.json").read_bytes()),
            "audit_count": fresh["audit_count"],
            "scope": "Retained PDF bytes, retained computational controls, historical v1 receipt, strict five-library build and 51-target audit; no CI PDF build or Lean ZIP.",
        },
    )
    print(f"PASS runner acceptance: {commit}, {count} files, 51 axiom audits")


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
        print(f"PASS Paper XX v2 candidate: {verify()} files")


if __name__ == "__main__":
    try:
        main()
    except (OSError, ValueError, KeyError, subprocess.CalledProcessError) as error:
        print(f"FAIL Paper XX v2 candidate: {error}", file=sys.stderr)
        raise SystemExit(1)

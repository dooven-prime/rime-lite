"""Bind the Paper IV v3 reader candidate and require fresh runner proof evidence."""

from __future__ import annotations

import argparse
import json
import os
from pathlib import Path
import subprocess
import sys

import replay_v3_lean as replay
from validate_sources_v3 import MANIFEST as ORIGIN, PREFIX, ROOT, require, safe_name, sha, verify as verify_sources


PACKAGE = "experiments/paper4"
CANDIDATE = f"{PACKAGE}/candidate-manifest.v3.json"
WORKFLOW = ".github/workflows/paper4-v3-candidate.yml"
PDF = "papers/paper4/paper4_v3_arxiv.pdf"
READER = f"{PACKAGE}/results/reader-build.v3.json"
OWNERS = (PACKAGE, "papers/paper4", "figures/paper4")
SHARED = {"papers/tex/_build.py", "papers/tex/_postprocess.py", "papers/tex/_clean_hrule.py"}
RUNTIME_FILES = {"pyproject.toml", "experiments/__init__.py", "experiments/observation.py"} | {
    f"rime/{stem}.py" for stem in ("__init__", "accessibility", "algebra", "base", "cube", "cubie",
                                  "cubieoperator", "helpers", "rep_utils", "spectral_utils", "spectralstructure")}
CONTROL_FILES = (f"{PACKAGE}/validation/_bootstrap.py",
                 f"{PACKAGE}/validation/rubik_collision_quotient.py",
                 f"{PACKAGE}/validation/rubik_joint_spectrum_registration.py",
                 f"{PACKAGE}/validation/v59_collision_vs_transport.py")
CONTROLS = ("collision", "registration", "transport")
TARGETS = ["RubikSpectralCert", "Paper2", "Paper4", "Paper4AxiomAudit"]
RUNTIME_NAMES = ("acceptance.run.json", "numerics.run.json", "lean.run.json",
                 "lean.run.build.log", "lean.run.audit.log",
                 "numerical-collision.run.log", "numerical-registration.run.log",
                 "numerical-transport.run.log")


def read(root, name):
    return json.loads((Path(root) / name).read_bytes())


def write(path, value):
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(json.dumps(value, indent=2, ensure_ascii=True) + "\n", encoding="utf-8", newline="\n")


def git_bytes(root, commit, name):
    safe_name(name)
    return subprocess.check_output(["git", "show", f"{commit}:{name}"], cwd=root)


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


def check_reader(receipt, files, historical):
    require(receipt["status"] == "PASS_LOCAL_PAPER4_V3_READER_BUILD" and receipt["version"] == "3.0"
            and receipt["named_statements"] == 18 and receipt["proof_blocks"] == 14
            and receipt["figure_count"] == 3 and receipt["bibliography_entries"] == 12
            and receipt["bibliography_style"] == "plainurl" and receipt["max_overfull_pt"] <= 0.5,
            "wrong retained reader evidence")
    require(receipt["lean_acceptance"] == "NOT_ASSESSED_BY_READER_BUILD", "reader is not proof acceptance")
    require(receipt["reader_pdf"] == PDF and receipt["reader_pdf_sha256"] == files[PDF],
            "reader PDF binding differs")
    require(set(historical) == SHARED and historical == {
        name: value for name, value in receipt["inputs"].items() if name not in files},
        "historical reader-input set differs")
    expected = SHARED | {"papers/paper4/Paper IV.md", "papers/paper4/references-v3.bib",
                         "figures/paper4/fig1_joint_spectral_points.png",
                         "figures/paper4/fig2_affine_branch_arrangement.png",
                         "figures/paper4/fig3_collision_graph.png",
                         f"{PACKAGE}/reader-profile.v3.json", f"{PACKAGE}/validation/build_v3_reader.py"}
    require(set(receipt["inputs"]) == expected, "reader input inventory differs")
    for name, digest in receipt["inputs"].items():
        require(files.get(name, historical.get(name)) == digest, f"reader input binding differs: {name}")


def verify(root=ROOT, *, check_git=True):
    root = Path(root)
    verify_sources(root, check_git=check_git)
    origin = read(root, ORIGIN)
    candidate = read(root, CANDIDATE)
    require(candidate["schema"] == "rime.paper4.review-candidate.v3"
            and candidate["paper_version"] == "3.0"
            and candidate["status"] == "REVIEW_CANDIDATE_NOT_PUBLISHED"
            and candidate["publication_identity"] is None, "wrong candidate identity")
    require(candidate["publication_package"] == {"kind": "PDF_ONLY", "pdf": PDF, "lean_archive": False}
            and candidate["formalization_entrypoint"] == f"{PACKAGE}/FORMALIZATION_MAP.v3.md",
            "wrong publication contract")
    require(candidate["local_lean_acceptance"] == "NOT_RUN",
            "uncompleted local replay must not be relabelled as passed")
    files = candidate["files"]
    require(set(files) == inventory(root), "candidate file-set differs")
    for name, expected in files.items():
        safe_name(name)
        require(sha((root / name).read_bytes()) == expected, f"candidate digest drift: {name}")
    historical = candidate["historical_build_inputs"]
    require(historical["source_commit"] == origin["base_commit"], "historical reader owner differs")
    check_reader(read(root, READER), files, historical["files"])
    baseline = candidate["numerical_baseline"]
    require(baseline["source_commit"] == origin["base_commit"] and set(baseline["files"]) == RUNTIME_FILES,
            "numerical runtime closure differs")
    if check_git:
        for name, expected in (historical["files"] | baseline["files"]).items():
            require(sha(git_bytes(root, origin["base_commit"], name)) == expected,
                    f"historical Git source drift: {name}")
    return len(files)


def capture():
    verify_sources(editorial_baseline=True)
    origin = read(ROOT, ORIGIN)
    reader = read(ROOT, "output/paper4-v3/reader-build.run.json")
    for name, expected in reader["inputs"].items():
        require(sha((ROOT / name).read_bytes()) == expected, f"stale reader build: {name}")
    write(ROOT / READER, reader)
    files = {name: sha((ROOT / name).read_bytes()) for name in sorted(inventory(ROOT))}
    historical = {name: value for name, value in reader["inputs"].items() if name not in files}
    check_reader(reader, files, historical)
    baseline = {name: sha(git_bytes(ROOT, origin["base_commit"], name)) for name in sorted(RUNTIME_FILES)}
    write(ROOT / CANDIDATE, {
        "schema": "rime.paper4.review-candidate.v3", "paper_version": "3.0",
        "status": "REVIEW_CANDIDATE_NOT_PUBLISHED", "publication_identity": None,
        "publication_package": {"kind": "PDF_ONLY", "pdf": PDF, "lean_archive": False},
        "formalization_entrypoint": f"{PACKAGE}/FORMALIZATION_MAP.v3.md",
        "local_lean_acceptance": "NOT_RUN",
        "historical_build_inputs": {"source_commit": origin["base_commit"], "files": historical},
        "numerical_baseline": {"source_commit": origin["base_commit"], "files": baseline},
        "files": files,
    })
    print(f"Captured Paper IV v3 candidate: {verify()} files; full Lean acceptance requires CI")


def runtime(root=ROOT):
    root = Path(root).resolve()
    path = (root / "output/paper4-ci").resolve()
    require(path.is_relative_to(root / "output"), "runner evidence must remain under root output/")
    return path


def clear_ci(root=ROOT):
    path = runtime(root)
    path.mkdir(parents=True, exist_ok=True)
    for name in RUNTIME_NAMES:
        target = path / name
        require(target.resolve().is_relative_to(path), "linked runner output escapes its directory")
        target.unlink(missing_ok=True)


def check_lean(receipt, origin, root):
    require(receipt["status"] == "PASS_STRICT_PAPER4_V3_LOCAL_REPLAY", "wrong Lean replay status")
    require(receipt["warnings_as_errors"] is True and receipt["warning_count"] == 0
            and receipt["build_targets"] == TARGETS and receipt["audit_elaboration_threads"] == 1,
            "Lean replay is not a strict full-library build")
    require(receipt["runtime_receipt_separate_from_retained_evidence"] is True
            and receipt["network_cold_mathlib_build_claimed"] is False, "wrong Lean replay boundary")
    require("version 4.33.0," in receipt["lean_version"] and
            "commit d8b18978322de05a8f3dba51ef03cf5461676c17," in receipt["lean_version"],
            "wrong Lean compiler")
    rows = receipt["audited_declarations"]
    require([row["declaration"] for row in rows] == origin["lean"]["audit_targets"]
            and len(rows) == receipt["audit_count"] == 34, "incomplete Lean audit")
    require(all(set(row["axioms"]) <= replay.ALLOWED for row in rows), "unaccepted Lean axiom")
    require(receipt["inputs"] == replay.inputs(origin, root), "Lean receipt source binding differs")
    require(receipt["serial_local_module_order"] == replay.module_order(origin, root),
            "serial local source coverage differs")
    require(receipt["external_dependencies"] == read(root, f"{PREFIX}lake-manifest.json")["packages"],
            "Lean receipt dependency lock differs")


def check_numerics(receipt, root):
    candidate = read(root, CANDIDATE)
    require(receipt["status"] == "PASS_PAPER4_V3_ISOLATED_NUMERICS"
            and receipt["controls"] == list(CONTROLS)
            and receipt["assertions_enabled"] is True
            and receipt["writes_isolated_from_retained_inputs"] is True, "incomplete isolated numerical replay")
    require(receipt["candidate_manifest_sha256"] == sha((Path(root) / CANDIDATE).read_bytes()),
            "numerical replay candidate binding differs")
    require(receipt["runtime_source_commit"] == candidate["numerical_baseline"]["source_commit"]
            and receipt["runtime_sources"] == candidate["numerical_baseline"]["files"],
            "numerical replay runtime binding differs")
    require(receipt["control_sources"] == {name: candidate["files"][name] for name in CONTROL_FILES},
            "numerical implementation binding differs")
    require(receipt["dependency_versions"] == {"numpy": "2.1.3", "scipy": "1.18.0"},
            "numerical dependency version differs")
    require(set(receipt["logs"]) == set(CONTROLS), "numerical log inventory differs")


def verify_fresh(root, lean_path, numerics_path):
    root = Path(root)
    require(lean_path.resolve() == runtime(root) / "lean.run.json" and
            numerics_path.resolve() == runtime(root) / "numerics.run.json", "runner receipt path differs")
    origin = read(root, ORIGIN)
    fresh = json.loads(lean_path.read_bytes())
    check_lean(fresh, origin, root)
    for suffix, key in ((".build.log", "build_log_sha256"), (".audit.log", "audit_log_sha256")):
        require(sha(lean_path.with_suffix(suffix).read_bytes()) == fresh[key], "runner Lean log binding differs")
    output = lean_path.with_suffix(".audit.log").read_text(encoding="utf-8")
    require(replay.audit_records(output, origin["lean"]["audit_targets"]) == fresh["audited_declarations"],
            "runner audit output differs")
    numerics = json.loads(numerics_path.read_bytes())
    check_numerics(numerics, root)
    for stem, expected in numerics["logs"].items():
        require(sha((runtime(root) / f"numerical-{stem}.run.log").read_bytes()) == expected,
                f"runner numerical log binding differs: {stem}")
    return fresh


def ci_receipt():
    output = runtime() / "acceptance.run.json"
    output.unlink(missing_ok=True)
    require(os.environ.get("GITHUB_ACTIONS") == "true", "GitHub runner context required")
    count = verify()
    fresh = verify_fresh(ROOT, output.parent / "lean.run.json", output.parent / "numerics.run.json")
    commit = subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=ROOT, text=True).strip()
    require(commit == os.environ["PAPER4_V3_CANDIDATE_SHA"], "runner checkout differs from candidate SHA")
    run_id, attempt = os.environ["GITHUB_RUN_ID"], os.environ["GITHUB_RUN_ATTEMPT"]
    require(run_id.isdecimal() and attempt.isdecimal(), "invalid GitHub run identity")
    write(output, {
        "status": "PASS_GITHUB_PAPER4_V3_CANDIDATE", "publication_identity": None,
        "commit": commit, "run_id": run_id, "run_attempt": attempt,
        "run_url": f"https://github.com/{os.environ['GITHUB_REPOSITORY']}/actions/runs/{run_id}",
        "manifest_sha256": sha((ROOT / CANDIDATE).read_bytes()), "bound_files": count,
        "reader_pdf_sha256": read(ROOT, READER)["reader_pdf_sha256"],
        "fresh_lean_receipt_sha256": sha((output.parent / "lean.run.json").read_bytes()),
        "fresh_numerical_receipt_sha256": sha((output.parent / "numerics.run.json").read_bytes()),
        "audit_count": fresh["audit_count"],
        "scope": "Retained PDF bytes, three isolated numerical controls, strict four-library build and 34-target audit; no CI PDF build or Lean ZIP.",
    })
    print(f"PASS runner acceptance: {commit}, {count} files, 34 axiom audits")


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
        print(f"PASS Paper IV v3 reader/source candidate: {verify()} files; not full Lean acceptance")


if __name__ == "__main__":
    try:
        main()
    except (OSError, ValueError, KeyError, subprocess.CalledProcessError) as error:
        print(f"FAIL Paper IV v3 candidate: {error}", file=sys.stderr)
        raise SystemExit(1)

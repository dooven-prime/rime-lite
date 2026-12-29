"""Bind the Paper V v3 PDF and sources; accept only fresh runner evidence."""

from __future__ import annotations

import argparse
import hashlib
import json
import os
from pathlib import Path, PurePosixPath
import re
import subprocess
import sys

import replay_lean as replay


ROOT = Path(__file__).resolve().parents[3]
PACKAGE = "experiments/paper5"
CANDIDATE = f"{PACKAGE}/candidate-manifest.v3.json"
WORKFLOW = ".github/workflows/paper5-v3-candidate.yml"
PDF = "papers/paper5/paper5_v3_arxiv.pdf"
READER = f"{PACKAGE}/results/reader-build.v3.json"
EXACT = f"{PACKAGE}/results/characteristic_zero_certificate.v3.json"
SOURCE_COMMIT = "79b052619361c9b2bc3ead8181b39d91a93a0d7f"
SHARED = {f"papers/tex/{name}.py" for name in ("_build", "_postprocess", "_clean_hrule")}
REPO_DATA = "experiments/paper1/lean/RubikSpectralCert/RepoData.lean"
RUNTIME_SOURCES = {f"rime/{name}.py" for name in (
    "__init__", "accessibility", "algebra", "base", "cube", "cubie", "cubieoperator",
    "helpers", "rep_utils", "spectral_utils", "spectralstructure")}
CONTROLS = (
    "exact_support_commutator_counterexample", "low_order_channel_audit", "s4_r1_r2_depth",
    "path_commutator_cancellation", "complement_explosion", "noncomplement_obstruction_enumeration",
    "matrix_nondegeneracy",
)
OWNERS = (PACKAGE, "papers/paper5", "figures/paper5")
RUNTIME_NAMES = ("acceptance.run.json", "controls.run.json", "characteristic-zero.run.json",
                 "lean.run.json", "lean.run.build.log", "lean.run.audit.log",
                 "characteristic-zero.run.log") + tuple(f"{name}.run.log" for name in CONTROLS)


def require(condition, message):
    if not condition:
        raise ValueError(message)


def sha(data):
    return hashlib.sha256(data).hexdigest()


def read(root, name):
    return json.loads((Path(root) / name).read_bytes())


def write(path, value):
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(json.dumps(value, indent=2) + "\n", encoding="utf-8", newline="\n")


def safe_name(name):
    path = PurePosixPath(name)
    require(bool(name) and path.as_posix() == name and not path.is_absolute()
            and ".." not in path.parts and "\\" not in name and ":" not in name,
            f"unsafe candidate path: {name}")


def git_bytes(root, name):
    safe_name(name)
    return subprocess.check_output(["git", "show", f"{SOURCE_COMMIT}:{name}"], cwd=root)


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


def check_reader(reader, files, historical):
    require(reader["status"] == "PASS_LOCAL_PAPER5_V3_READER_BUILD"
            and reader["version"] == "3.0" and reader["named_statements"] == 18
            and reader["proof_blocks"] == 12 and reader["figure_count"] == 3
            and reader["bibliography_entries"] == 13 and reader["bibliography_style"] == "plainurl"
            and reader["margin_mm"] == 22 and reader["max_overfull_pt"] == 0,
            "wrong retained reader evidence")
    require(reader["lean_acceptance"] == "NOT_ASSESSED_BY_READER_BUILD", "reader is not Lean acceptance")
    require(reader["reader_pdf"] == PDF and reader["reader_pdf_sha256"] == files[PDF], "PDF binding differs")
    expected = SHARED | {"papers/paper5/Paper V.md", "papers/paper5/references-v3.bib",
                        f"{PACKAGE}/reader-profile.v3.json", f"{PACKAGE}/validation/build_v3_reader.py"}
    expected.update(f"figures/paper5/{name}.pdf" for name in (
        "fig1_same_support_counterexample", "fig2_low_order_channel_separation", "fig3_rubik_three_layer_depth"))
    require(set(reader["inputs"]) == expected and set(historical) == SHARED, "reader input set differs")
    for name, digest in reader["inputs"].items():
        require(files.get(name, historical.get(name)) == digest, f"reader input binding differs: {name}")


def check_exact(record, files):
    for key, name in {
        "verifier_sha256": f"{PACKAGE}/exact/characteristic_zero_replay.py",
        "source_script_sha256": f"{PACKAGE}/exact/rubik_depth_separation_audit.py",
        "original_certificate_sha256": f"{PACKAGE}/results/rubik_depth_separation_certificate.json",
    }.items():
        require(record[key] == files[name], f"exact replay input binding differs: {name}")
    require(record["route_total_dims"] == [9, 123, 378, 379]
            and record["global_lie_dims_d1_to_d7"] == [6, 18, 53, 95, 117, 122, 122]
            and len(record["route_profiles_d0_to_d3"]) == 81,
            "wrong characteristic-zero result")


def verify(root=ROOT):
    root = Path(root)
    candidate = read(root, CANDIDATE)
    require(candidate["schema"] == "rime.paper5.review-candidate.v3"
            and candidate["paper_version"] == "3.0"
            and candidate["status"] == "REVIEW_CANDIDATE_NOT_PUBLISHED"
            and candidate["publication_identity"] is None, "wrong candidate identity")
    require(candidate["publication_package"] == {"kind": "PDF_ONLY", "pdf": PDF, "lean_archive": False}
            and candidate["formalization_entrypoint"] == f"{PACKAGE}/FORMALIZATION_MAP.v3.md",
            "wrong publication contract")
    files = candidate["files"]
    require(set(files) == inventory(root), "candidate file-set differs")
    for name, expected in files.items():
        safe_name(name)
        require(sha((root / name).read_bytes()) == expected, f"candidate digest drift: {name}")
    historical = candidate["historical_inputs"]
    require(historical["source_commit"] == SOURCE_COMMIT
            and set(historical["files"]) == SHARED | RUNTIME_SOURCES | {REPO_DATA},
            "historical input set differs")
    for name, expected in historical["files"].items():
        require(sha(git_bytes(root, name)) == expected, f"frozen Git input drift: {name}")
    require((root / "papers/paper5/paper5_v2_arxiv.pdf").read_bytes() ==
            git_bytes(root, "papers/paper5/paper5_arxiv.pdf"), "historical v2 reader drift")
    check_reader(read(root, READER), files, {name: historical["files"][name] for name in SHARED})
    exact = read(root, EXACT)
    check_exact(exact, files)
    require(exact["repo_data_sha256"] == historical["files"][REPO_DATA], "generator table owner differs")
    formal = read(root, f"{PACKAGE}/lean/formalization-manifest.json")
    for name, expected in formal["sha256"].items():
        require(files[f"{PACKAGE}/{name}"] == expected, f"inherited Lean source drift: {name}")
    targets = re.findall(r"^#print axioms (\S+)\s*$",
                         (root / PACKAGE / "lean/Paper5AxiomAudit.lean").read_text(encoding="utf-8"), re.M)
    require(targets == candidate["lean"]["audit_targets"] and len(set(targets)) == 227,
            "Lean audit target inventory differs")
    return len(files)


def capture():
    reader = read(ROOT, "output/paper5-v3/reader-build.run.json")
    for name, digest in reader["inputs"].items():
        require(sha((ROOT / name).read_bytes()) == digest, f"stale reader build: {name}")
    write(ROOT / READER, reader)
    files = {name: sha((ROOT / name).read_bytes()) for name in sorted(inventory(ROOT))}
    historical = {name: sha(git_bytes(ROOT, name)) for name in sorted(SHARED | RUNTIME_SOURCES | {REPO_DATA})}
    check_reader(reader, files, {name: historical[name] for name in SHARED})
    write(ROOT / CANDIDATE, {
        "schema": "rime.paper5.review-candidate.v3", "paper_version": "3.0",
        "status": "REVIEW_CANDIDATE_NOT_PUBLISHED", "publication_identity": None,
        "publication_package": {"kind": "PDF_ONLY", "pdf": PDF, "lean_archive": False},
        "formalization_entrypoint": f"{PACKAGE}/FORMALIZATION_MAP.v3.md", "reader_pages": 14,
        "historical_inputs": {"source_commit": SOURCE_COMMIT, "files": historical},
        "lean": {"audit_count": 227, "audit_targets": replay.audit_targets()}, "files": files,
    })
    print(f"Captured Paper V v3 candidate: {verify()} files; PDF-only publication contract")


def runtime(root=ROOT):
    root = Path(root).resolve()
    path = (root / "output/paper5-ci").resolve()
    require(path.is_relative_to(root / "output"), "runner evidence must remain under root output/")
    return path


def clear_ci(root=ROOT):
    path = runtime(root)
    path.mkdir(parents=True, exist_ok=True)
    for name in RUNTIME_NAMES:
        target = path / name
        require(target.resolve().is_relative_to(path), "linked runtime output escapes its directory")
        target.unlink(missing_ok=True)


def check_fresh(root=ROOT):
    root = Path(root)
    output = runtime(root)
    candidate = read(root, CANDIDATE)
    lean = read(output, "lean.run.json")
    require(lean["status"] == "PASS_STRICT_PAPER5_V3_LOCAL_REPLAY"
            and lean["warnings_as_errors"] is True and lean["warning_count"] == 0
            and lean["build_targets"] == ["Paper5"] and lean["audit_count"] == 227
            and lean["audit_elaboration_threads"] == 1, "incomplete strict Lean replay")
    require("version 4.33.0," in lean["lean_version"]
            and "commit d8b18978322de05a8f3dba51ef03cf5461676c17," in lean["lean_version"], "wrong compiler")
    require(lean["network_cold_mathlib_build_claimed"] is False
            and lean["runtime_receipt_separate_from_retained_evidence"] is True, "wrong replay boundary")
    require(lean["inputs"] == replay.lean_inputs(), "Lean receipt input binding differs")
    require(lean["external_dependencies"] == read(root, f"{PACKAGE}/lean/lake-manifest.json")["packages"],
            "Lean dependency lock differs")
    for suffix, field in ((".build.log", "build_log_sha256"), (".audit.log", "audit_log_sha256")):
        require(sha((output / f"lean.run{suffix}").read_bytes()) == lean[field], "Lean log binding differs")
    actual = replay.audit_records((output / "lean.run.audit.log").read_text(encoding="utf-8"),
                                  candidate["lean"]["audit_targets"])
    require(actual == lean["audited_declarations"], "fresh audit records differ")
    controls = read(output, "controls.run.json")
    require(controls["status"] == "PASS_PAPER5_V3_EXACT_AND_FINITE_CONTROLS"
            and controls["assertions_enabled"] is True
            and controls["controls"] == list(CONTROLS)
            and controls["candidate_manifest_sha256"] == sha((root / CANDIDATE).read_bytes()),
            "incomplete fresh control replay")
    require(controls["dependency_versions"] == {"numpy": "2.1.3", "sympy": "1.13.1", "scipy": "1.18.0"},
            "control dependency versions differ")
    expected_logs = {"characteristic-zero"} | set(CONTROLS)
    require(set(controls["logs"]) == expected_logs, "control log inventory differs")
    for name, digest in controls["logs"].items():
        require(sha((output / f"{name}.run.log").read_bytes()) == digest, f"control log binding differs: {name}")
    fresh_exact = read(output, "characteristic-zero.run.json")
    require(fresh_exact == read(root, EXACT), "fresh characteristic-zero result differs")
    require(controls["exact_result_sha256"] == sha((output / "characteristic-zero.run.json").read_bytes()),
            "fresh exact-result binding differs")
    return lean


def ci_receipt():
    output = runtime() / "acceptance.run.json"
    output.unlink(missing_ok=True)
    require(os.environ.get("GITHUB_ACTIONS") == "true", "GitHub runner context required")
    count = verify()
    lean = check_fresh()
    commit = subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=ROOT, text=True).strip()
    require(commit == os.environ["PAPER5_V3_CANDIDATE_SHA"], "runner checkout differs from candidate SHA")
    run_id, attempt = os.environ["GITHUB_RUN_ID"], os.environ["GITHUB_RUN_ATTEMPT"]
    require(run_id.isdecimal() and attempt.isdecimal(), "invalid GitHub run identity")
    write(output, {
        "status": "PASS_GITHUB_PAPER5_V3_CANDIDATE", "publication_identity": None,
        "commit": commit, "run_id": run_id, "run_attempt": attempt,
        "run_url": f"https://github.com/{os.environ['GITHUB_REPOSITORY']}/actions/runs/{run_id}",
        "manifest_sha256": sha((ROOT / CANDIDATE).read_bytes()), "bound_files": count,
        "reader_pdf_sha256": read(ROOT, READER)["reader_pdf_sha256"], "audit_count": lean["audit_count"],
        "lean_receipt_sha256": sha((output.parent / "lean.run.json").read_bytes()),
        "control_receipt_sha256": sha((output.parent / "controls.run.json").read_bytes()),
        "scope": "Retained 14-page PDF, exact characteristic-zero ranks, seven finite controls, and strict 227-target Lean audit; no CI PDF build or Lean ZIP.",
    })
    print(f"PASS runner acceptance: {commit}, {count} bound files, 227 axiom audits")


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
        print(f"PASS Paper V v3 candidate: {verify()} bound files")


if __name__ == "__main__":
    try:
        main()
    except (OSError, ValueError, KeyError, subprocess.CalledProcessError) as error:
        print(f"FAIL Paper V v3 candidate: {error}", file=sys.stderr)
        raise SystemExit(1)

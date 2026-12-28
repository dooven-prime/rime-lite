"""Bind the Paper VII v3 candidate, published proof inputs, and fresh CI evidence."""

from __future__ import annotations

import argparse
import hashlib
import json
import os
from pathlib import Path, PurePosixPath
import re
import subprocess
import sys
import tomllib


ROOT = Path(__file__).resolve().parents[3]
PACKAGE = "experiments/paper7"
LEAN = f"{PACKAGE}/lean/"
MANIFEST = f"{PACKAGE}/candidate-manifest.v3.json"
READER = f"{PACKAGE}/results/reader-build.v3.json"
WORKFLOW = ".github/workflows/paper7-v3-candidate.yml"
PDF = "papers/paper7/paper7_v3_arxiv.pdf"
CONTROL = f"{PACKAGE}/exact/exact_rubik_two_ninths.py"
CERTIFICATE = f"{PACKAGE}/exact/exact_rubik_two_ninths_certificate.json"
EXACT_SHA = "60b9a82cfd0f18b340c7da017bcb56b725821e7a101e90fe8f6671e1dff8b609"
BASE = "97bd89f5b847e3da78fa4fe30f0bb73da8a2c088"
MATHLIB = "db584cd6d46c92f209a44c0f1c829460d327499d"
OWNERS = {
    "RubikSpectralCert": ("paper1-v3.0", "e12eabe6f1bd44ce534cd6d93b5cf4ba156a5c13", "paper1", 16),
    "Paper2": ("paper2-v3.0", "c09b83d97ac8f21b0ab7e681f99cad98e2fcfede", "paper2", 7),
    "Paper3": ("paper3-v3.0", "15529e0cd8e848d13dde339bd7bfd032eba37e4d", "paper3", 5),
}
TARGETS = ["RubikSpectralCert", "Paper2", "Paper3", "Paper7", "Paper7AxiomAudit"]
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
SHARED = {f"papers/tex/{name}.py" for name in ("_build", "_postprocess", "_clean_hrule")}
HELPERS = {f"experiments/exploratory/structural_functionals/incidence_profiles/{name}.py"
           for name in ("incidence_profiles", "exact_canonical_carriers", "exact_n8_spectrum")}
RUNTIME = {"pyproject.toml", "experiments/observation.py"} | HELPERS | {
    f"rime/{name}.py" for name in ("__init__", "accessibility", "algebra", "base", "cube", "cubie",
                                 "cubieoperator", "helpers", "rep_utils", "spectral_utils", "spectralstructure")}
VERSIONS = {"numpy": "2.1.3", "scipy": "1.18.0"}
SKIP_DIRS = {".lake", "__pycache__", ".pytest_cache"}


def require(condition, message):
    if not condition:
        raise ValueError(message)


def sha(data):
    return hashlib.sha256(data).hexdigest()


def safe_name(name):
    require(isinstance(name, str) and bool(name), "empty source path")
    path = PurePosixPath(name)
    require(not path.is_absolute() and ".." not in path.parts and
            "\\" not in name and ":" not in name and path.as_posix() == name,
            f"unsafe source path: {name}")


def read(root, name):
    return json.loads((Path(root) / name).read_bytes())


def write(path, data):
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(json.dumps(data, indent=2, ensure_ascii=True) + "\n", encoding="utf-8", newline="\n")


def git_bytes(root, commit, name):
    safe_name(name)
    return subprocess.check_output(["git", "show", f"{commit}:{name}"], cwd=root)


def walk(root, owner):
    names = set()
    for parent, dirs, files in os.walk(Path(root) / owner, followlinks=False):
        dirs[:] = [name for name in dirs if name not in SKIP_DIRS]
        for name in dirs:
            path = Path(parent) / name
            require(not path.is_symlink() and not path.is_junction(), f"linked source directory: {path}")
        for name in files:
            path = Path(parent) / name
            require(not path.is_symlink(), f"linked source file: {path}")
            names.add(path.relative_to(root).as_posix())
    return names


def inventory(root=ROOT):
    names = {WORKFLOW}
    for owner in (PACKAGE, "papers/paper7", "figures/paper7"):
        names |= walk(root, owner)
    return names - {MANIFEST}


def audit_targets(root=ROOT):
    return re.findall(r"^#print axioms\s+(\S+)\s*$",
                      (Path(root) / LEAN / "Paper7AxiomAudit.lean").read_text(encoding="utf-8"), re.M)


def upstream(root, files):
    result = {}
    for module, (tag, commit, paper, count) in OWNERS.items():
        found = {}
        for name, digest in files.items():
            if not name.startswith(LEAN) or not name.endswith(".lean"):
                continue
            relative = name.removeprefix(LEAN)
            if relative == module + ".lean" or relative.startswith(module + "/"):
                source = f"experiments/{paper}/lean/{relative}"
                require(sha(git_bytes(root, commit, source)) == digest, f"published proof source differs: {name}")
                found[name] = {"source": source, "sha256": digest}
        require(len(found) == count, f"published proof inventory differs: {module}")
        result[module] = {"tag": tag, "commit": commit, "files": found}
    return result


def check_lean_config(root, candidate):
    folder = Path(root) / LEAN
    config = tomllib.loads((folder / "lakefile.toml").read_text(encoding="utf-8"))
    require(config["defaultTargets"] == ["Paper7", "Paper7AxiomAudit"] and
            config["weakLeanArgs"] == ["-j1"] and
            {item["name"] for item in config["lean_lib"]} == set(TARGETS), "Lean library contract differs")
    require(config["require"] == [{"name": "mathlib", "git": "https://github.com/leanprover-community/mathlib4.git",
                                   "rev": MATHLIB}], "Mathlib revision differs")
    require((folder / "lean-toolchain").read_text().strip() == "leanprover/lean4:v4.33.0",
            "Lean compiler pin differs")
    lock = read(root, LEAN + "lake-manifest.json")["packages"]
    require(len(lock) == 9 and all(item["type"] == "git" and re.fullmatch(r"[0-9a-f]{40}", item["rev"])
                                  for item in lock), "dependency lock is not fully pinned")
    require(next(item["rev"] for item in lock if item["name"] == "mathlib") == MATHLIB, "Mathlib lock differs")
    targets = audit_targets(root)
    require(targets == candidate["audit_targets"] and len(set(targets)) == len(targets) == 53,
            "53-target audit inventory differs")
    modules = {name.removeprefix(LEAN).removesuffix(".lean").replace("/", ".")
               for name in candidate["files"] if name.startswith(LEAN) and name.endswith(".lean")}
    require(len(modules) == 34, "Lean module inventory differs")
    for module in modules:
        source = (folder / (module.replace(".", "/") + ".lean")).read_text(encoding="utf-8-sig")
        for line in re.findall(r"^import\s+([^\n]+)", source, re.M):
            for imported in line.split("--", 1)[0].split():
                require(imported in modules or imported.split(".")[0] in {"Mathlib", "Lean", "Std"},
                        f"unclosed Lean import: {module}: {imported}")


def check_reader(root, candidate):
    receipt = read(root, READER)
    files = candidate["files"]
    shared = candidate["historical_reader_inputs"]
    require(set(shared) == SHARED, "historical reader-input inventory differs")
    require(receipt["status"] == "PASS_LOCAL_PAPER7_V3_READER_BUILD" and
            receipt["version"] == "3.0" and receipt["named_statements"] == 16 and
            receipt["proof_blocks"] == 14 and receipt["figure_count"] == 3 and
            receipt["bibliography_entries"] == 10 and receipt["bibliography_style"] == "plainurl" and
            receipt["max_overfull_pt"] <= 0.5 and receipt["margin_mm"] == 22,
            "retained reader evidence differs")
    require(receipt["lean_acceptance"] == "NOT_ASSESSED_BY_READER_BUILD" and
            receipt["reader_pdf"] == PDF and receipt["reader_pdf_sha256"] == files[PDF],
            "reader PDF or proof boundary differs")
    expected = SHARED | {"papers/paper7/Paper VII.md", "papers/paper7/references-v3.bib",
                         f"{PACKAGE}/reader-profile.v3.json", f"{PACKAGE}/validation/build_v3_reader.py"} | {
        f"figures/paper7/{name}.pdf" for name in
        ("fig1_incidence_codimension", "fig3_structured_incidence_layers", "fig2_rubik_incidence_census")}
    require(set(receipt["inputs"]) == expected, "reader source closure differs")
    for name, digest in receipt["inputs"].items():
        require(files.get(name, shared.get(name)) == digest, f"reader input binding differs: {name}")


def verify(root=ROOT, *, check_git=True):
    root = Path(root).resolve()
    candidate = read(root, MANIFEST)
    require(candidate["schema"] == "rime.paper7.review-candidate.v3" and
            candidate["paper_version"] == "3.0" and candidate["publication_identity"] is None and
            candidate["status"] == "REVIEW_CANDIDATE_NOT_PUBLISHED", "wrong candidate identity")
    require(candidate["publication_package"] == {"kind": "PDF_ONLY", "pdf": PDF, "lean_archive": False} and
            candidate["formalization_entrypoint"] == f"{PACKAGE}/FORMALIZATION_MAP.v3.md", "wrong release scope")
    files = candidate["files"]
    require(set(files) == inventory(root), "candidate file-set differs")
    for name, expected in files.items():
        safe_name(name)
        require(sha((root / name).read_bytes()) == expected, f"candidate digest drift: {name}")
    require(files[CERTIFICATE] == EXACT_SHA, "historical exact certificate changed")
    require(candidate["historical_source_commit"] == BASE and
            set(candidate["exact_runtime_inputs"]) == RUNTIME, "exact runtime source closure differs")
    check_reader(root, candidate)
    check_lean_config(root, candidate)
    require(set(candidate["upstream"]) == set(OWNERS), "upstream owner set differs")
    for module, (tag, commit, paper, count) in OWNERS.items():
        owner = candidate["upstream"][module]
        require(owner["tag"] == tag and owner["commit"] == commit and len(owner["files"]) == count,
                f"upstream owner identity differs: {module}")
        expected_names = {name for name in files if name.startswith(LEAN) and name.endswith(".lean") and
                          (name.removeprefix(LEAN) == module + ".lean" or
                           name.removeprefix(LEAN).startswith(module + "/"))}
        require(set(owner["files"]) == expected_names, f"upstream file set differs: {module}")
        for name, row in owner["files"].items():
            require(row == {"source": f"experiments/{paper}/lean/{name.removeprefix(LEAN)}",
                            "sha256": files[name]}, f"upstream source mapping differs: {name}")
            if check_git:
                require(sha(git_bytes(root, commit, row["source"])) == files[name],
                        f"published Git object differs: {name}")
        if check_git:
            actual = subprocess.check_output(["git", "rev-parse", f"refs/tags/{tag}^{{commit}}"],
                                             cwd=root, text=True).strip()
            require(actual == commit, f"published tag moved: {tag}")
    if check_git:
        for name, expected in (candidate["historical_reader_inputs"] | candidate["exact_runtime_inputs"]).items():
            require(sha(git_bytes(root, BASE, name)) == expected, f"historical Git input differs: {name}")
    return len(files)


def capture():
    receipt = read(ROOT, "output/paper7-v3/reader-build.run.json")
    for name, digest in receipt["inputs"].items():
        require(sha((ROOT / name).read_bytes()) == digest, f"stale reader build: {name}")
    write(ROOT / READER, receipt)
    files = {name: sha((ROOT / name).read_bytes()) for name in sorted(inventory())}
    record = {
        "schema": "rime.paper7.review-candidate.v3", "paper_version": "3.0",
        "status": "REVIEW_CANDIDATE_NOT_PUBLISHED", "publication_identity": None,
        "publication_package": {"kind": "PDF_ONLY", "pdf": PDF, "lean_archive": False},
        "formalization_entrypoint": f"{PACKAGE}/FORMALIZATION_MAP.v3.md",
        "historical_source_commit": BASE,
        "historical_reader_inputs": {name: digest for name, digest in receipt["inputs"].items() if name in SHARED},
        "exact_runtime_inputs": {name: sha(git_bytes(ROOT, BASE, name)) for name in sorted(RUNTIME)},
        "upstream": upstream(ROOT, files), "audit_targets": audit_targets(), "files": files,
    }
    write(ROOT / MANIFEST, record)
    print(f"Captured Paper VII v3 candidate: {verify()} files; fresh CI acceptance is separate")


def runtime(root=ROOT):
    root = Path(root).resolve()
    result = (root / "output/paper7-ci").resolve()
    require(result.is_relative_to(root / "output"), "runner output escaped output/")
    return result


def clear_ci(root=ROOT):
    folder = runtime(root)
    folder.mkdir(parents=True, exist_ok=True)
    for name in ("acceptance.run.json", "lean.run.json", "lean.run.build.log", "lean.run.audit.log",
                 "exact.run.json", "exact.run.log"):
        path = folder / name
        require(path.resolve().is_relative_to(folder), "linked runtime output")
        path.unlink(missing_ok=True)


def audit_records(output, expected):
    rows = re.findall(r"'([^']+)' (?:depends on axioms:\s*\[([^]]*)\]|does not depend on any axioms)", output)
    require([name for name, _ in rows] == expected and len(set(expected)) == 53,
            "audit must cover exactly the 53 declared targets in order")
    result = []
    for name, text in rows:
        axioms = sorted(item.strip() for item in text.split(",") if item.strip())
        require(set(axioms) <= ALLOWED, f"unexpected axiom in {name}: {axioms}")
        result.append({"declaration": name, "axioms": axioms})
    return result


def proof_inputs(root, candidate):
    names = {name for name in candidate["files"] if name.startswith(LEAN)} | {
        MANIFEST, f"{PACKAGE}/validation/release_v3.py", f"{PACKAGE}/validation/replay_v3_lean.py"}
    return {name: sha((Path(root) / name).read_bytes()) for name in sorted(names)}


def check_lean(receipt, root, candidate):
    require(receipt["status"] == "PASS_STRICT_PAPER7_V3_REPLAY" and
            receipt["warnings_as_errors"] is True and receipt["warning_count"] == 0 and
            receipt["build_targets"] == TARGETS and receipt["audit_elaboration_threads"] == 1,
            "Lean receipt is not a strict complete build")
    require(receipt["inputs"] == proof_inputs(root, candidate), "Lean receipt source drift")
    require("version 4.33.0," in receipt["lean_version"] and
            "commit d8b18978322de05a8f3dba51ef03cf5461676c17," in receipt["lean_version"], "wrong Lean compiler")
    require(receipt["external_dependencies"] == read(root, LEAN + "lake-manifest.json")["packages"],
            "external dependency lock differs")
    rows = receipt["audited_declarations"]
    require([row["declaration"] for row in rows] == candidate["audit_targets"] and
            len(rows) == receipt["audit_count"] == 53 and
            all(set(row["axioms"]) <= ALLOWED for row in rows), "unaccepted or incomplete axiom audit")
    require(receipt["network_cold_mathlib_build_claimed"] is False and
            receipt["runtime_receipt_separate_from_retained_evidence"] is True, "wrong replay boundary")


def exact_body(certificate):
    return {key: value for key, value in certificate.items() if key not in {"provenance", "timings_seconds"}}


def check_exact(receipt, root, candidate):
    require(receipt["status"] == "PASS_PAPER7_V3_ISOLATED_EXACT_CONTROL" and
            receipt["candidate_manifest_sha256"] == sha((Path(root) / MANIFEST).read_bytes()) and
            receipt["runtime_sources"] == candidate["exact_runtime_inputs"] and
            receipt["historical_source_commit"] == BASE and receipt["dependency_versions"] == VERSIONS,
            "exact receipt source or environment differs")
    require(receipt["control_sha256"] == candidate["files"][CONTROL] and
            receipt["assertions_enabled"] is True and receipt["mathematical_certificate_matches"] is True and
            receipt["retained_certificate_sha256"] == EXACT_SHA and
            receipt["writes_isolated_from_retained_inputs"] is True, "exact replay boundary differs")


def verify_fresh(root=ROOT):
    candidate = read(root, MANIFEST)
    folder = runtime(root)
    lean = read(folder, "lean.run.json")
    exact = read(folder, "exact.run.json")
    check_lean(lean, root, candidate)
    check_exact(exact, root, candidate)
    for name, digest in (("lean.run.build.log", lean["build_log_sha256"]),
                         ("lean.run.audit.log", lean["audit_log_sha256"]),
                         ("exact.run.log", exact["log_sha256"])):
        require(sha((folder / name).read_bytes()) == digest, f"runtime log drift: {name}")
    require(audit_records((folder / "lean.run.audit.log").read_text(encoding="utf-8"),
                          candidate["audit_targets"]) == lean["audited_declarations"], "audit log differs")
    certificate = read(folder, "exact/exact_rubik_two_ninths_certificate.json")
    require(sha((folder / "exact/exact_rubik_two_ninths_certificate.json").read_bytes()) ==
            exact["fresh_certificate_sha256"], "fresh exact certificate drift")
    require(exact_body(certificate) == exact_body(read(root, CERTIFICATE)), "fresh mathematical certificate differs")
    require(certificate["verdict"]["all_pass"] is True, "failed exact verdict")
    return candidate


def ci_receipt():
    path = runtime() / "acceptance.run.json"
    path.unlink(missing_ok=True)
    require(os.environ.get("GITHUB_ACTIONS") == "true", "GitHub runner context required")
    count = verify()
    verify_fresh()
    commit = subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=ROOT, text=True).strip()
    require(commit == os.environ["PAPER7_V3_CANDIDATE_SHA"], "runner checkout differs from candidate SHA")
    run_id, attempt = os.environ["GITHUB_RUN_ID"], os.environ["GITHUB_RUN_ATTEMPT"]
    require(run_id.isdecimal() and attempt.isdecimal(), "invalid runner identity")
    write(path, {
        "status": "PASS_GITHUB_PAPER7_V3_CANDIDATE", "publication_identity": None,
        "commit": commit, "run_id": run_id, "run_attempt": attempt,
        "run_url": f"https://github.com/{os.environ['GITHUB_REPOSITORY']}/actions/runs/{run_id}",
        "manifest_sha256": sha((ROOT / MANIFEST).read_bytes()), "bound_files": count,
        "reader_pdf_sha256": read(ROOT, READER)["reader_pdf_sha256"], "audit_count": 53,
        "fresh_lean_receipt_sha256": sha((path.parent / "lean.run.json").read_bytes()),
        "fresh_exact_receipt_sha256": sha((path.parent / "exact.run.json").read_bytes()),
        "scope": "Retained reader, isolated exact control, strict five-library build and 53-target audit; no CI PDF build or Lean ZIP.",
    })
    print(f"PASS fresh runner acceptance: {commit}, {count} bound files, 53 audits")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("action", choices=("capture", "verify", "clear-ci", "check-replays", "ci-receipt"))
    args = parser.parse_args()
    if args.action == "capture":
        capture()
    elif args.action == "clear-ci":
        clear_ci()
    elif args.action == "check-replays":
        verify()
        verify_fresh()
        print("PASS fresh local exact and Lean receipts; no GitHub acceptance claimed")
    elif args.action == "ci-receipt":
        ci_receipt()
    else:
        print(f"PASS Paper VII v3 source/reader candidate: {verify()} files; replay acceptance is separate")


if __name__ == "__main__":
    try:
        main()
    except (OSError, ValueError, KeyError, TypeError, subprocess.CalledProcessError) as error:
        print(f"FAIL Paper VII v3 candidate: {error}", file=sys.stderr)
        raise SystemExit(1)

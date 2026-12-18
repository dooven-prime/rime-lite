"""Freeze and verify Paper I v3 candidates and the separate Lean source archive."""

from __future__ import annotations

import argparse
import json
import os
from pathlib import Path, PurePosixPath
import subprocess
import sys
from tempfile import TemporaryDirectory
import zipfile

import replay_v3_lean as replay
from validate_v3_inputs import MANIFEST as ORIGIN, ROOT, PACKAGE, digest, require, verify, verify_history


CANDIDATE = f"{PACKAGE}/candidate-manifest.v3.json"
COMPANION = f"{PACKAGE}/companion-manifest.v3.json"
WORKFLOW = ".github/workflows/paper1-v3-candidate.yml"
PDF = "papers/paper1/paper1_v3_arxiv.pdf"
OWNERS = (PACKAGE, "papers/paper1", "figures/paper1")
NUMERICAL = ("spectral_ladder", "block_composition", "k_absence", "projector_algebra",
             "co_eo_analytic_spectrum", "symmetry_breaking")
IGNORED_FIGURES = {f"figures/paper1/{stem}.pdf" for stem in (
    "fig1_spectral_collapse", "fig3_phase_cancellation", "fig4_symmetry_breaking")}


def read(root, name):
    return json.loads((Path(root) / name).read_bytes())


def encoded(value):
    return (json.dumps(value, indent=2, ensure_ascii=True) + "\n").encode("utf-8")


def safe_path(name):
    path = PurePosixPath(name)
    require(bool(path.parts) and not path.is_absolute() and ".." not in path.parts
            and "\\" not in name and ":" not in name, f"unsafe input path: {name}")


def files_under(root, owner):
    result = set()
    for parent, dirs, names in os.walk(root / owner, followlinks=False):
        kept = []
        for name in dirs:
            path = Path(parent) / name
            if name in {"__pycache__", ".pytest_cache"} or path == root / PACKAGE / "lean/.lake":
                continue
            require(not path.is_symlink() and not path.is_junction(), f"linked input directory: {path}")
            kept.append(name)
        dirs[:] = kept
        for name in names:
            path = Path(parent) / name
            require(not path.is_symlink(), f"linked input file: {path}")
            result.add(path.relative_to(root).as_posix())
    return result


def candidate_inventory(root):
    paths = {WORKFLOW}
    for owner in OWNERS:
        paths.update(files_under(root, owner))
    return paths - {CANDIDATE} - IGNORED_FIGURES


def source_map(root):
    origin = read(root, ORIGIN)
    paths = set(origin["files"])
    paths.update(f"{PACKAGE}/{name}" for name in (
        ".gitattributes", ".gitignore", "FORMALIZATION_MAP.v3.md", "source-manifest.v3.json",
        "results/lean-replay.v3.json", "validation/import_v3_sources.py",
        "validation/validate_v3_inputs.py", "validation/replay_v3_lean.py", "validation/release_v3.py"))
    mapping = {name: name for name in paths}
    mapping["README.md"] = f"{PACKAGE}/archive-v3/README.md"
    mapping["LICENSE"] = f"{PACKAGE}/archive-v3/LICENSE"
    return dict(sorted(mapping.items()))


def check_lean(receipt, origin, expected_inputs, root=ROOT):
    require(receipt["status"] == "PASS_STRICT_PAPER1_V3_LOCAL_REPLAY", "wrong Lean replay status")
    require(receipt["warnings_as_errors"] is True and receipt["warning_count"] == 0,
            "Lean replay was not strict and warning-free")
    require(receipt["runtime_receipt_separate_from_retained_evidence"] is True
            and receipt["paper_files_required_for_replay"] is False, "wrong replay boundary")
    rows = receipt["audited_declarations"]
    require([row["declaration"] for row in rows] == origin["lean"]["audit_declarations"]
            and len(rows) == receipt["audit_count"] == 48, "incomplete Lean audit")
    require(all(set(row["axioms"]) <= replay.ALLOWED for row in rows), "unexpected Lean axiom")
    require("version 4.33.0," in receipt["lean_version"] and
            "commit d8b18978322de05a8f3dba51ef03cf5461676c17," in receipt["lean_version"],
            "wrong Lean compiler")
    require(receipt["inputs"] == expected_inputs, "Lean receipt input identity differs")
    require(receipt["external_dependencies"] == read(root, f"{PACKAGE}/lean/lake-manifest.json")["packages"],
            "Lean receipt dependency lock differs")


def git_bytes(commit, path):
    return subprocess.check_output(["git", "show", f"{commit}:{path}"], cwd=ROOT)


def numerical_sources(commit):
    output = subprocess.check_output(["git", "ls-tree", "-r", "--name-only", commit, "rime"],
                                     cwd=ROOT, text=True)
    return {name: digest(git_bytes(commit, name)) for name in output.splitlines() if name.endswith(".py")}


def capture():
    origin = verify()
    verify_history(origin)
    fresh = read(ROOT, "output/paper1-v3/lean-reader-refined.run.json")
    check_lean(fresh, origin, replay.inputs(origin))
    reader = read(ROOT, "output/paper1-v3/reader-build.run.json")
    require(reader["status"] == "PASS_LOCAL_PAPER1_V3_READER_BUILD" and
            reader["reader_pdf"] == PDF and digest((ROOT / PDF).read_bytes()) == reader["reader_pdf_sha256"],
            "reader PDF differs from the successful build")
    for name, expected in reader["inputs"].items():
        require(digest((ROOT / name).read_bytes()) == expected, f"stale reader build input: {name}")
    (ROOT / PACKAGE / "results/lean-replay.v3.json").write_bytes(encoded(fresh))
    (ROOT / PACKAGE / "results/reader-build.v3.json").write_bytes(encoded(reader))
    source = {
        "schema": "rime.paper1.lean-companion.v3", "paper_version": "3.0",
        "status": "SOURCE_COMPANION_CANDIDATE", "publication_identity": None,
        "formalization_entrypoint": f"{PACKAGE}/FORMALIZATION_MAP.v3.md",
        "separate_paper": {"pdf_name": Path(PDF).name, "pdf_sha256": reader["reader_pdf_sha256"],
                           "included": False},
        "runtime_exceptions": ["output/", f"{PACKAGE}/lean/.lake/", "__pycache__/", ".pytest_cache/"],
        "files": {target: digest((ROOT / path).read_bytes()) for target, path in source_map(ROOT).items()},
    }
    (ROOT / COMPANION).write_bytes(encoded(source))
    files = {name: digest((ROOT / name).read_bytes()) for name in sorted(candidate_inventory(ROOT))}
    historical = {name: value for name, value in reader["inputs"].items() if name not in files}
    for name, expected in historical.items():
        require(digest(git_bytes(origin["base_commit"], name)) == expected,
                f"shared reader input is not at the historical base: {name}")
    candidate = {
        "schema": "rime.paper1.review-candidate.v3", "paper_version": "3.0",
        "status": "REVIEW_CANDIDATE_NOT_PUBLISHED", "publication_identity": None,
        "formalization_entrypoint": f"{PACKAGE}/FORMALIZATION_MAP.v3.md",
        "reader_pdf": PDF, "companion_manifest": COMPANION,
        "historical_build_inputs": {"source_commit": origin["base_commit"], "files": historical},
        "numerical_baseline": {"source_commit": origin["base_commit"],
                               "files": numerical_sources(origin["base_commit"]),
                               "controls": list(NUMERICAL), "assertions_enabled": True},
        "files": files,
    }
    (ROOT / CANDIDATE).write_bytes(encoded(candidate))
    validate()
    print(f"Captured {len(files)} candidate files and {len(source['files'])} separate Lean archive inputs")


def validate(root=ROOT, *, history=True):
    root = Path(root).resolve()
    origin = verify(root, proofs_only=True)
    manifest = read(root, CANDIDATE)
    require(manifest["schema"] == "rime.paper1.review-candidate.v3"
            and manifest["paper_version"] == "3.0"
            and manifest["status"] == "REVIEW_CANDIDATE_NOT_PUBLISHED"
            and manifest["publication_identity"] is None, "wrong candidate identity")
    require(manifest["reader_pdf"] == PDF and manifest["companion_manifest"] == COMPANION
            and manifest["formalization_entrypoint"] == f"{PACKAGE}/FORMALIZATION_MAP.v3.md",
            "candidate entry point differs")
    require(set(manifest["files"]) == candidate_inventory(root), "candidate file-set differs")
    for name, expected in manifest["files"].items():
        safe_path(name)
        require(digest((root / name).read_bytes()) == expected, f"candidate digest drift: {name}")
    reader = read(root, f"{PACKAGE}/results/reader-build.v3.json")
    require(reader["status"] == "PASS_LOCAL_PAPER1_V3_READER_BUILD" and reader["version"] == "3.0"
            and reader["max_overfull_pt"] <= 0.5 and reader["named_statements"] == 11
            and reader["proof_blocks"] == 12 and reader["bibliography_entries"] == 12,
            "wrong reader-build evidence")
    require(reader["reader_pdf"] == PDF and manifest["files"][PDF] == reader["reader_pdf_sha256"],
            "reader PDF binding differs")
    historical = manifest["historical_build_inputs"]
    require(historical["source_commit"] == origin["base_commit"], "shared build-input owner differs")
    require(historical["files"] == {name: value for name, value in reader["inputs"].items()
                                    if name not in manifest["files"]}, "shared build-input set differs")
    for name, row in origin["files"].items():
        require(manifest["files"].get(name) == row["sha256"], f"imported source binding differs: {name}")
    for name, expected in origin["reader_inputs"].items():
        require(manifest["files"].get(name, historical["files"].get(name)) == expected,
                f"imported reader binding differs: {name}")
    for name, expected in origin["unchanged_base_files"].items():
        actual = origin.get("retained_file_relocations", {}).get(name, name)
        require(manifest["files"].get(actual) == expected, f"earlier input binding differs: {name}")
    for name, expected in reader["inputs"].items():
        require(manifest["files"].get(name, historical["files"].get(name)) == expected,
                f"reader input binding differs: {name}")
    source = read(root, COMPANION)
    require(source["schema"] == "rime.paper1.lean-companion.v3" and source["paper_version"] == "3.0"
            and source["publication_identity"] is None and source["status"] == "SOURCE_COMPANION_CANDIDATE",
            "wrong companion identity")
    require(source["separate_paper"] == {"pdf_name": Path(PDF).name,
            "pdf_sha256": reader["reader_pdf_sha256"], "included": False}, "paper/source separation differs")
    require(source["files"] == {target: manifest["files"][path]
                                for target, path in source_map(root).items()}, "source archive closure differs")
    inputs = replay.inputs(origin, root)
    check_lean(read(root, f"{PACKAGE}/results/lean-replay.v3.json"), origin, inputs, root)
    baseline = manifest["numerical_baseline"]
    require(baseline["source_commit"] == origin["base_commit"] and
            baseline["controls"] == list(NUMERICAL) and baseline["assertions_enabled"] is True,
            "numerical replay boundary differs")
    if history:
        verify_history(origin)
        for name, expected in historical["files"].items():
            require(digest(git_bytes(historical["source_commit"], name)) == expected,
                    f"historical shared builder differs: {name}")
        require(baseline["files"] == numerical_sources(baseline["source_commit"]),
                "historical numerical runtime inventory differs")
    return manifest


def verify_source(root=ROOT):
    root = Path(root).resolve()
    manifest = read(root, COMPANION)
    require(manifest["schema"] == "rime.paper1.lean-companion.v3" and manifest["paper_version"] == "3.0"
            and manifest["status"] == "SOURCE_COMPANION_CANDIDATE"
            and manifest["publication_identity"] is None
            and manifest["formalization_entrypoint"] == f"{PACKAGE}/FORMALIZATION_MAP.v3.md",
            "wrong extracted source identity")
    require(manifest["runtime_exceptions"] == ["output/", f"{PACKAGE}/lean/.lake/",
            "__pycache__/", ".pytest_cache/"], "undeclared source runtime exception")
    actual = files_under(root, Path("."))
    actual = {name for name in actual if not name.startswith("output/")}
    require(actual == set(manifest["files"]) | {COMPANION}, "extracted file-set differs")
    for name, expected in manifest["files"].items():
        safe_path(name)
        require(not name.startswith("papers/") and PurePosixPath(name).suffix.lower() not in
                {".pdf", ".olean", ".ilean"}, f"paper/cache file in Lean archive: {name}")
        require(digest((root / name).read_bytes()) == expected, f"extracted digest drift: {name}")
    origin = verify(root, proofs_only=True)
    inputs = replay.inputs(origin, root)
    check_lean(read(root, f"{PACKAGE}/results/lean-replay.v3.json"), origin, inputs, root)
    return manifest


def package(output, lake=None, dependency_cache=None):
    validate()
    output = output.resolve()
    require(output.is_relative_to(ROOT / "output"), "archive output must remain under output/")
    output.parent.mkdir(parents=True, exist_ok=True)
    acceptance = output.with_suffix(".extraction.json")
    acceptance.unlink(missing_ok=True)
    sources = source_map(ROOT)
    sources[COMPANION] = COMPANION
    manifest = read(ROOT, COMPANION)
    with zipfile.ZipFile(output, "w", zipfile.ZIP_DEFLATED, compresslevel=9) as archive:
        for name, source in sorted(sources.items()):
            payload = (ROOT / source).read_bytes()
            expected = digest((ROOT / COMPANION).read_bytes()) if name == COMPANION else manifest["files"][name]
            require(digest(payload) == expected, f"input changed during packaging: {source}")
            info = zipfile.ZipInfo(name, (2026, 12, 18, 0, 0, 0))
            info.create_system = 3
            info.compress_type = zipfile.ZIP_DEFLATED
            info.external_attr = 0o100644 << 16
            archive.writestr(info, payload, compresslevel=9)
    archive_sha = digest(output.read_bytes())
    fresh = None
    with TemporaryDirectory(prefix="paper1-v3-extraction-", dir=output.parent) as temp:
        root = Path(temp).resolve()
        with zipfile.ZipFile(output) as archive:
            require(sorted(archive.namelist()) == sorted(sources), "ZIP member-set differs")
            for name in archive.namelist():
                safe_path(name)
            archive.extractall(root)
        verify_source(root)
        link = None
        try:
            if lake:
                if dependency_cache:
                    cache = dependency_cache.resolve(strict=True)
                    require(cache.is_dir(), "external cache must be a packages directory")
                    link = root / PACKAGE / "lean/.lake/packages"
                    link.parent.mkdir(parents=True, exist_ok=True)
                    if os.name == "nt":
                        subprocess.run(["cmd", "/c", "mklink", "/J", str(link), str(cache)],
                                       check=True, stdout=subprocess.PIPE, stderr=subprocess.PIPE)
                    else:
                        link.symlink_to(cache, target_is_directory=True)
                runtime = root / "output/paper1-v3/lean-replay.run.json"
                with output.with_suffix(".lean-replay.log").open("w", encoding="utf-8") as log:
                    subprocess.run([sys.executable, "-O", "-B", f"{PACKAGE}/validation/replay_v3_lean.py",
                                    "--lake", lake, "--receipt", str(runtime)], cwd=root,
                                   stdout=log, stderr=subprocess.STDOUT, check=True)
                fresh = read(root, "output/paper1-v3/lean-replay.run.json")
                check_lean(fresh, read(root, ORIGIN), read(ROOT, f"{PACKAGE}/results/lean-replay.v3.json")["inputs"])
                output.with_suffix(".lean.run.json").write_bytes(encoded(fresh))
            verify_source(root)
        finally:
            if link is not None and (link.is_symlink() or link.is_junction()):
                require(link.parent.parent.parent.parent.parent == root, "unexpected temporary link path")
                if os.name == "nt":
                    os.rmdir(link)
                else:
                    link.unlink()
    require(digest(output.read_bytes()) == archive_sha, "archive changed during extraction replay")
    output.with_suffix(".zip.sha256").write_text(f"{archive_sha}  {output.name}\n", encoding="ascii", newline="\n")
    acceptance.write_bytes(encoded({
        "status": "PASS_PAPER1_V3_SOURCE_EXTRACTION", "archive_sha256": archive_sha,
        "manifest_sha256": digest((ROOT / COMPANION).read_bytes()), "members": len(sources),
        "paper_files_included": False, "lean_rebuilt_from_extraction": fresh is not None,
        "audit_count": fresh["audit_count"] if fresh else None, "publication_identity": None,
    }))
    print(f"PASS separate Lean source ZIP: {len(sources)} members; SHA-256 {archive_sha}")


def ci_receipt():
    manifest = validate()
    directory = ROOT / "output/releases"
    extraction = read(directory, "Paper_I_v3.0_Lean_Companion.extraction.json")
    fresh_path = directory / "Paper_I_v3.0_Lean_Companion.lean.run.json"
    fresh = json.loads(fresh_path.read_bytes())
    retained = read(ROOT, f"{PACKAGE}/results/lean-replay.v3.json")
    check_lean(fresh, read(ROOT, ORIGIN), retained["inputs"])
    require(extraction["status"] == "PASS_PAPER1_V3_SOURCE_EXTRACTION" and
            extraction["lean_rebuilt_from_extraction"] is True and extraction["audit_count"] == 48,
            "independent proof replay is incomplete")
    numeric_path = ROOT / "output/paper1-v3/numerical-replay.run.json"
    numeric = json.loads(numeric_path.read_bytes())
    require(numeric["status"] == "PASS_PAPER1_V3_HISTORICAL_NUMERICS" and
            numeric["candidate_manifest_sha256"] == digest((ROOT / CANDIDATE).read_bytes()) and
            numeric["controls"] == list(NUMERICAL) and numeric["assertions_enabled"] is True,
            "fresh numerical replay differs")
    commit = subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=ROOT, text=True).strip()
    require(os.environ.get("GITHUB_ACTIONS") == "true" and
            os.environ.get("PAPER1_V3_CANDIDATE_SHA") == commit, "runner checkout identity differs")
    keys = ("GITHUB_RUN_ID", "GITHUB_RUN_ATTEMPT", "GITHUB_JOB")
    require(all(os.environ.get(key) for key in keys), "missing runner identity")
    target = ROOT / "output/paper1-v3/ci-acceptance.run.json"
    target.write_bytes(encoded({"status": "PASS_GITHUB_PAPER1_V3_REPLAY", "commit": commit,
        "candidate_manifest_sha256": digest((ROOT / CANDIDATE).read_bytes()),
        "fresh_lean_receipt_sha256": digest(fresh_path.read_bytes()),
        "fresh_numerical_receipt_sha256": digest(numeric_path.read_bytes()),
        "companion_sha256": extraction["archive_sha256"], "audit_count": 48, "warning_count": 0,
        "runner": {key: os.environ[key] for key in keys}, "publication_identity": None}))
    print("PASS fresh GitHub Paper I v3 acceptance")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("command", choices=("capture", "verify", "verify-source", "package", "ci-receipt"))
    parser.add_argument("--output", type=Path, default=ROOT / "output/releases/Paper_I_v3.0_Lean_Companion.zip")
    parser.add_argument("--lake")
    parser.add_argument("--dependency-cache", type=Path)
    args = parser.parse_args()
    require(not args.dependency_cache or args.lake, "--dependency-cache requires --lake")
    if args.command == "capture":
        capture()
    elif args.command == "verify":
        checked = validate()
        print(f"PASS Paper I v3 candidate: {len(checked['files'])} exact inputs")
    elif args.command == "verify-source":
        checked = verify_source()
        print(f"PASS separate Lean source: {len(checked['files'])} exact inputs")
    elif args.command == "package":
        package(args.output, args.lake, args.dependency_cache)
    else:
        ci_receipt()


if __name__ == "__main__":
    try:
        main()
    except (OSError, ValueError, KeyError, subprocess.CalledProcessError) as error:
        raise SystemExit(f"FAIL Paper I v3 release: {error}")

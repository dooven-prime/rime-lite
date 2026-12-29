"""Build a deterministic, Lean-only Paper VII source ZIP and test its extraction."""

from __future__ import annotations

import argparse
import hashlib
import json
import os
from pathlib import Path, PurePosixPath
import subprocess
import sys
from tempfile import TemporaryDirectory
import zipfile


ROOT = Path(__file__).resolve().parents[3]
SUPPORT = Path(__file__).resolve().parent
COMMIT = "be455ee1453593c63ce8b08cffeaacbb6edb3f1f"
CANDIDATE = "experiments/paper7/candidate-manifest.v3.json"
PROJECT = "experiments/paper7/lean/"
MAP = "experiments/paper7/FORMALIZATION_MAP.v3.md"
DATE = (2026, 12, 28, 0, 0, 0)


def require(condition, message):
    if not condition:
        raise ValueError(message)


def sha(data):
    return hashlib.sha256(data).hexdigest()


def encoded(value):
    return (json.dumps(value, indent=2, ensure_ascii=True) + "\n").encode("utf-8")


def frozen(name, commit=COMMIT):
    return subprocess.check_output(["git", "show", f"{commit}:{name}"], cwd=ROOT)


def safe_name(name):
    path = PurePosixPath(name)
    require(bool(name) and not path.is_absolute() and ".." not in path.parts and
            "\\" not in name and ":" not in name and path.as_posix() == name, f"unsafe archive path: {name}")


def public_source(name, data):
    safe_name(name)
    require(not name.startswith("papers/") and PurePosixPath(name).suffix.lower() not in
            {".pdf", ".olean", ".ilean", ".zip"}, f"forbidden archive file: {name}")
    text = data.decode("utf-8")
    require(not any(value in text for value in ("E:\\Documents", "E:/Documents", "E:\\Downloads",
                                                "E:/Downloads", "PycharmProjects")),
            f"private filesystem reference in archive: {name}")


def payload():
    raw = frozen(CANDIDATE)
    candidate = json.loads(raw)
    require(candidate["schema"] == "rime.paper7.review-candidate.v3" and
            len(candidate["files"]) == 88 and len(candidate["audit_targets"]) == 53,
            "wrong frozen source candidate")
    names = {name for name in candidate["files"] if name.startswith(PROJECT) and
             (name.endswith(".lean") or name.removeprefix(PROJECT) in
              {"lakefile.toml", "lake-manifest.json", "lean-toolchain"})}
    require(len(names) == 37 and sum(name.endswith(".lean") for name in names) == 34,
            "frozen Lean source/configuration set differs")
    files = {name: frozen(name) for name in sorted(names)}
    for name, data in files.items():
        require(sha(data) == candidate["files"][name], f"frozen proof input drift: {name}")
    for owner in candidate["upstream"].values():
        actual = subprocess.check_output(["git", "rev-parse", f"refs/tags/{owner['tag']}^{{commit}}"],
                                         cwd=ROOT, text=True).strip()
        require(actual == owner["commit"], "upstream tag differs")
        for name, row in owner["files"].items():
            require(name in files and sha(files[name]) == row["sha256"] and
                    sha(frozen(row["source"], owner["commit"])) == row["sha256"],
                    f"upstream proof owner differs: {name}")
    attr = "experiments/paper7/.gitattributes"
    files[attr] = frozen(attr)
    require(sha(files[attr]) == candidate["files"][attr], "source-byte attributes differ")
    map_source = frozen(MAP)
    require(sha(map_source) == candidate["files"][MAP], "formalization map source differs")
    text = map_source.decode("utf-8").replace(
        "../../papers/paper7/Paper%20VII.md", "https://doi.org/10.5281/zenodo.25708565")
    text = text.replace("`lean/", "`experiments/paper7/lean/")
    text = text.replace("# Paper VII v3.0 statement-to-source map", "# Paper VII v3.0 statement-to-source map\n\n"
                        "Archive edition: the manuscript link and source paths are rebased for this Lean-only package. "
                        "The Python controls and retained numerical records mentioned below remain in the repository; "
                        "they are not bundled or required for the Lean replay.")
    files["FORMALIZATION_MAP.v3.md"] = text.encode("utf-8")
    files["README.md"] = (SUPPORT / "ARCHIVE_README.md").read_bytes()
    files["replay_lean.py"] = (SUPPORT / "replay_lean.py").read_bytes()
    files["LICENSE"] = frozen("LICENSE")
    provenance = {
        "schema": "rime.paper7.lean-companion-provenance.v3", "version": "3.0",
        "source_commit": COMMIT,
        "source_url": f"https://github.com/dooven-prime/rime-lite/tree/{COMMIT}/experiments/paper7/lean",
        "repository_candidate": {"path": CANDIDATE, "sha256": sha(raw), "included": False},
        "lean_module_count": 34, "vendored_module_count": 28, "paper_owned_module_count": 6,
        "lean_files": {name: sha(files[name]) for name in sorted(names)},
        "upstream": candidate["upstream"], "audit_targets": candidate["audit_targets"],
        "source_documents": {
            "FORMALIZATION_MAP.v3.md": {"source_path": MAP, "source_sha256": sha(map_source),
                                        "adaptation": "Rebased manuscript link and source paths; added archive-scope note."},
            "LICENSE": {"source_path": "LICENSE", "source_sha256": sha(files["LICENSE"]),
                        "materialization": "Exact Git blob bytes, independent of checkout line endings."},
        },
        "archive_support": {
            "README.md": {"source_path": "tools/release/paper7_v3/ARCHIVE_README.md", "source_git_commit": None},
            "replay_lean.py": {"source_path": "tools/release/paper7_v3/replay_lean.py", "source_git_commit": None},
        },
        "boundary": [
            "Lean sources and configurations are byte-identical to the declared public source commit.",
            "Archive support files are separately hash-bound and are not attributed to that source commit.",
            "The paper, Python controls, full candidate manifest, internal coordination notes and runtime receipts are excluded.",
            "The paper DOI identifies the separate manuscript; a software DOI is not assigned in this source snapshot.",
        ],
    }
    files["PROVENANCE.json"] = encoded(provenance)
    require(len(files) == 43, "archive input count differs")
    for name, data in files.items():
        public_source(name, data)
    manifest = {
        "schema": "rime.paper7.lean-companion.v3", "version": "3.0",
        "source_commit": COMMIT, "software_publication_identity": None,
        "paper": {"doi": "10.5281/zenodo.25708565", "included": False},
        "formalization_entrypoint": "FORMALIZATION_MAP.v3.md", "provenance_entrypoint": "PROVENANCE.json",
        "runtime_exceptions": ["output/", PROJECT + ".lake/", "__pycache__/", ".pytest_cache/"],
        "files": {name: sha(data) for name, data in sorted(files.items())},
    }
    files["source-manifest.json"] = encoded(manifest)
    return dict(sorted(files.items()))


def write_zip(path, files):
    with zipfile.ZipFile(path, "w", zipfile.ZIP_DEFLATED, compresslevel=9) as archive:
        for name, data in sorted(files.items()):
            info = zipfile.ZipInfo(name, DATE)
            info.create_system = 3
            info.compress_type = zipfile.ZIP_DEFLATED
            info.external_attr = 0o100644 << 16
            archive.writestr(info, data, compresslevel=9)


def extract(path, root, files):
    with zipfile.ZipFile(path) as archive:
        names = archive.namelist()
        require(len(names) == len(set(names)) and set(names) == set(files), "ZIP member-set differs")
        for name in names:
            safe_name(name)
            require(archive.read(name) == files[name], f"ZIP member bytes differ: {name}")
        archive.extractall(root)


def package(output, *, lake=None, dependency_cache=None):
    output = output.resolve()
    require(output.is_relative_to(ROOT / "output"), "archive output must remain under output/")
    output.parent.mkdir(parents=True, exist_ok=True)
    for suffix in (".extraction.json", ".lean.run.json", ".zip.sha256"):
        output.with_suffix(suffix).unlink(missing_ok=True)
    files = payload()
    write_zip(output, files)
    archive_sha = sha(output.read_bytes())
    fresh = None
    with TemporaryDirectory(prefix="paper7-extracted-", dir=output.parent) as directory:
        root = Path(directory).resolve()
        extract(output, root, files)
        command = [sys.executable, "-O", "-B", "replay_lean.py"]
        subprocess.run(command + ["--verify-only"], cwd=root, check=True)
        require(not (root / PROJECT / ".lake/build").exists(), "unexpected own proof cache before replay")
        link = None
        try:
            if lake:
                if dependency_cache:
                    cache = dependency_cache.resolve(strict=True)
                    require(cache.is_dir(), "external dependency cache is not a directory")
                    link = root / PROJECT / ".lake/packages"
                    link.parent.mkdir(parents=True, exist_ok=True)
                    if os.name == "nt":
                        subprocess.run(["cmd", "/c", "mklink", "/J", str(link), str(cache)], check=True,
                                       stdout=subprocess.PIPE, stderr=subprocess.PIPE)
                    else:
                        link.symlink_to(cache, target_is_directory=True)
                runtime = root / "output/lean-replay.run.json"
                try:
                    with output.with_suffix(".replay.log").open("w", encoding="utf-8") as log:
                        subprocess.run(command + ["--lake", lake], cwd=root,
                                       env=dict(os.environ, LEAN_NUM_THREADS="1"), stdout=log,
                                       stderr=subprocess.STDOUT, check=True)
                    fresh = json.loads(runtime.read_bytes())
                    require(fresh["status"] == "PASS_STRICT_PAPER7_V3_EXTRACTED_COMPANION" and
                            fresh["audit_count"] == 53 and fresh["warning_count"] == 0 and
                            fresh["local_build_cache_present_at_start"] is False,
                            "independent extraction replay is incomplete")
                finally:
                    for suffix in (".build.log", ".audit.log"):
                        source = runtime.with_suffix(suffix)
                        if source.exists():
                            output.with_suffix(".replay" + suffix).write_bytes(source.read_bytes())
            subprocess.run(command + ["--verify-only"], cwd=root, check=True)
            if fresh:
                output.with_suffix(".lean.run.json").write_bytes(encoded(fresh))
        finally:
            if link is not None and (link.is_symlink() or link.is_junction()):
                require(link.parent.parent.parent.parent.parent.resolve() == root,
                        "temporary dependency link escaped extraction root")
                if os.name == "nt":
                    os.rmdir(link)
                else:
                    link.unlink()
    require(sha(output.read_bytes()) == archive_sha, "archive changed during extraction/replay")
    output.with_suffix(".zip.sha256").write_text(f"{archive_sha}  {output.name}\n", encoding="ascii", newline="\n")
    output.with_suffix(".extraction.json").write_bytes(encoded({
        "status": "PASS_PAPER7_V3_SOURCE_EXTRACTION", "source_commit": COMMIT,
        "archive_sha256": archive_sha, "archive_bytes": output.stat().st_size,
        "manifest_sha256": sha(files["source-manifest.json"]), "archive_members": len(files),
        "manifest_bound_inputs": len(files) - 1, "lean_modules": 34,
        "paper_files_included": False, "lean_rebuilt_from_extraction": fresh is not None,
        "audit_count": fresh["audit_count"] if fresh else None,
        "external_dependency_cache_reused": dependency_cache is not None,
        "network_cold_mathlib_rebuild_claimed": False,
    }))
    print(f"PASS Lean-only ZIP: {len(files)} members; SHA-256 {archive_sha}", flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path, default=ROOT / "output/releases/Paper_VII_v3.0_Lean_Companion.zip")
    parser.add_argument("--lake")
    parser.add_argument("--dependency-cache", type=Path)
    args = parser.parse_args()
    require(not args.dependency_cache or args.lake, "--dependency-cache requires --lake")
    package(args.output, lake=args.lake, dependency_cache=args.dependency_cache)


if __name__ == "__main__":
    try:
        main()
    except (OSError, ValueError, KeyError, subprocess.CalledProcessError, zipfile.BadZipFile) as error:
        print(f"FAIL Paper VII source package: {error}", file=sys.stderr)
        raise SystemExit(1)

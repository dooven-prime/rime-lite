"""Package the frozen Paper III v3 Lean sources as a separate companion ZIP."""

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
PACKAGE = "experiments/paper3"
COMPANION = f"{PACKAGE}/companion-manifest.v3.json"
PROVENANCE = f"{PACKAGE}/companion-provenance.v3.json"
TAGGED_MANIFEST = f"{PACKAGE}/source-manifest.v3.json"
TAG = "paper3-v3.0"
COMMIT = "15529e0cd8e848d13dde339bd7bfd032eba37e4d"
TAG_OBJECT = "d63d678042db69e4c99ae7564a4d2d237ae921b8"
PDF = "papers/paper3/paper3_v3_arxiv.pdf"
PDF_SHA256 = "02bc83bf0b44b0d726cf70c6a5140bf64a4ab524320801f22482b435b3e8e726"
CANDIDATE_SHA256 = "3d269b9da449b387142200374ab6e01002151b7431e1f2d5c7b3227d1c36d53b"
DEPOSITED_LICENSE_SHA256 = "bf51b916c70077be75f09c4d3a3ff43be88d37f318d28d10e5bb25890c1cc58b"
ARCHIVE_DATE = (2026, 12, 22, 0, 0, 0)
GIT_ONLY_FILES = (
    TAGGED_MANIFEST,
    f"{PACKAGE}/validation/validate_sources_v3.py",
    f"{PACKAGE}/validation/replay_v3_lean.py",
)
TAGGED_FILES = (
    f"{PACKAGE}/.gitattributes",
    f"{PACKAGE}/FORMALIZATION_MAP.v3.md",
    f"{PACKAGE}/lean/Paper2.lean",
    f"{PACKAGE}/lean/Paper2/CommutatorSupport.lean",
    f"{PACKAGE}/lean/Paper2/DirectGraph.lean",
    f"{PACKAGE}/lean/Paper2/Hermitian.lean",
    f"{PACKAGE}/lean/Paper2/Interface.lean",
    f"{PACKAGE}/lean/Paper2/Joint.lean",
    f"{PACKAGE}/lean/Paper2/Projectors.lean",
    f"{PACKAGE}/lean/Paper3.lean",
    f"{PACKAGE}/lean/Paper3/Abstract.lean",
    f"{PACKAGE}/lean/Paper3/DisjointPairCensus.lean",
    f"{PACKAGE}/lean/Paper3/LinearMapKernel.lean",
    f"{PACKAGE}/lean/Paper3/RubikObstructions.lean",
    f"{PACKAGE}/lean/Paper3AxiomAudit.lean",
    f"{PACKAGE}/lean/RubikSpectralCert.lean",
    f"{PACKAGE}/lean/RubikSpectralCert/Blocks.lean",
    f"{PACKAGE}/lean/RubikSpectralCert/Certificates.lean",
    f"{PACKAGE}/lean/RubikSpectralCert/Commutant.lean",
    f"{PACKAGE}/lean/RubikSpectralCert/CommutantBase.lean",
    f"{PACKAGE}/lean/RubikSpectralCert/CommutantData.lean",
    f"{PACKAGE}/lean/RubikSpectralCert/CoreSpectra.lean",
    f"{PACKAGE}/lean/RubikSpectralCert/DiagLemma.lean",
    f"{PACKAGE}/lean/RubikSpectralCert/EOEigenvector.lean",
    f"{PACKAGE}/lean/RubikSpectralCert/EOGroupWalk.lean",
    f"{PACKAGE}/lean/RubikSpectralCert/Full.lean",
    f"{PACKAGE}/lean/RubikSpectralCert/MatrixCoefficientWalk.lean",
    f"{PACKAGE}/lean/RubikSpectralCert/Moves.lean",
    f"{PACKAGE}/lean/RubikSpectralCert/Paper1Interface.lean",
    f"{PACKAGE}/lean/RubikSpectralCert/RepoData.lean",
    f"{PACKAGE}/lean/RubikSpectralCert/RightWalkSpectrum.lean",
    f"{PACKAGE}/lean/lake-manifest.json",
    f"{PACKAGE}/lean/lakefile.toml",
    f"{PACKAGE}/lean/lean-toolchain",
)
LOCAL_FILES = {
    "README.md": "tools/release/paper3_v3/ARCHIVE_README.md",
    f"{PACKAGE}/validation/replay_companion_v3.py": "tools/release/paper3_v3/replay_companion_v3.py",
}


def require(condition, message):
    if not condition:
        raise ValueError(message)


def sha(data):
    return hashlib.sha256(data).hexdigest()


def encoded(value):
    return (json.dumps(value, indent=2, ensure_ascii=True) + "\n").encode("utf-8")


def git(*args):
    return subprocess.check_output(["git", *args], cwd=ROOT)


def frozen(path):
    return git("show", f"refs/tags/{TAG}:{path}")


def safe_path(name):
    path = PurePosixPath(name)
    require(bool(path.parts) and not path.is_absolute() and ".." not in path.parts
            and "\\" not in name and ":" not in name, f"unsafe archive path: {name}")


def source_map():
    mapping = {name: ("tag", name) for name in TAGGED_FILES}
    mapping.update({name: ("local", source) for name, source in LOCAL_FILES.items()})
    mapping["LICENSE"] = ("deposited-license", "LICENSE")
    return dict(sorted(mapping.items()))


def payload(kind, source):
    if kind == "tag":
        return frozen(source)
    if kind == "generated":
        return source
    if kind == "deposited-license":
        require(source == "LICENSE", "unexpected deposited license source")
        # Preserve the deposited CRLF bytes without consulting checkout conversion.
        data = frozen(source).replace(b"\r\n", b"\n")
        require(b"\r" not in data, "unexpected bare carriage return in tagged license")
        data = data.replace(b"\n", b"\r\n")
        require(sha(data) == DEPOSITED_LICENSE_SHA256, "deposited license bytes differ")
        return data
    return (ROOT / source).read_bytes()


def public_text(data, name):
    if name.endswith(".py"):
        return
    text = data.decode("utf-8")
    require("E:\\Downloads" not in text and "E:/Downloads" not in text
            and "E:\\Documents" not in text and "E:/Documents" not in text
            and "PycharmProjects" not in text,
            f"local filesystem path in archive member: {name}")


def check_tag():
    require(git("cat-file", "-t", f"refs/tags/{TAG}").strip() == b"tag", "release tag is not annotated")
    require(git("rev-parse", f"refs/tags/{TAG}").decode().strip() == TAG_OBJECT,
            "annotated release tag object differs")
    require(git("rev-parse", f"refs/tags/{TAG}^{{commit}}").decode().strip() == COMMIT,
            "release tag does not resolve to the accepted Paper III content")
    require(sha(frozen(PDF)) == PDF_SHA256, "tagged reader PDF differs from the published deposit")
    candidate_bytes = frozen(f"{PACKAGE}/candidate-manifest.v3.json")
    require(sha(candidate_bytes) == CANDIDATE_SHA256, "tagged candidate manifest differs")
    candidate = json.loads(candidate_bytes)
    require(candidate["publication_package"] == {"kind": "PDF_ONLY", "pdf": PDF, "lean_archive": False},
            "tagged candidate is not the published PDF-only package")
    for name in TAGGED_FILES + GIT_ONLY_FILES:
        require(sha(frozen(name)) == candidate["files"][name], f"tagged candidate binding differs: {name}")
    lean = [name for name in TAGGED_FILES if name.endswith(".lean")]
    require(len(lean) == 29, "tagged Lean inventory differs")
    origin = json.loads(frozen(TAGGED_MANIFEST))
    for upstream in origin["upstream"].values():
        require(git("rev-parse", f"refs/tags/{upstream['tag']}^{{commit}}").decode().strip()
                == upstream["commit"], "upstream release tag differs")
        for name, record in upstream["files"].items():
            require(name in TAGGED_FILES and sha(frozen(name)) == record["sha256"]
                    and sha(git("show", f"{upstream['commit']}:{record['path']}")) == record["sha256"],
                    f"upstream proof identity differs: {name}")


def build_provenance():
    origin = json.loads(frozen(TAGGED_MANIFEST))
    lean_files = {name: sha(frozen(name)) for name in TAGGED_FILES if name.startswith(f"{PACKAGE}/lean/")}
    targets = origin["lean"]["audit_targets"]
    require(len(lean_files) == 32 and sum(name.endswith(".lean") for name in lean_files) == 29,
            "companion Lean inventory differs")
    require(len(targets) == len(set(targets)) == 63, "tagged audit inventory differs")
    provenance = {
        "schema": "rime.paper3.lean-companion-provenance.v3",
        "paper_id": "PAPER3",
        "paper_version": "3.0",
        "status": "SOURCE_COMPANION_CANDIDATE",
        "publication_identity": None,
        "source_tag": TAG,
        "source_tag_object": TAG_OBJECT,
        "source_commit": COMMIT,
        "tagged_git_manifest": {
            "path": TAGGED_MANIFEST,
            "sha256": sha(frozen(TAGGED_MANIFEST)),
            "included": False,
            "note": "The tagged Git manifest remains the repository preparation record. It is omitted from this Lean archive.",
        },
        "archive_origin": {
            "filename": origin["archive_origin"]["filename"],
            "sha256": origin["archive_origin"]["sha256"],
            "members": origin["archive_origin"]["members"],
            "regular_files": origin["archive_origin"]["regular_files"],
            "availability": "Author-supplied provenance input; not required to reproduce the included Lean sources.",
        },
        "upstream": {
            "paper1_v3": origin["upstream"]["paper1_v3"],
            "paper2_v3": origin["upstream"]["paper2_v3"],
        },
        "lean": {
            "toolchain": origin["lean"]["toolchain"],
            "mathlib_revision": origin["lean"]["mathlib_revision"],
            "local_module_count": 29,
            "vendor_module_count": 23,
            "paper_owned_module_count": 6,
            "files": lean_files,
            "audit_targets": targets,
        },
        "boundary": [
            "This companion provenance binds the Lean archive only.",
            "Paper sources, numerical controls, and the tagged Git preparation manifest remain outside this archive.",
            "Historical intake and candidate status strings at the source tag are not current build results.",
            "Fresh extraction receipts and logs remain separate from the source ZIP.",
        ],
    }
    encoded_provenance = encoded(provenance)
    public_text(encoded_provenance, PROVENANCE)
    require("path" not in provenance["archive_origin"], "companion archive origin still records a local path")
    return encoded_provenance


def build_manifest(sources):
    files = {}
    for name, (kind, source) in sources.items():
        files[name] = sha(payload(kind, source))
    return {
        "schema": "rime.paper3.lean-companion.v3",
        "paper_version": "3.0",
        "status": "SOURCE_COMPANION_CANDIDATE",
        "publication_identity": None,
        "source_tag": TAG,
        "source_commit": COMMIT,
        "formalization_entrypoint": f"{PACKAGE}/FORMALIZATION_MAP.v3.md",
        "provenance_entrypoint": PROVENANCE,
        "separate_paper": {
            "pdf_name": Path(PDF).name,
            "pdf_sha256": PDF_SHA256,
            "doi": "10.5281/zenodo.25516456",
            "included": False,
        },
        "runtime_exceptions": [
            "output/",
            f"{PACKAGE}/lean/.lake/",
            "__pycache__/",
            ".pytest_cache/",
        ],
        "files": files,
    }


def write_member(archive, name, data):
    public_text(data, name)
    info = zipfile.ZipInfo(name, ARCHIVE_DATE)
    info.create_system = 3
    info.compress_type = zipfile.ZIP_DEFLATED
    info.external_attr = 0o100644 << 16
    archive.writestr(info, data, compresslevel=9)


def write_zip(output, sources, manifest_bytes):
    with zipfile.ZipFile(output, "w", zipfile.ZIP_DEFLATED, compresslevel=9) as archive:
        for name, (kind, source) in sorted(sources.items()):
            write_member(archive, name, payload(kind, source))
        write_member(archive, COMPANION, manifest_bytes)


def verify_extraction(root, manifest):
    require(json.loads((root / COMPANION).read_bytes()) == manifest, "extracted companion manifest differs")
    actual = set()
    for parent, dirs, names in os.walk(root, followlinks=False):
        dirs[:] = [name for name in dirs if name not in {".lake", "__pycache__", ".pytest_cache", "output"}]
        for name in names:
            relative = (Path(parent) / name).relative_to(root).as_posix()
            if not relative.startswith("output/"):
                actual.add(relative)
    require(actual == set(manifest["files"]) | {COMPANION}, "extracted file-set differs")
    for name, expected in manifest["files"].items():
        safe_path(name)
        require(not name.startswith("papers/") and PurePosixPath(name).suffix.lower() not in
                {".pdf", ".olean", ".ilean"}, f"paper/cache file in Lean archive: {name}")
        data = (root / name).read_bytes()
        require(sha(data) == expected, f"extracted digest drift: {name}")
        public_text(data, name)
    require(sum(name.endswith(".lean") for name in actual) == 29, "extracted Lean inventory differs")
    require(TAGGED_MANIFEST not in actual and PROVENANCE in actual, "companion provenance inventory differs")
    provenance = json.loads((root / PROVENANCE).read_bytes())
    require(provenance["schema"] == "rime.paper3.lean-companion-provenance.v3"
            and provenance["tagged_git_manifest"]["included"] is False
            and "path" not in provenance["archive_origin"]
            and len(provenance["lean"]["audit_targets"]) == 63,
            "extracted companion provenance differs")


def package(output, lake=None, dependency_cache=None):
    output = output.resolve()
    require(output.is_relative_to(ROOT / "output"), "archive output must remain under output/")
    output.parent.mkdir(parents=True, exist_ok=True)
    for suffix in (".extraction.json", ".lean.run.json", ".zip.sha256"):
        output.with_suffix(suffix).unlink(missing_ok=True)
    check_tag()
    sources = source_map()
    provenance_bytes = build_provenance()
    sources[PROVENANCE] = ("generated", provenance_bytes)
    sources = dict(sorted(sources.items()))
    manifest = build_manifest(sources)
    manifest_bytes = encoded(manifest)
    write_zip(output, sources, manifest_bytes)
    archive_sha = sha(output.read_bytes())
    fresh = None
    with TemporaryDirectory(prefix="paper3-v3-extraction-", dir=output.parent) as temp:
        root = Path(temp).resolve()
        with zipfile.ZipFile(output) as archive:
            names = archive.namelist()
            require(sorted(names) == sorted(set(sources) | {COMPANION}), "ZIP member-set differs")
            require(len(names) == len(set(names)), "duplicate ZIP member")
            for name in names:
                safe_path(name)
            archive.extractall(root)
        verify_extraction(root, manifest)
        subprocess.run([sys.executable, "-O", "-B",
                        f"{PACKAGE}/validation/replay_companion_v3.py", "--verify-only"],
                       cwd=root, check=True)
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
                runtime = root / "output/paper3-v3/lean-replay.run.json"
                env = os.environ.copy()
                env.setdefault("LEAN_NUM_THREADS", "1")
                try:
                    with output.with_suffix(".lean-replay.log").open("w", encoding="utf-8") as log:
                        subprocess.run([sys.executable, "-O", "-B",
                                        f"{PACKAGE}/validation/replay_companion_v3.py", "--lake", lake],
                                       cwd=root, env=env, stdout=log, stderr=subprocess.STDOUT, check=True)
                    fresh = json.loads(runtime.read_bytes())
                    require(fresh["status"] == "PASS_STRICT_PAPER3_V3_COMPANION_REPLAY"
                            and fresh["audit_count"] == 63 and fresh["warning_count"] == 0,
                            "independent proof replay is incomplete")
                finally:
                    for suffix in (".build.log", ".audit.log"):
                        source = runtime.with_suffix(suffix)
                        if source.exists():
                            output.with_suffix(f".lean-replay{suffix}").write_bytes(source.read_bytes())
            verify_extraction(root, manifest)
            subprocess.run([sys.executable, "-O", "-B",
                            f"{PACKAGE}/validation/replay_companion_v3.py", "--verify-only"],
                           cwd=root, check=True)
            if fresh is not None:
                output.with_suffix(".lean.run.json").write_bytes(encoded(fresh))
        finally:
            if link is not None and (link.is_symlink() or link.is_junction()):
                require(link.parent.parent.parent.parent.parent == root, "unexpected temporary link path")
                if os.name == "nt":
                    os.rmdir(link)
                else:
                    link.unlink()
    require(sha(output.read_bytes()) == archive_sha, "archive changed during extraction replay")
    output.with_suffix(".zip.sha256").write_text(f"{archive_sha}  {output.name}\n", encoding="ascii", newline="\n")
    output.with_suffix(".extraction.json").write_bytes(encoded({
        "status": "PASS_PAPER3_V3_SOURCE_EXTRACTION",
        "archive_sha256": archive_sha,
        "manifest_sha256": sha(manifest_bytes),
        "members": len(sources) + 1,
        "companion_provenance": PROVENANCE,
        "lean_source_files": 29,
        "paper_files_included": False,
        "lean_rebuilt_from_extraction": fresh is not None,
        "audit_count": fresh["audit_count"] if fresh else None,
        "source_tag": TAG,
        "source_commit": COMMIT,
        "publication_identity": None,
    }))
    print(f"PASS separate Lean source ZIP: {len(sources) + 1} members; SHA-256 {archive_sha}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path,
                        default=ROOT / "output/releases/Paper_III_v3.0_Lean_Companion.zip")
    parser.add_argument("--lake")
    parser.add_argument("--dependency-cache", type=Path)
    args = parser.parse_args()
    require(not args.dependency_cache or args.lake, "--dependency-cache requires --lake")
    package(args.output, args.lake, args.dependency_cache)


if __name__ == "__main__":
    try:
        main()
    except (OSError, ValueError, KeyError, subprocess.CalledProcessError, zipfile.BadZipFile) as error:
        print(f"FAIL Paper III v3 companion package: {error}", file=sys.stderr)
        raise SystemExit(1)

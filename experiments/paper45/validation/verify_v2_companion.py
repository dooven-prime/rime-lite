"""Verify the exact, PDF-free XLV v2 source archive from its extracted root."""

from __future__ import annotations

import hashlib
import json
import os
from pathlib import Path, PurePosixPath
import re

import replay_v2_lean as replay


ROOT = Path(__file__).resolve().parents[3]
PACKAGE = "experiments/paper45"
MANIFEST = f"{PACKAGE}/companion-manifest.v2.json"
ENTRY = f"{PACKAGE}/FORMALIZATION_MAP.v2.md"
INHERITED = f"{PACKAGE}/controls"
CONTROL_PROVENANCE = f"{PACKAGE}/control-provenance.v2.json"
CONTROL_ORIGIN = "experiments/fusion_log_compression/controls"
CONTROL_ROWS = (
    ("controls/core.py", "core.py", "4a8cf76855ff979562bb75cdf688ec4ff9a8c7b35393f0f5f1b888f1563ab39f"),
    ("controls/fusion_log_arbitrary_start_control.py", "fusion_log_arbitrary_start_control.py",
     "dce332ea8efded11db25ffc0819334fcfcd130dbd7e6477b0f8f49cb73d27e25"),
    ("controls/audit_math.py", "audit_math.py", "e086893f12021141f63d66ecac1025b038f4e56772645e9d9c0a959b5b7eae1d"),
    ("results/arbitrary-start.v1.json", "results/arbitrary-start.c2.json",
     "fb95827060753898bfb2a89c65dfb6a78a86c1d1db6018f409af0de3a5da41fa"),
    ("results/mathematical-controls.v1.json", "results/mathematical-controls.c2.json",
     "38aa008a2bed54d819075d07d91129fa5363d3ec87548e4f16886c0db6dfb7ca"),
)
INHERITED_HASHES = {f"{PACKAGE}/{local}": digest for local, _, digest in CONTROL_ROWS}
INHERITED_FILES = set(INHERITED_HASHES)
RUNTIME_EXCEPTIONS = ["output/", f"{PACKAGE}/lean/.lake/", "__pycache__/", ".pytest_cache/"]


def require(condition, message):
    if not condition:
        raise ValueError(message)


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def read_json(path):
    return json.loads(path.read_text(encoding="utf-8"))


def make_control_provenance():
    return {
        "schema": "rime.paper45.control-provenance.v2",
        "source_tag": "paper45-v1.0", "source_commit": "4d9aaa31a9062c627d7655e3f2085215fe0a3434",
        "byte_identical": True,
        "files": [{"path": f"{PACKAGE}/{local}", "source_path": f"{CONTROL_ORIGIN}/{original}",
                   "source_sha256": digest, "sha256": digest} for local, original, digest in CONTROL_ROWS],
    }


def source_map(root=ROOT):
    root = Path(root)
    paths = set(INHERITED_FILES)
    paths.update(f"{PACKAGE}/{name}" for name in (
        ".gitattributes", "FORMALIZATION_MAP.v2.md", "RELEASE_NOTES.v2.md",
        "claim-map.v2.json", "source-provenance.v2.json", "control-provenance.v2.json",
        "controls/joint_radius_control.py", "results/finite-controls.v2.json",
        "results/lean-replay.v2.json",
        "validation/replay_v2_controls.py", "validation/replay_v2_lean.py",
        "validation/verify_v2_companion.py",
        "lean/lakefile.toml", "lean/lake-manifest.json", "lean/lean-toolchain",
    ))
    paths.update(path.relative_to(root).as_posix() for path in (root / PACKAGE / "lean").rglob("*.lean")
                 if ".lake" not in path.relative_to(root / PACKAGE / "lean").parts)
    sources = {path: path for path in sorted(paths)}
    sources["LICENSE"] = f"{PACKAGE}/archive/LICENSE"
    sources["README.md"] = f"{PACKAGE}/archive/README.md"
    return dict(sorted(sources.items()))


def make_manifest(root=ROOT):
    root = Path(root)
    for path, digest in INHERITED_HASHES.items():
        require(sha(root / path) == digest, f"historical v1 control digest drift: {path}")
    require(read_json(root / CONTROL_PROVENANCE) == make_control_provenance(), "control provenance differs")
    return {
        "schema": "rime.paper45.source-companion.v2", "paper_version": "2.0",
        "status": "SOURCE_COMPANION_CANDIDATE", "publication_identity": None,
        "formalization_entrypoint": ENTRY,
        "paper_pdf_separately_archived": True,
        "reader_pdf": {"name": "paper45_v2_arxiv.pdf",
                       "sha256": sha(root / "papers/paper45/paper45_v2_arxiv.pdf"),
                       "included_in_archive": False},
        "paper_sources": {"included_in_archive": False,
                          "manuscript_sha256": sha(root / "papers/paper45/Paper XLV.md"),
                          "bibliography_sha256": sha(root / "papers/paper45/references-v2.bib")},
        "inherited_control_owner": {"tag": "paper45-v1.0",
                                    "commit": "4d9aaa31a9062c627d7655e3f2085215fe0a3434",
                                    "provenance": CONTROL_PROVENANCE,
                                    "local_paths": sorted(INHERITED_FILES)},
        "runtime_exceptions": RUNTIME_EXCEPTIONS,
        "files": {target: sha(root / source) for target, source in source_map(root).items()},
    }


def inventory(root):
    files = set()
    for parent, dirs, names in os.walk(root, followlinks=False):
        kept = []
        for name in dirs:
            path = Path(parent) / name
            relative = path.relative_to(root).as_posix()
            if relative in {"output", f"{PACKAGE}/lean/.lake"} or name in {"__pycache__", ".pytest_cache"}:
                continue
            require(not path.is_symlink() and not path.is_junction(), f"unexpected directory link: {relative}")
            kept.append(name)
        dirs[:] = kept
        for name in names:
            path = Path(parent) / name
            require(not path.is_symlink(), f"unexpected file link: {path}")
            files.add(path.relative_to(root).as_posix())
    return files


def verify(root=ROOT):
    root = Path(root).resolve()
    manifest = read_json(root / MANIFEST)
    require(manifest["schema"] == "rime.paper45.source-companion.v2" and manifest["paper_version"] == "2.0",
            "wrong source companion identity")
    require(manifest["status"] == "SOURCE_COMPANION_CANDIDATE" and manifest["publication_identity"] is None,
            "source candidate must not claim publication")
    require(manifest["formalization_entrypoint"] == ENTRY and ENTRY in manifest["files"],
            "v2 formalization entry point is missing")
    require(manifest["paper_pdf_separately_archived"] is True and
            manifest["reader_pdf"]["included_in_archive"] is False, "PDF must remain a separate deliverable")
    require(manifest["paper_sources"]["included_in_archive"] is False, "paper sources must remain separate")
    require(manifest["runtime_exceptions"] == RUNTIME_EXCEPTIONS, "undeclared runtime exception policy")
    expected = manifest["files"]
    require(inventory(root) == set(expected) | {MANIFEST}, "extracted file-set differs from the manifest")
    for relative, digest in expected.items():
        path = PurePosixPath(relative)
        require(not path.is_absolute() and ".." not in path.parts and "\\" not in relative,
                f"unsafe source path: {relative}")
        require(relative in {"LICENSE", "README.md"} or relative.startswith(PACKAGE + "/"),
                f"file lies outside the standalone companion: {relative}")
        require(path.suffix.lower() not in {".pdf", ".olean", ".ilean"} and ".lake" not in path.parts,
                f"archive contains a forbidden publication or cache file: {relative}")
        require(sha(root / relative) == digest, f"source companion digest drift: {relative}")
    require(all(expected.get(path) == digest for path, digest in INHERITED_HASHES.items()),
            "historical controls differ from their original owner")
    require(read_json(root / CONTROL_PROVENANCE) == make_control_provenance(), "control provenance differs")
    receipt = read_json(root / PACKAGE / "results/lean-replay.v2.json")
    input_paths = {path for path in expected if path.startswith(f"{PACKAGE}/lean/") and path.endswith(".lean")}
    input_paths.update(f"{PACKAGE}/{name}" for name in (
        "lean/lakefile.toml", "lean/lake-manifest.json", "lean/lean-toolchain",
        "source-provenance.v2.json", "claim-map.v2.json", "validation/replay_v2_lean.py",
    ))
    require(receipt["inputs"] == {path: expected[path] for path in input_paths},
            "retained Lean inputs differ from the extracted sources")
    require(receipt["status"] == "PASS_STRICT_XLV_V2_LEAN" and receipt["warning_count"] == 0
            and receipt["warnings_as_errors"] is True, "retained strict proof replay is incomplete")
    names = []
    for relative in replay.AUDITS:
        names += re.findall(r"^#print axioms (\S+)$",
                            (root / PACKAGE / "lean" / relative).read_text(encoding="utf-8-sig"), re.M)
    rows = receipt["audited_declarations"]
    require([row["declaration"] for row in rows] == names and len(set(names)) == receipt["audit_count"] == 484,
            "incomplete retained axiom audit")
    require(all(set(row["axioms"]) <= replay.ALLOWED for row in rows), "unexpected retained axiom")
    return manifest


if __name__ == "__main__":
    try:
        checked = verify()
        print(f"PASS XLV v2 source companion: {len(checked['files'])} bound files, exact extracted inventory")
    except (OSError, ValueError, KeyError) as error:
        raise SystemExit(f"FAIL XLV v2 source companion: {error}")

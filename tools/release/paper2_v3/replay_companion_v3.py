"""Verify or rebuild the extracted Paper II v3 Lean companion."""

from __future__ import annotations

import argparse
import hashlib
import json
import os
from pathlib import Path, PurePosixPath
import re
import subprocess
import sys


ROOT = Path(__file__).resolve().parents[3]
PACKAGE = "experiments/paper2"
COMPANION = f"{PACKAGE}/companion-manifest.v3.json"
PROVENANCE = f"{PACKAGE}/companion-provenance.v3.json"
TAGGED_MANIFEST = f"{PACKAGE}/source-manifest.v3.json"
LEAN = ROOT / PACKAGE / "lean"
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
TARGETS = ["RubikSpectralCert", "Paper2", "Paper2AxiomAudit"]


def require(condition, message):
    if not condition:
        raise ValueError(message)


def sha(data):
    return hashlib.sha256(data).hexdigest()


def read(name):
    return json.loads((ROOT / name).read_bytes())


def safe_path(name):
    path = PurePosixPath(name)
    require(bool(path.parts) and not path.is_absolute() and ".." not in path.parts
            and "\\" not in name and ":" not in name, f"unsafe archive path: {name}")


def files_under(root):
    result = set()
    for parent, dirs, names in os.walk(root, followlinks=False):
        kept = []
        for name in dirs:
            path = Path(parent) / name
            if name in {".lake", "__pycache__", ".pytest_cache"}:
                continue
            require(not path.is_symlink() and not path.is_junction(), f"linked archive directory: {path}")
            kept.append(name)
        dirs[:] = kept
        for name in names:
            path = Path(parent) / name
            require(not path.is_symlink(), f"linked archive file: {path}")
            result.add(path.relative_to(root).as_posix())
    return result


def verify():
    manifest = read(COMPANION)
    require(manifest["schema"] == "rime.paper2.lean-companion.v3" and manifest["paper_version"] == "3.0"
            and manifest["status"] == "SOURCE_COMPANION_CANDIDATE"
            and manifest["publication_identity"] is None
            and manifest["formalization_entrypoint"] == f"{PACKAGE}/FORMALIZATION_MAP.v3.md"
            and manifest["provenance_entrypoint"] == PROVENANCE,
            "wrong extracted source identity")
    require(manifest["runtime_exceptions"] == ["output/", f"{PACKAGE}/lean/.lake/",
            "__pycache__/", ".pytest_cache/"], "undeclared source runtime exception")
    actual = {name for name in files_under(ROOT) if not name.startswith("output/")}
    require(actual == set(manifest["files"]) | {COMPANION}, "extracted file-set differs")
    for name, expected in manifest["files"].items():
        safe_path(name)
        require(not name.startswith("papers/") and PurePosixPath(name).suffix.lower() not in
                {".pdf", ".olean", ".ilean"}, f"paper/cache file in Lean archive: {name}")
        data = (ROOT / name).read_bytes()
        require(sha(data) == expected, f"extracted digest drift: {name}")
        if not name.endswith(".py"):
            text = data.decode("utf-8")
            require("E:\\Downloads" not in text and "E:/Downloads" not in text
                    and "E:\\Documents" not in text and "E:/Documents" not in text
                    and "PycharmProjects" not in text,
                    f"local filesystem path in archive member: {name}")
    lean_files = [name for name in manifest["files"] if name.startswith(f"{PACKAGE}/lean/") and name.endswith(".lean")]
    require(len(lean_files) == 24, "Lean source inventory differs")
    require(TAGGED_MANIFEST not in manifest["files"] and PROVENANCE in manifest["files"],
            "companion provenance inventory differs")
    provenance = read(PROVENANCE)
    require(provenance["schema"] == "rime.paper2.lean-companion-provenance.v3"
            and provenance["paper_version"] == "3.0"
            and provenance["status"] == "SOURCE_COMPANION_CANDIDATE"
            and provenance["publication_identity"] is None
            and provenance["tagged_git_manifest"]["included"] is False
            and "path" not in provenance["archive_origin"]
            and provenance["lean"]["local_module_count"] == 24
            and len(provenance["lean"]["audit_targets"]) == len(set(provenance["lean"]["audit_targets"])) == 81,
            "extracted companion provenance differs")
    for name, expected in provenance["lean"]["files"].items():
        require(sha((ROOT / name).read_bytes()) == expected, f"provenance Lean digest differs: {name}")
    retained = read(f"{PACKAGE}/results/lean-replay.v3.json")
    require(retained["status"] == "PASS_STRICT_PAPER2_V3_LOCAL_REPLAY" and retained["audit_count"] == 81,
            "retained Lean receipt differs")
    return manifest


def dependencies():
    locked = json.loads((LEAN / "lake-manifest.json").read_bytes())["packages"]
    for item in locked:
        path = LEAN / ".lake/packages" / item["name"]
        require(path.is_dir(), f"missing dependency: {item['name']}; install its pinned cache first")
        actual = subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=path, text=True).strip()
        require(actual == item["rev"], f"dependency revision differs: {item['name']}")
        dirty = subprocess.check_output(["git", "status", "--porcelain"], cwd=path, text=True).strip()
        require(not dirty, f"dependency source checkout is not clean: {item['name']}")
    return locked


def audit_records(output, expected):
    records = re.findall(
        r"'([^']+)' (?:depends on axioms:\s*\[([^]]*)\]|does not depend on any axioms)", output)
    require([name for name, _ in records] == expected and len(set(expected)) == 81,
            "audit must cover exactly the 81 declared targets in order")
    result = []
    for name, text in records:
        axioms = sorted(item.strip() for item in text.split(",") if item.strip())
        require(set(axioms) <= ALLOWED, f"unexpected axiom in {name}: {axioms}")
        result.append({"declaration": name, "axioms": axioms})
    return result


def run(command, destination):
    result = subprocess.run(command, cwd=LEAN, text=True, encoding="utf-8",
                            errors="replace", capture_output=True)
    output = result.stdout + result.stderr
    destination.write_text(output, encoding="utf-8", newline="\n")
    require(result.returncode == 0, f"Lean command failed; see {destination}")
    require(not re.search(r"(?im)^warning:|^error:", output), f"Lean diagnostics not clean; see {destination}")
    return output


def replay(lake):
    verify()
    destination = (ROOT / "output/paper2-v3/lean-replay.run.json").resolve()
    require(destination.is_relative_to(ROOT / "output"), "runtime receipts must remain under root output/")
    destination.parent.mkdir(parents=True, exist_ok=True)
    destination.unlink(missing_ok=True)
    origin = read(PROVENANCE)
    pinned = dependencies()
    cached = (LEAN / ".lake/build").exists()
    version = subprocess.check_output([lake, "env", "lean", "--version"], cwd=LEAN,
                                      text=True, encoding="utf-8", errors="replace").strip()
    require("version 4.33.0," in version and
            "commit d8b18978322de05a8f3dba51ef03cf5461676c17," in version,
            f"unexpected compiler: {version}")
    print("Rebuilding Paper II companion sources with warnings as errors", flush=True)
    run([lake, "--no-cache", "--wfail", "build", *TARGETS], destination.with_suffix(".build.log"))
    output = run([lake, "env", "lean", "-DwarningAsError=true", "Paper2AxiomAudit.lean"],
                 destination.with_suffix(".audit.log"))
    audited = audit_records(output, origin["lean"]["audit_targets"])
    verify()
    require(dependencies() == pinned, "proof inputs changed during replay")
    receipt = {
        "status": "PASS_STRICT_PAPER2_V3_COMPANION_REPLAY", "publication_identity": None,
        "lean_version": version, "external_dependencies": pinned,
        "audit_count": len(audited), "audited_declarations": audited,
        "warnings_as_errors": True, "warning_count": 0, "build_targets": TARGETS,
        "build_log_sha256": sha(destination.with_suffix(".build.log").read_bytes()),
        "audit_log_sha256": sha(destination.with_suffix(".audit.log").read_bytes()),
        "local_build_cache_present_at_start": cached,
        "runtime_receipt_separate_from_retained_evidence": True,
        "network_cold_mathlib_build_claimed": False,
        "scope": "Extracted Paper II Lean companion; 81-target kernel audit, not paper or DOI acceptance.",
    }
    destination.write_text(json.dumps(receipt, indent=2) + "\n", encoding="utf-8", newline="\n")
    print(f"PASS Paper II v3 companion: strict build and {len(audited)} axiom audits")
    return receipt


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--verify-only", action="store_true")
    parser.add_argument("--lake", default=os.environ.get("RIME_LAKE_EXE", "lake"))
    args = parser.parse_args()
    if args.verify_only:
        checked = verify()
        print(f"PASS separate Lean source: {len(checked['files'])} exact inputs")
    else:
        replay(args.lake)


if __name__ == "__main__":
    try:
        main()
    except (OSError, ValueError, KeyError, subprocess.CalledProcessError) as error:
        print(f"FAIL Paper II v3 companion: {error}", file=sys.stderr)
        raise SystemExit(1)

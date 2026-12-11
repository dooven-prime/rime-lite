"""Create and independently verify the PDF-free XLV v2 source companion."""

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

from validate_v2_candidate import ROOT, validate
from verify_v2_companion import MANIFEST, PACKAGE, require, sha, source_map, verify


def unpack(archive_path, target, members):
    with zipfile.ZipFile(archive_path) as archive:
        names = archive.namelist()
        require(sorted(names) == members and len(set(names)) == len(names), "archive member-set differs")
        for member in archive.infolist():
            path = PurePosixPath(member.filename)
            require(not path.is_absolute() and ".." not in path.parts and "\\" not in member.filename
                    and not member.is_dir() and (member.external_attr >> 16) & 0o170000 == 0o100000,
                    f"unsafe archive member: {member.filename}")
        archive.extractall(target)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path, default=ROOT / "output/releases/Paper_XLV_v2.0_Companion.zip")
    parser.add_argument("--lake", help="also build and audit from the independent extraction")
    parser.add_argument("--dependency-cache", type=Path, help="optional external .lake/packages directory")
    args = parser.parse_args()
    if args.dependency_cache and not args.lake:
        parser.error("--dependency-cache requires --lake")
    validate(ROOT)
    output = args.output.resolve()
    require(not output.is_relative_to(ROOT) or output.is_relative_to(ROOT / "output"),
            "repository-local archives must stay under output/")
    output.parent.mkdir(parents=True, exist_ok=True)
    acceptance = output.with_suffix(".extraction.json")
    acceptance.unlink(missing_ok=True)
    sources = source_map(ROOT)
    sources[MANIFEST] = MANIFEST
    members = sorted(sources)
    frozen_manifest_bytes = (ROOT / MANIFEST).read_bytes()
    frozen_manifest = json.loads(frozen_manifest_bytes)
    frozen_manifest_sha = hashlib.sha256(frozen_manifest_bytes).hexdigest()
    with zipfile.ZipFile(output, "w", compression=zipfile.ZIP_DEFLATED, compresslevel=9) as archive:
        for relative in members:
            info = zipfile.ZipInfo(relative, (2026, 12, 11, 0, 0, 0))
            info.compress_type = zipfile.ZIP_DEFLATED
            info.create_system = 3
            info.external_attr = 0o100644 << 16
            payload = (ROOT / sources[relative]).read_bytes()
            expected = frozen_manifest_sha if relative == MANIFEST else frozen_manifest["files"][relative]
            require(hashlib.sha256(payload).hexdigest() == expected, f"source changed during packaging: {relative}")
            archive.writestr(info, payload, compresslevel=9)
    archive_sha = sha(output)
    independent_lean = None
    with TemporaryDirectory(prefix="paper45-v2-extraction-", dir=output.parent) as directory:
        extracted = Path(directory).resolve()
        require(extracted.is_relative_to(output.parent), "extraction escaped its output directory")
        unpack(output, extracted, members)
        require(verify(extracted) == frozen_manifest, "extracted manifest differs from the packaged snapshot")
        for command in (
            [sys.executable, "-O", "-B", f"{PACKAGE}/validation/verify_v2_companion.py"],
            [sys.executable, "-O", "-B", f"{PACKAGE}/validation/replay_v2_controls.py"],
        ):
            subprocess.run(command, cwd=extracted, check=True)
        link = None
        try:
            if args.lake:
                if args.dependency_cache:
                    cache = args.dependency_cache.resolve(strict=True)
                    require(cache.is_dir(), "dependency cache must be a packages directory")
                    link = extracted / PACKAGE / "lean/.lake/packages"
                    link.parent.mkdir(parents=True, exist_ok=True)
                    if os.name == "nt":
                        subprocess.run(["cmd", "/c", "mklink", "/J", str(link), str(cache)], check=True,
                                       stdout=subprocess.PIPE, stderr=subprocess.PIPE)
                    else:
                        link.symlink_to(cache, target_is_directory=True)
                runtime = extracted / "output/paper45-v2/lean-replay.run.json"
                command = [sys.executable, "-O", "-B", f"{PACKAGE}/validation/replay_v2_lean.py",
                           "--lake", args.lake, "--receipt", str(runtime)]
                print("Rebuilding the independently extracted Lean sources", flush=True)
                log = output.with_suffix(".lean-replay.log")
                with log.open("w", encoding="utf-8") as stream:
                    subprocess.run(command, cwd=extracted, stdout=stream, stderr=subprocess.STDOUT, check=True)
                independent_lean = json.loads(runtime.read_text(encoding="utf-8"))
                require(independent_lean["status"] == "PASS_STRICT_XLV_V2_LEAN" and
                        independent_lean["audit_count"] == 484 and independent_lean["warning_count"] == 0,
                        "extracted Lean replay was incomplete")
                require(independent_lean["inputs"] == json.loads(
                    (extracted / PACKAGE / "results/lean-replay.v2.json").read_text(encoding="utf-8"))["inputs"],
                    "extracted replay changed proof inputs")
            require(verify(extracted) == frozen_manifest, "extracted snapshot changed during replay")
        finally:
            if link is not None and (link.is_symlink() or link.is_junction()):
                if os.name == "nt":
                    os.rmdir(link)
                else:
                    link.unlink()
    digest = sha(output)
    require(digest == archive_sha, "source ZIP changed during independent replay")
    output.with_suffix(".zip.sha256").write_text(f"{digest}  {output.name}\n", encoding="ascii", newline="\n")
    receipt = {
        "status": "PASS_XLV_V2_SOURCE_EXTRACTION", "paper_version": "2.0", "publication_identity": None,
        "archive": output.name, "archive_sha256": digest, "archive_members": len(members),
        "manifest_sha256": frozen_manifest_sha, "formalization_entrypoint": f"{PACKAGE}/FORMALIZATION_MAP.v2.md",
        "pdf_included": False, "exact_inventory_checked_before_and_after_replay": True,
        "finite_controls_recomputed": True, "lean_rebuilt_from_extraction": independent_lean is not None,
        "retained_lean_inputs_verified": True, "retained_audit_count": 484,
    }
    if independent_lean is not None:
        receipt["independent_lean"] = {name: independent_lean[name] for name in (
            "status", "lean_version", "audit_count", "warning_count", "warnings_as_errors",
        )}
        receipt["cache_boundary"] = "external dependencies only; extracted project sources rebuilt"
    acceptance.write_text(json.dumps(receipt, indent=2) + "\n", encoding="utf-8", newline="\n")
    print(f"PASS XLV v2 source extraction: {len(members)} members, SHA-256 {digest}")
    print(output)


if __name__ == "__main__":
    try:
        main()
    except (OSError, ValueError, KeyError, subprocess.CalledProcessError) as error:
        raise SystemExit(f"FAIL XLV v2 source package: {error}")

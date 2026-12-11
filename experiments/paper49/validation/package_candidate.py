"""Create and independently extract the exact XLIX candidate source package."""

from __future__ import annotations

import argparse
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory
import zipfile

from validate_candidate import MANIFEST, ROOT, verify


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path,
                        default=ROOT / "output/releases/Paper_XLIX_v1.0_candidate_source.zip")
    parser.add_argument("--lake", help="also rebuild Lean from the independent extraction")
    parser.add_argument("--dependency-cache", type=Path,
                        help="optional external .lake/packages directory; revisions are checked by the replay")
    args = parser.parse_args()
    if args.dependency_cache and not args.lake:
        parser.error("--dependency-cache requires --lake")
    count = verify(ROOT)
    manifest = json.loads((ROOT / MANIFEST).read_text(encoding="utf-8"))
    members = sorted([*manifest["files"], MANIFEST])
    output = args.output.resolve()
    output.parent.mkdir(parents=True, exist_ok=True)
    with zipfile.ZipFile(output, "w", compression=zipfile.ZIP_DEFLATED, compresslevel=9) as archive:
        for relative in members:
            info = zipfile.ZipInfo(relative, (2026, 12, 10, 0, 0, 0))
            info.compress_type = zipfile.ZIP_DEFLATED
            info.create_system = 3
            info.external_attr = 0o100644 << 16
            archive.writestr(info, (ROOT / relative).read_bytes(), compresslevel=9)
    independent_lean = None
    with TemporaryDirectory(prefix="paper49-extraction-", dir=output.parent) as directory:
        extracted = Path(directory)
        if not extracted.resolve().is_relative_to(output.parent):
            raise ValueError("temporary extraction escaped its declared output directory")
        with zipfile.ZipFile(output) as archive:
            if sorted(archive.namelist()) != members or len(set(archive.namelist())) != len(members):
                raise ValueError("archive member-set drift")
            for member in archive.infolist():
                relative = Path(member.filename)
                if relative.is_absolute() or ".." in relative.parts or member.is_dir():
                    raise ValueError(f"unsafe archive member: {member.filename}")
            archive.extractall(extracted)
        if digest(extracted / MANIFEST) != digest(ROOT / MANIFEST):
            raise ValueError("extracted manifest drift")
        if verify(extracted) != count:
            raise ValueError("extracted inventory differs")
        commands = (
            [sys.executable, "-O", "-B", "experiments/paper49/validation/validate_candidate.py"],
            [sys.executable, "-O", "-B", "experiments/paper49/validation/replay_controls.py"],
            [sys.executable, "-B", "-m", "pytest", "-q", "-p", "no:cacheprovider", "experiments/paper49/tests"],
        )
        for command in commands:
            subprocess.run(command, cwd=extracted, check=True)
        if args.lake:
            if args.dependency_cache:
                cache = args.dependency_cache.resolve(strict=True)
                for relative in ("lean", "lean/upstream/paper48"):
                    link = extracted / "experiments/paper49" / relative / ".lake/packages"
                    link.parent.mkdir(parents=True, exist_ok=True)
                    if os.name == "nt":
                        subprocess.run(["cmd", "/c", "mklink", "/J", str(link), str(cache)], check=True)
                    else:
                        link.symlink_to(cache, target_is_directory=True)
            runtime_receipt = extracted / "output/standalone-lean.run.json"
            command = [sys.executable, "-B", "experiments/paper49/validation/replay_lean.py",
                       "--lake", args.lake, "--receipt", str(runtime_receipt)]
            with output.with_suffix(".lean-replay.log").open("w", encoding="utf-8") as log:
                subprocess.run(command, cwd=extracted, stdout=log, stderr=subprocess.STDOUT, check=True)
            independent_lean = json.loads(runtime_receipt.read_text(encoding="utf-8"))
            if (independent_lean["status"] != "PASS_STRICT_LOCAL_LEAN_REPLAY" or
                    independent_lean["audit_count"] != 75):
                raise ValueError("incomplete independent Lean replay")
        verify(extracted)
    sha = digest(output)
    output.with_suffix(".zip.sha256").write_text(f"{sha}  {output.name}\n", encoding="ascii", newline="\n")
    receipt = {"status": "PASS_LOCAL_SOURCE_EXTRACTION", "publication_identity": None,
               "archive": output.name, "archive_sha256": sha,
               "manifest_sha256": digest(ROOT / MANIFEST), "bound_files": count,
               "archive_members": len(members),
               "extracted_checks": ["exact inventory and hashes", "optimized validator", "finite controls", "regression tests"],
               "lean_rebuilt_from_extraction": independent_lean is not None}
    if independent_lean is not None:
        receipt["independent_lean"] = {
            key: independent_lean[key] for key in
            ("status", "lean_version", "generic_audit_count", "actual_audit_count", "audit_count", "cache_boundary")}
    output.with_suffix(".extraction.json").write_text(json.dumps(receipt, indent=2) + "\n",
                                                     encoding="utf-8", newline="\n")
    print(f"PASS XLIX source extraction: {len(members)} members, SHA-256 {sha}")
    print(output)


if __name__ == "__main__":
    main()

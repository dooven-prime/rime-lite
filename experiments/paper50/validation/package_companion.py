"""Package Paper L sources separately from the PDF and check an independent extraction."""

from __future__ import annotations

import argparse
import json
import os
from pathlib import Path, PurePosixPath
import subprocess
import sys
from tempfile import TemporaryDirectory
import zipfile

from validate_candidate import MANIFEST, PACKAGE, PDF, ROOT, digest, reader_only, require, verify


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path, default=ROOT / "output/releases/Paper_L_v1.0_Lean_Companion.zip")
    parser.add_argument("--lake", help="also rebuild all proof sources from the fresh extraction")
    parser.add_argument("--dependency-cache", type=Path, help="optional matching external .lake/packages cache")
    args = parser.parse_args()
    require(not args.dependency_cache or args.lake, "--dependency-cache requires --lake")
    count = verify()
    manifest_sha256 = digest(ROOT / MANIFEST)
    manifest = json.loads((ROOT / MANIFEST).read_bytes())
    members = sorted([name for name in manifest["files"] if not reader_only(name)] + [MANIFEST])
    require(not any(name.startswith("papers/") for name in members), "paper material entered the Lean archive")
    output = args.output.resolve()
    require(output.is_relative_to(ROOT / "output"), "archive output must stay under output/")
    output.parent.mkdir(parents=True, exist_ok=True)
    receipt_path = output.with_suffix(".extraction.json")
    receipt_path.unlink(missing_ok=True)
    with zipfile.ZipFile(output, "w", compression=zipfile.ZIP_DEFLATED, compresslevel=9) as archive:
        for name in members:
            info = zipfile.ZipInfo(name, (2026, 12, 20, 0, 0, 0))
            info.compress_type = zipfile.ZIP_DEFLATED
            info.create_system = 3
            info.external_attr = 0o100644 << 16
            archive.writestr(info, (ROOT / name).read_bytes(), compresslevel=9)
    independent = None
    with TemporaryDirectory(prefix="paper50-extraction-", dir=output.parent) as directory:
        extracted = Path(directory).resolve()
        require(extracted.is_relative_to(output.parent), "temporary extraction escaped output directory")
        with zipfile.ZipFile(output) as archive:
            require(sorted(archive.namelist()) == members and len(set(archive.namelist())) == len(members),
                    "archive member-set drift")
            for row in archive.infolist():
                name = PurePosixPath(row.filename)
                require(not name.is_absolute() and ".." not in name.parts and "\\" not in row.filename
                        and ":" not in row.filename and not row.is_dir(), "unsafe archive path")
            archive.extractall(extracted)
        require(digest(extracted / MANIFEST) == digest(ROOT / MANIFEST), "extracted candidate identity differs")
        require(verify(extracted, companion=True) == count - len(manifest["companion_excludes"]),
                "extracted source inventory differs")
        for command in (
            [sys.executable, "-O", "-B", f"{PACKAGE}/validation/validate_candidate.py", "--source-archive"],
            [sys.executable, "-O", "-B", f"{PACKAGE}/validation/validate_sources.py", "--source-archive", "--replay-controls"],
            [sys.executable, "-O", "-B", "-m", "unittest", "discover", "-s", f"{PACKAGE}/tests", "-v"],
        ):
            subprocess.run(command, cwd=extracted, check=True)
        if args.lake:
            if args.dependency_cache:
                cache = args.dependency_cache.resolve(strict=True)
                for owner in ("lean", "lean/upstream/paper48", "lean/upstream/paper49"):
                    link = extracted / PACKAGE / owner / ".lake/packages"
                    link.parent.mkdir(parents=True, exist_ok=True)
                    if os.name == "nt":
                        result = subprocess.run(["powershell", "-NoProfile", "-Command",
                                                 "New-Item -ItemType Junction -Path $env:RIME_LINK -Target $env:RIME_CACHE | Out-Null"],
                                                env=dict(os.environ, RIME_LINK=str(link), RIME_CACHE=str(cache)),
                                                check=False, capture_output=True, text=True)
                        require(result.returncode == 0, f"dependency junction failed: {result.stderr}")
                    else:
                        link.symlink_to(cache, target_is_directory=True)
            runtime = extracted / "output/paper50-v1/lean/lean-replay.run.json"
            command = [sys.executable, "-O", "-B", f"{PACKAGE}/validation/replay_lean.py", "--source-archive",
                       "--lake", args.lake, "--threads", "2", "--receipt", str(runtime)]
            with output.with_suffix(".replay.log").open("w", encoding="utf-8", newline="\n") as log:
                subprocess.run(command, cwd=extracted, stdout=log, stderr=subprocess.STDOUT, check=True)
            independent = json.loads(runtime.read_bytes())
            require(independent["status"] == "PASS_STRICT_LOCAL_LEAN_REPLAY"
                    and independent["audit_count"] == 120 and independent["upstream_xlix_audit_count"] == 51
                    and independent["warning_count"] == 0, "independent Lean replay incomplete")
        verify(extracted, companion=True)
    require(digest(ROOT / MANIFEST) == manifest_sha256, "candidate manifest changed during packaging")
    verify()
    output.with_suffix(".zip.sha256").write_text(f"{digest(output)}  {output.name}\n", encoding="ascii", newline="\n")
    receipt = {"status": "PASS_INDEPENDENT_COMPANION_EXTRACTION", "publication_identity": None,
               "archive": output.name, "archive_sha256": digest(output), "members": len(members),
               "manifest_sha256": manifest_sha256, "separate_reader_pdf_sha256": manifest["files"][PDF],
               "extracted_checks": ["exact source inventory", "optimized candidate validator", "finite controls", "regression tests"],
               "lean_rebuilt_from_extraction": independent is not None}
    if independent is not None:
        receipt["independent_lean"] = {key: independent[key] for key in
                                      ("status", "lean_version", "warning_count", "audit_count",
                                       "upstream_xlix_audit_count", "cache_boundary")}
    receipt_path.write_text(json.dumps(receipt, indent=2) + "\n", encoding="utf-8", newline="\n")
    print(f"PASS companion extraction: {len(members)} members, SHA-256 {digest(output)}")
    print(output)


if __name__ == "__main__":
    main()

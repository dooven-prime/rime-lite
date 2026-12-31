#!/usr/bin/env python3
"""Reproduce the v0.1 finite certificate without changing retained files."""

import hashlib
import subprocess
import sys
import tempfile
from pathlib import Path

HERE = Path(__file__).resolve().parent
PINNED_FILES = {
    "RepoData.lean": "f1a79ee160cc994cb8b86dcc4db7d11cfe953badc13bf0d3adf9543fbe6f5588",
    "incidence_endogenous_exact_replay.py": "0787ddfcec788310eebfe71ff44446caeb3a62e56fc05ce8b009eeff461c9f87",
    "incidence_endogenous_exact_certificate.json": "504775b98a7fa9867bafb8b48ad1b2ae11db8541cf87c6724f1a1ff82d7e590b",
}


def main() -> None:
    for name, expected in PINNED_FILES.items():
        actual = hashlib.sha256((HERE / name).read_bytes()).hexdigest()
        if actual != expected:
            raise SystemExit(f"SHA-256 mismatch for {name}: {actual} != {expected}")

    with tempfile.TemporaryDirectory(prefix="rime-incidence-replay-") as directory:
        output = Path(directory) / "replay.json"
        # Ignore PYTHONOPTIMIZE: the inherited producer uses assertions.
        completed = subprocess.run(
            [
                sys.executable,
                "-E",
                "-B",
                str(HERE / "incidence_endogenous_exact_replay.py"),
                str(HERE / "RepoData.lean"),
                "--out",
                str(output),
            ],
            cwd=directory,
            capture_output=True,
            text=True,
            check=False,
        )
        if completed.returncode:
            sys.stderr.write(completed.stdout + completed.stderr)
            raise SystemExit(completed.returncode)
        expected = HERE / "incidence_endogenous_exact_certificate.json"
        if output.read_text(encoding="utf-8") != expected.read_text(encoding="utf-8"):
            raise SystemExit("Recomputed certificate differs from the retained record")

    print("PASS: pinned generator data, exact replay, and full certificate match")


if __name__ == "__main__":
    main()

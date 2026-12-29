#!/usr/bin/env python3
"""Recompute the Paper XXI generic-series certificate and compare."""

from __future__ import annotations

import json
from pathlib import Path
import subprocess
import sys
import tempfile


PACKAGE = Path(__file__).resolve().parents[1]
REPLAY = PACKAGE / "generic_series_replay.py"
CERTIFICATE = PACKAGE / "results" / "generic_series_v2.json"


def main() -> int:
    recorded = json.loads(CERTIFICATE.read_text(encoding="utf-8"))
    with tempfile.TemporaryDirectory() as tmp:
        out = Path(tmp) / "generic_series_v2.json"
        completed = subprocess.run(
            [
                sys.executable, "-B", str(REPLAY),
                "--depth", "16", "--brute-depth", "10",
                "--out", str(out),
            ],
            check=False,
            capture_output=True,
            text=True,
        )
        if completed.returncode != 0:
            sys.stderr.write(completed.stdout)
            sys.stderr.write(completed.stderr)
            return completed.returncode
        fresh = json.loads(out.read_text(encoding="utf-8"))
    if fresh != recorded:
        print("generic series certificate mismatch", file=sys.stderr)
        return 1
    if "PASS algebraic series = exact rational-projective walk DP" not in completed.stdout:
        print("missing algebraic/walk agreement", file=sys.stderr)
        return 1
    if "PASS direct prefix-pole enumeration through depth 10" not in completed.stdout:
        print("missing prefix-pole agreement", file=sys.stderr)
        return 1
    print("PASS generic series certificate")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())

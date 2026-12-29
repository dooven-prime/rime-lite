"""Replay the retained Paper XX computational controls and historical v1 receipt."""

from __future__ import annotations

import os
from pathlib import Path
import subprocess
import sys

from release_v2 import CANDIDATE, RECEIPT, ROOT, read, require, runtime, sha, verify, write


COMMANDS = (
    [sys.executable, "-B", "experiments/paper20/validation/validate_hostile_controls.py"],
    [sys.executable, "-B", "experiments/paper20/validate_results.py"],
    [sys.executable, "-B", "experiments/paper20/validate_image_kernel.py"],
    [sys.executable, "-B", "experiments/paper20/validate_within_carrier_census.py"],
    [sys.executable, "-B", "experiments/paper20/validation/validate_release.py"],
)


def normalize(text):
    return text.replace("\r\n", "\n").replace("\r", "\n")


def main():
    target = runtime() / "controls.run.json"
    target.parent.mkdir(parents=True, exist_ok=True)
    target.unlink(missing_ok=True)
    log = target.with_suffix(".log")
    log.unlink(missing_ok=True)
    verify()
    candidate = read(ROOT, CANDIDATE)
    env = dict(os.environ)
    env.pop("PYTHONOPTIMIZE", None)
    env.pop("PYTHONPATH", None)
    env.update(PYTHONIOENCODING="utf-8", PYTHONUTF8="1", PYTHONDONTWRITEBYTECODE="1")
    chunks = []
    for command in COMMANDS:
        result = subprocess.run(
            command,
            cwd=ROOT,
            env=env,
            text=True,
            encoding="utf-8",
            errors="replace",
            capture_output=True,
        )
        output = normalize(result.stdout + result.stderr)
        chunks.append(f"$ {' '.join(command[2:])}\n{output}")
        log.write_text("\n".join(chunks), encoding="utf-8", newline="\n")
        require(result.returncode == 0, f"retained control failed: {' '.join(command[2:])}; see {log}")
    write(
        target,
        {
            "status": "PASS_PAPER20_V2_RETAINED_CONTROLS",
            "publication_identity": None,
            "candidate_manifest_sha256": sha((ROOT / CANDIDATE).read_bytes()),
            "historical_receipt_sha256": candidate["files"][RECEIPT],
            "runtime_log_sha256": sha(log.read_bytes()),
            "assertions_enabled": True,
            "scope": "Retained census validators, hostile controls, and the historical v1.0 receipt; not a producer recompute.",
        },
    )
    print("PASS Paper XX v2 retained computational controls")


if __name__ == "__main__":
    try:
        main()
    except (OSError, ValueError, KeyError) as error:
        print(f"FAIL Paper XX v2 control: {error}", file=sys.stderr)
        raise SystemExit(1)

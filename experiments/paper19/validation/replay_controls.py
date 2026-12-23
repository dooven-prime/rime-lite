"""Replay the exact Paper XIX rational control and bind it to the retained output."""

from __future__ import annotations

import os
from pathlib import Path
import subprocess
import sys

from release_v1 import CANDIDATE, CONTROL, RETAINED_CONTROL, ROOT, read, require, runtime, sha, verify, write


def normalize(text):
    return text.replace("\r\n", "\n").replace("\r", "\n")


def main():
    target = runtime() / "controls.run.json"
    target.parent.mkdir(parents=True, exist_ok=True)
    target.unlink(missing_ok=True)
    verify()
    candidate = read(ROOT, CANDIDATE)
    env = dict(os.environ)
    env.pop("PYTHONOPTIMIZE", None)
    env.pop("PYTHONPATH", None)
    env.update(PYTHONIOENCODING="utf-8", PYTHONUTF8="1", PYTHONDONTWRITEBYTECODE="1")
    result = subprocess.run(
        [sys.executable, "-B", "-O", str(ROOT / CONTROL)],
        cwd=ROOT,
        env=env,
        text=True,
        encoding="utf-8",
        errors="replace",
        capture_output=True,
    )
    log = runtime() / "controls.run.log"
    output = normalize(result.stdout + result.stderr)
    log.write_text(output, encoding="utf-8", newline="\n")
    require(result.returncode == 0, f"rational control failed; see {log}")
    retained = normalize((ROOT / RETAINED_CONTROL).read_text(encoding="utf-8"))
    require(output == retained, "rational control output differs from the retained result")
    write(
        target,
        {
            "status": "PASS_PAPER19_V1_EXACT_CONTROL",
            "publication_identity": None,
            "candidate_manifest_sha256": sha((ROOT / CANDIDATE).read_bytes()),
            "control_source_sha256": candidate["files"][CONTROL],
            "retained_output_sha256": candidate["files"][RETAINED_CONTROL],
            "runtime_log_sha256": sha(log.read_bytes()),
            "assertions_enabled": True,
            "scope": "Independent exact rational replay of the retained Paper XIX control output.",
        },
    )
    print("PASS Paper XIX v1 exact rational control")


if __name__ == "__main__":
    try:
        main()
    except (OSError, ValueError, KeyError) as error:
        print(f"FAIL Paper XIX v1 control: {error}", file=sys.stderr)
        raise SystemExit(1)

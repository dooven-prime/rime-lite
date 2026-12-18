"""Replay the inherited numerical controls in an isolated historical checkout."""

from __future__ import annotations

import json
import os
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

from release_v3 import CANDIDATE, NUMERICAL, PACKAGE, ROOT, digest, encoded, git_bytes, require, validate


def main():
    manifest = validate()
    target = ROOT / "output/paper1-v3/numerical-replay.run.json"
    target.parent.mkdir(parents=True, exist_ok=True)
    target.unlink(missing_ok=True)
    baseline = manifest["numerical_baseline"]
    files = {name: git_bytes(baseline["source_commit"], name) for name in baseline["files"]}
    for name, data in files.items():
        require(digest(data) == baseline["files"][name], f"historical runtime digest drift: {name}")
    for stem in ("_bootstrap", *NUMERICAL):
        name = f"{PACKAGE}/validation/{stem}.py"
        files[name] = (ROOT / name).read_bytes()
        require(digest(files[name]) == manifest["files"][name], f"control source drift: {name}")
    env = dict(os.environ)
    env.pop("PYTHONOPTIMIZE", None)
    env.pop("PYTHONPATH", None)
    env.update(PYTHONIOENCODING="utf-8", PYTHONUTF8="1", PYTHONDONTWRITEBYTECODE="1",
               OPENBLAS_NUM_THREADS="1", OMP_NUM_THREADS="1", MPLBACKEND="Agg")
    with TemporaryDirectory(prefix="paper1-v3-numerics-", dir=target.parent) as directory:
        root = Path(directory)
        for name, data in files.items():
            path = root / name
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_bytes(data)
        for stem in NUMERICAL:
            print(f"Replaying {stem} with assertions enabled", flush=True)
            result = subprocess.run([sys.executable, "-B", f"{PACKAGE}/validation/{stem}.py"],
                                    cwd=root, env=env, capture_output=True, text=True, encoding="utf-8")
            log = target.parent / f"numerical-{stem}.run.log"
            log.write_text(result.stdout + result.stderr, encoding="utf-8", newline="\n")
            require(result.returncode == 0, f"numerical control failed: {stem}; see {log}")
            for name, data in files.items():
                require((root / name).read_bytes() == data, f"control modified an input: {name}")
    require(validate() == manifest, "candidate changed during numerical replay")
    target.write_bytes(encoded({
        "status": "PASS_PAPER1_V3_HISTORICAL_NUMERICS",
        "candidate_manifest_sha256": digest((ROOT / CANDIDATE).read_bytes()),
        "runtime_source_commit": baseline["source_commit"], "controls": list(NUMERICAL),
        "assertions_enabled": True, "writes_isolated_from_retained_inputs": True,
        "scope": "Inherited finite numerical checks; not new exact field certificates or a full-walk upper bound.",
    }))
    print("PASS six historical numerical controls; retained inputs unchanged")


if __name__ == "__main__":
    try:
        main()
    except (OSError, ValueError, KeyError, subprocess.CalledProcessError) as error:
        raise SystemExit(f"FAIL Paper I v3 numerical replay: {error}")

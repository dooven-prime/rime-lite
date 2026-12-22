"""Replay the two retained Paper III numerical controls in an isolated source snapshot."""

from __future__ import annotations

from importlib.metadata import version
import os
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

from release_v3 import (CANDIDATE, CONTROLS, CONTROL_FILES, ROOT, check_numerics, git_bytes,
                        read, require, runtime, sha, verify, write)


def main():
    target = runtime() / "numerics.run.json"
    target.parent.mkdir(parents=True, exist_ok=True)
    target.unlink(missing_ok=True)
    verify()
    candidate = read(ROOT, CANDIDATE)
    baseline = candidate["numerical_baseline"]
    files = {name: git_bytes(ROOT, baseline["source_commit"], name) for name in baseline["files"]}
    for name, data in files.items():
        require(sha(data) == baseline["files"][name], f"historical numerical source drift: {name}")
    for name in CONTROL_FILES:
        files[name] = (ROOT / name).read_bytes()
        require(sha(files[name]) == candidate["files"][name], f"control implementation drift: {name}")
    env = dict(os.environ)
    env.pop("PYTHONOPTIMIZE", None)
    env.pop("PYTHONPATH", None)
    env.update(PYTHONIOENCODING="utf-8", PYTHONUTF8="1", PYTHONDONTWRITEBYTECODE="1",
               OPENBLAS_NUM_THREADS="1", OMP_NUM_THREADS="1", MPLBACKEND="Agg")
    commands = (
        (CONTROLS[0], [sys.executable, "-B", CONTROL_FILES[1], "--no-write-result"], "AUDIT PASSED:"),
        (CONTROLS[1], [sys.executable, "-B", CONTROL_FILES[2]], "All transport/composition tests passed."),
    )
    logs = {}
    with TemporaryDirectory(prefix="paper3-v3-numerics-", dir=target.parent) as directory:
        root = Path(directory)
        for name, data in files.items():
            path = root / name
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_bytes(data)
        for stem, command, success in commands:
            print(f"Replaying {stem} with assertions enabled", flush=True)
            result = subprocess.run(command, cwd=root, env=env, capture_output=True,
                                    text=True, encoding="utf-8", errors="replace")
            output = result.stdout + result.stderr
            log = target.parent / f"numerical-{stem}.run.log"
            log.write_text(output, encoding="utf-8", newline="\n")
            logs[stem] = sha(log.read_bytes())
            if result.returncode != 0:
                print(output[-16000:], file=sys.stderr, flush=True)
            require(result.returncode == 0 and success in output, f"numerical control failed: {stem}; see {log}")
            for name, data in files.items():
                require((root / name).read_bytes() == data, f"control modified an input: {name}")
    verify()
    require(read(ROOT, CANDIDATE) == candidate, "candidate changed during numerical replay")
    receipt = {
        "status": "PASS_PAPER3_V3_ISOLATED_NUMERICS",
        "candidate_manifest_sha256": sha((ROOT / CANDIDATE).read_bytes()),
        "runtime_source_commit": baseline["source_commit"], "runtime_sources": baseline["files"],
        "control_sources": {name: candidate["files"][name] for name in CONTROL_FILES},
        "dependency_versions": {name: version(name) for name in ("numpy", "scipy")},
        "controls": list(CONTROLS), "assertions_enabled": True,
        "writes_isolated_from_retained_inputs": True, "logs": logs,
        "scope": "Two finite numerical controls; not exact all-length vanishing or Lean acceptance.",
    }
    check_numerics(receipt, ROOT)
    write(target, receipt)
    print("PASS two isolated numerical controls; retained evidence unchanged")


if __name__ == "__main__":
    try:
        main()
    except (OSError, ValueError, KeyError, subprocess.CalledProcessError) as error:
        print(f"FAIL Paper III v3 numerical replay: {error}", file=sys.stderr)
        raise SystemExit(1)

"""Replay exact Rubik ranks and legacy finite controls without changing retained inputs."""

from __future__ import annotations

from importlib.metadata import version
import os
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

from release_v3 import (CANDIDATE, CONTROLS, EXACT, PACKAGE, REPO_DATA, ROOT, RUNTIME_SOURCES,
                        git_bytes, read, require, runtime, sha, verify, write)


def main():
    output = runtime()
    output.mkdir(parents=True, exist_ok=True)
    target = output / "controls.run.json"
    target.unlink(missing_ok=True)
    (output / "characteristic-zero.run.json").unlink(missing_ok=True)
    verify()
    candidate = read(ROOT, CANDIDATE)
    files = {}
    for name in RUNTIME_SOURCES | {REPO_DATA}:
        files[name] = git_bytes(ROOT, name)
        require(sha(files[name]) == candidate["historical_inputs"]["files"][name], f"runtime input drift: {name}")
    for name in candidate["files"]:
        if name.startswith(f"{PACKAGE}/validation/") and Path(name).stem in set(CONTROLS) | {"_bootstrap"}:
            files[name] = (ROOT / name).read_bytes()
        elif name in {f"{PACKAGE}/exact/characteristic_zero_replay.py",
                      f"{PACKAGE}/exact/rubik_depth_separation_audit.py",
                      f"{PACKAGE}/results/rubik_depth_separation_certificate.json"}:
            files[name] = (ROOT / name).read_bytes()
    env = dict(os.environ)
    env.pop("PYTHONOPTIMIZE", None)
    env.pop("PYTHONPATH", None)
    env.update(PYTHONIOENCODING="utf-8", PYTHONUTF8="1", PYTHONDONTWRITEBYTECODE="1",
               OPENBLAS_NUM_THREADS="1", OMP_NUM_THREADS="1", MPLBACKEND="Agg")
    versions = {name: version(name) for name in ("numpy", "sympy", "scipy")}
    require(versions == {"numpy": "2.1.3", "sympy": "1.13.1", "scipy": "1.18.0"}, "dependency versions differ")
    logs = {}
    with TemporaryDirectory(prefix="paper5-v3-controls-", dir=output) as directory:
        root = Path(directory)
        for name, data in files.items():
            path = root / name
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_bytes(data)
        commands = [("characteristic-zero", [sys.executable, "-O", "-B",
                     f"{PACKAGE}/exact/characteristic_zero_replay.py", "--repo-data", REPO_DATA,
                     "--out", str(output / "characteristic-zero.run.json")])]
        commands.extend((name, [sys.executable, "-B", f"{PACKAGE}/validation/{name}.py"]) for name in CONTROLS)
        for name, command in commands:
            print(f"Replaying {name}", flush=True)
            result = subprocess.run(command, cwd=root, env=env, capture_output=True,
                                    text=True, encoding="utf-8", errors="replace")
            log = output / f"{name}.run.log"
            log.write_text(result.stdout + result.stderr, encoding="utf-8", newline="\n")
            logs[name] = sha(log.read_bytes())
            if result.returncode != 0:
                print((result.stdout + result.stderr)[-16000:], file=sys.stderr, flush=True)
            require(result.returncode == 0, f"control failed: {name}; see {log}")
            require(all((root / item).read_bytes() == data for item, data in files.items()),
                    f"control modified an input: {name}")
    require(read(output, "characteristic-zero.run.json") == read(ROOT, EXACT),
            "fresh characteristic-zero result differs from the retained result")
    verify()
    require(read(ROOT, CANDIDATE) == candidate, "candidate changed during control replay")
    write(target, {
        "status": "PASS_PAPER5_V3_EXACT_AND_FINITE_CONTROLS",
        "candidate_manifest_sha256": sha((ROOT / CANDIDATE).read_bytes()),
        "controls": list(CONTROLS), "assertions_enabled": True,
        "dependency_versions": versions, "logs": logs,
        "exact_result_sha256": sha((output / "characteristic-zero.run.json").read_bytes()),
        "scope": "Characteristic-zero rank upper/lower bounds and seven finite controls; not new Lean proofs of concrete Rubik ranks.",
    })
    print("PASS exact characteristic-zero replay and seven isolated finite controls")


if __name__ == "__main__":
    try:
        main()
    except (OSError, ValueError, KeyError, subprocess.CalledProcessError) as error:
        print(f"FAIL Paper V v3 control replay: {error}", file=sys.stderr)
        raise SystemExit(1)

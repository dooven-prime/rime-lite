"""Replay the exact Rubik control against isolated, Git-pinned runtime sources."""

from __future__ import annotations

from importlib.metadata import version
import os
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

from release_v3 import (BASE, CERTIFICATE, CONTROL, EXACT_SHA, MANIFEST, ROOT, VERSIONS,
                        check_exact, exact_body, git_bytes, read, require, runtime, sha, verify, write)


def source_payload(root, candidate):
    files = {name: git_bytes(root, BASE, name) for name in candidate["exact_runtime_inputs"]}
    for name, data in files.items():
        require(sha(data) == candidate["exact_runtime_inputs"][name], f"runtime Git object drift: {name}")
    for name in (CONTROL, "papers/paper7/Paper VII.md"):
        files[name] = (Path(root) / name).read_bytes()
        require(sha(files[name]) == candidate["files"][name], f"exact control input drift: {name}")
    return files


def compare_certificate(fresh, retained):
    require(fresh["verdict"]["all_pass"] is True, "exact control returned a failed verdict")
    require(exact_body(fresh) == exact_body(retained), "exact certificate mathematics differs from retained evidence")


def main():
    folder = runtime()
    target = folder / "exact.run.json"
    folder.mkdir(parents=True, exist_ok=True)
    target.unlink(missing_ok=True)
    verify()
    candidate = read(ROOT, MANIFEST)
    versions = {name: version(name) for name in VERSIONS}
    require(versions == VERSIONS, f"exact dependency versions differ: {versions}")
    files = source_payload(ROOT, candidate)
    env = dict(os.environ)
    env.pop("PYTHONOPTIMIZE", None)
    env.pop("PYTHONPATH", None)
    env.update(PYTHONIOENCODING="utf-8", PYTHONUTF8="1", PYTHONDONTWRITEBYTECODE="1",
               OPENBLAS_NUM_THREADS="1", OMP_NUM_THREADS="1", MKL_NUM_THREADS="1")
    output = folder / "exact"
    output.mkdir(parents=True, exist_ok=True)
    for name in ("exact_rubik_two_ninths_certificate.json", "exact_rubik_two_ninths_summary.txt"):
        (output / name).unlink(missing_ok=True)
    with TemporaryDirectory(prefix="paper7-v3-exact-", dir=folder) as directory:
        root = Path(directory)
        for name, data in files.items():
            path = root / name
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_bytes(data)
        print("Replaying all 2,592 routes and 63 families with assertion guards enabled", flush=True)
        result = subprocess.run([sys.executable, "-B", CONTROL, "--output-dir", str(output)],
                                cwd=root, env=env, capture_output=True, text=True,
                                encoding="utf-8", errors="replace")
        log = folder / "exact.run.log"
        log.write_text(result.stdout + result.stderr, encoding="utf-8", newline="\n")
        if result.returncode != 0:
            print((result.stdout + result.stderr)[-16000:], file=sys.stderr, flush=True)
        require(result.returncode == 0, f"exact control failed; see {log}")
        fresh = read(output, "exact_rubik_two_ninths_certificate.json")
        compare_certificate(fresh, read(ROOT, CERTIFICATE))
        require(fresh["provenance"]["script_sha256"] == candidate["files"][CONTROL], "script provenance differs")
        for name, digest in fresh["provenance"]["read_only_sources"].items():
            require(sha(files[name.replace("\\", "/")]) == digest, f"exact source provenance differs: {name}")
        for name, data in files.items():
            require((root / name).read_bytes() == data, f"exact control modified an input: {name}")
    verify()
    require(read(ROOT, MANIFEST) == candidate, "candidate changed during exact replay")
    receipt = {
        "status": "PASS_PAPER7_V3_ISOLATED_EXACT_CONTROL",
        "candidate_manifest_sha256": sha((ROOT / MANIFEST).read_bytes()),
        "historical_source_commit": BASE, "runtime_sources": candidate["exact_runtime_inputs"],
        "control_sha256": candidate["files"][CONTROL], "dependency_versions": versions,
        "assertions_enabled": True, "mathematical_certificate_matches": True,
        "retained_certificate_sha256": EXACT_SHA,
        "fresh_certificate_sha256": sha((output / "exact_rubik_two_ninths_certificate.json").read_bytes()),
        "writes_isolated_from_retained_inputs": True, "log_sha256": sha(log.read_bytes()),
    }
    check_exact(receipt, ROOT, candidate)
    write(target, receipt)
    print("PASS isolated exact control; retained certificate and candidate inputs unchanged")


if __name__ == "__main__":
    try:
        main()
    except (OSError, ValueError, KeyError, TypeError, subprocess.CalledProcessError) as error:
        print(f"FAIL Paper VII v3 exact replay: {error}", file=sys.stderr)
        raise SystemExit(1)

"""Replay the pinned QMSG-2 kernel proof closure; no Git working tree needed."""

import argparse
import hashlib
import json
from pathlib import Path
import re
import subprocess


ROOT = Path(__file__).resolve().parent
LEAN = ROOT / "lean"
MANIFEST = ROOT / "qmsg2-proof-freeze.v1.json"
AUDIT = LEAN / "QMSG" / "QMSG2Audit.lean"
TARGET = "QMSG.QMSG2Audit"
STANDARD_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}


def sha256(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def inputs():
    paths = {
        ROOT / "replay_qmsg2.py",
        ROOT / "QMSG2_FREEZE.md",
        *(LEAN / f for f in ("lean-toolchain", "lakefile.toml", "lake-manifest.json")),
    }
    pending = [TARGET]
    while pending:
        module = pending.pop()
        path = LEAN.joinpath(*module.split(".")).with_suffix(".lean")
        if path in paths:
            continue
        paths.add(path)
        for imports in re.findall(r"^(?:public )?import ([^\n]+)", path.read_text(encoding="utf-8"), re.M):
            pending.extend(name for name in imports.split() if name == "QMSG" or name.startswith("QMSG."))
    lock = json.loads((LEAN / "lake-manifest.json").read_text(encoding="utf-8"))
    return {
        "schema": "qmsg2-kernel-proof-freeze.v1",
        "entry": TARGET,
        "toolchain": (LEAN / "lean-toolchain").read_text(encoding="utf-8").strip(),
        "mathlib_revision": next(p["rev"] for p in lock["packages"] if p["name"] == "mathlib"),
        "sha256": {p.relative_to(ROOT).as_posix(): sha256(p) for p in sorted(paths)},
    }


def check_report(output):
    rows = re.findall(
        r"^'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)\s*$",
        output,
        re.M,
    )
    expected = re.findall(r"^#print axioms (\S+)$", AUDIT.read_text(encoding="utf-8"), re.M)
    if [name for name, _ in rows] != expected:
        raise ValueError("missing, unexpected, or out-of-order Lean audit entries")
    axioms = {name: sorted(a.strip() for a in ax.split(",") if a.strip()) for name, ax in rows}
    for name, ax in axioms.items():
        if set(ax) - STANDARD_AXIOMS:
            raise ValueError(f"unexpected axioms for {name}: {ax}")
    return axioms


def check_locked_dependencies():
    lock = json.loads((LEAN / "lake-manifest.json").read_text(encoding="utf-8"))
    for dep in lock["packages"]:
        path = LEAN / lock["packagesDir"] / dep["name"]
        git = ["git", "-C", str(path)]
        revision = subprocess.check_output([*git, "rev-parse", "HEAD"], text=True).strip()
        dirty = subprocess.check_output([*git, "status", "--porcelain", "-uno"], text=True)
        if revision != dep["rev"] or dirty:
            raise ValueError(f"locked dependency checkout differs: {dep['name']}")


def replay(lake, frozen_inputs):
    cmd = [lake, "--no-cache"]
    version = subprocess.check_output([*cmd, "env", "lean", "--version"], cwd=LEAN, encoding="utf-8")
    if f"version {frozen_inputs['toolchain'].split(':v')[-1]}," not in version:
        raise ValueError(f"unexpected Lean toolchain: {version.strip()}")
    build = subprocess.run([*cmd, "build", TARGET], cwd=LEAN, capture_output=True, encoding="utf-8")
    if build.returncode:
        raise ValueError(build.stdout + build.stderr)
    check_locked_dependencies()
    audit = subprocess.check_output(
        [*cmd, "env", "lean", str(AUDIT.relative_to(LEAN))], cwd=LEAN, encoding="utf-8"
    )
    return check_report(audit)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lake", default="lake")
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--verify-inputs-only", action="store_true")
    mode.add_argument("--freeze", action="store_true", help="create a new manifest only after replay")
    args = parser.parse_args()
    source = inputs()
    if args.freeze:
        if MANIFEST.exists():
            parser.error("refusing to replace an existing frozen manifest")
        axioms = replay(args.lake, source)
        if inputs() != source:
            parser.error("inputs changed during replay")
        with MANIFEST.open("xb") as stream:
            stream.write((json.dumps({"inputs": source, "axioms": axioms}, indent=2) + "\n").encode())
    else:
        frozen = json.loads(MANIFEST.read_text(encoding="utf-8"))
        if frozen["inputs"] != source:
            parser.error("QMSG-2 source or toolchain identity drift")
        if args.verify_inputs_only:
            print(f"QMSG-2 input hashes match ({len(source['sha256'])} files).")
            return
        axioms = replay(args.lake, source)
        if axioms != frozen["axioms"] or inputs() != source:
            parser.error("QMSG-2 proof replay differs from frozen inputs or axiom sets")
    print(f"QMSG-2 kernel replay passed ({len(source['sha256'])} files, {len(axioms)} audited declarations).")
    print(f"Manifest SHA-256: {sha256(MANIFEST)}")


if __name__ == "__main__":
    main()

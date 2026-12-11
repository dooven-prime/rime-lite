"""Strictly rebuild the XLIX library and actual adapters against frozen XLVIII."""

from __future__ import annotations

import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
from tempfile import TemporaryDirectory


PACKAGE = Path(__file__).resolve().parents[1]
ROOT = PACKAGE.parents[1]
LEAN = PACKAGE / "lean"
UPSTREAM = LEAN / "upstream/paper48"
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
ADAPTERS = (
    ("ActualComparisonGrid", 9), ("DynamicalLowerBound", 2),
    ("ActualRankBudget", 4), ("DynamicalDimensionScale", 7),
    ("ActualBranchingVariance", 2),
)


def require(condition, message):
    if not condition:
        raise ValueError(message)


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def capture(command, cwd, env=None):
    return subprocess.check_output(command, cwd=cwd, env=env, text=True,
                                   encoding="utf-8", errors="replace")


def inspect_dependencies(workspace):
    require((workspace / "lean-toolchain").read_text().strip() == "leanprover/lean4:v4.33.0",
            f"unexpected toolchain in {workspace.name}")
    lock = json.loads((workspace / "lake-manifest.json").read_text(encoding="utf-8"))
    require(len(lock["packages"]) == 9 and all(p["type"] == "git" for p in lock["packages"]),
            "expected nine Git-pinned external dependencies")
    require(any(p["name"] == "mathlib" and
                p["rev"] == "db584cd6d46c92f209a44c0f1c829460d327499d"
                for p in lock["packages"]), "unexpected Mathlib revision")
    for item in lock["packages"]:
        path = workspace / ".lake/packages" / item["name"]
        if path.is_dir():
            actual = capture(["git", "rev-parse", "HEAD"], path).strip()
            require(actual == item["rev"], f"dependency revision drift: {item['name']}")
    return lock["packages"]


def check_audits(source, stdout, count, prefix=""):
    requested = re.findall(r"^#print axioms (\S+)$", source.read_text(encoding="utf-8-sig"), re.M)
    expected = [name if name.startswith("WitnessGeometry.") else prefix + name for name in requested]
    records = re.findall(r"'([^']+)' (?:depends on axioms: \[([^]]*)\]|does not depend on any axioms)", stdout)
    require(len(requested) == len(records) == count,
            f"unexpected axiom-audit count: {source.name}")
    for short, full, (actual, _) in zip(requested, expected, records):
        private = re.search(r"\bprivate\s+(?:theorem|lemma|def)\s+" + re.escape(short) + r"\b",
                            source.read_text(encoding="utf-8-sig"))
        private_name = re.fullmatch(r"_private\." + re.escape(source.stem) +
                                    r"\.\d+\." + re.escape(full), actual)
        require(actual == full or (private is not None and private_name is not None),
                f"unexpected axiom-audit declaration: {actual}; expected {full}")
    audited = []
    for name, dependencies in records:
        axioms = sorted(a.strip() for a in dependencies.split(",") if a.strip())
        require(set(axioms) <= ALLOWED, f"unexpected axioms for {name}: {axioms}")
        audited.append({"declaration": name, "axioms": axioms})
    print(f"PASS {source.name}: {count} declaration audits", flush=True)
    return audited


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lake", default=os.environ.get("RIME_LAKE_EXE", "lake"))
    parser.add_argument("--receipt", type=Path)
    args = parser.parse_args()
    receipt_path = args.receipt or PACKAGE / "results/lean-replay.v1.json"
    receipt_path.unlink(missing_ok=True)
    provenance_path = PACKAGE / "source-provenance.v1.json"
    provenance = json.loads(provenance_path.read_text(encoding="utf-8"))
    inputs = [provenance_path, Path(__file__)]
    for item in provenance["files"]:
        if "role" not in item:
            path = ROOT / item["path"]
            require(digest(path) == item["sha256"], f"source digest drift: {item['path']}")
            inputs.append(path)
    dependencies = inspect_dependencies(LEAN)
    require(inspect_dependencies(UPSTREAM) == dependencies, "generic and actual dependency locks differ")
    version = capture([args.lake, "env", "lean", "--version"], LEAN).strip()
    require("version 4.33.0," in version and
            "commit d8b18978322de05a8f3dba51ef03cf5461676c17," in version,
            f"unexpected Lean binary: {version}")
    subprocess.run([args.lake, "--no-cache", "build", "Paper48"], cwd=UPSTREAM, check=True)
    subprocess.run([args.lake, "--no-cache", "--wfail", "build", "WitnessGeometry"], cwd=LEAN, check=True)
    generic = capture([args.lake, "env", "lean", "-DwarningAsError=true", "Audit.lean"], LEAN)
    audited = check_audits(LEAN / "Audit.lean", generic, 51)
    inherited = capture([args.lake, "env"], UPSTREAM)
    env = dict(os.environ)
    env.update(line.split("=", 1) for line in inherited.splitlines()
               if "=" in line and not line.startswith("="))
    executable = Path(env["LEAN_SYSROOT"]) / "bin" / ("lean.exe" if os.name == "nt" else "lean")
    scratch = LEAN / ".lake"
    scratch.mkdir(exist_ok=True)
    with TemporaryDirectory(prefix="strict-actual-", dir=scratch) as directory:
        env["LEAN_PATH"] = os.pathsep.join((directory, str(LEAN / ".lake/build/lib/lean"), env["LEAN_PATH"]))
        for module, count in ADAPTERS:
            source = LEAN / "actual_grid" / f"{module}.lean"
            result = capture([str(executable), "-DwarningAsError=true", "-o",
                              str(Path(directory) / f"{module}.olean"), source.name],
                             source.parent, env)
            audited.extend(check_audits(source, result, count, f"WitnessGeometry.{module}."))
    # Recheck locks after Lake materialization as well as before building.
    require(inspect_dependencies(LEAN) == dependencies and inspect_dependencies(UPSTREAM) == dependencies,
            "dependencies changed during replay")
    require(len(audited) == 75, "incomplete XLIX audit")
    receipt = {
        "status": "PASS_STRICT_LOCAL_LEAN_REPLAY", "publication_identity": None,
        "lean_version": version, "external_dependencies": dependencies,
        "inputs": {p.relative_to(ROOT).as_posix(): digest(p) for p in sorted(set(inputs))},
        "generic_warnings_as_errors": True, "actual_adapter_warnings_as_errors": True,
        "upstream_warning_policy": "published XLVIII policy, unchanged",
        "generic_audit_count": 51, "actual_audit_count": 24,
        "audit_count": 75, "audited_declarations": audited,
        "scope": "XLIX generic library and all five actual-model adapters; matching hybrid margin construction and continuous-ball extension remain paper proofs",
        "cache_boundary": "matching external Mathlib dependency caches may be reused; own and mirrored sources are built in this package",
    }
    receipt_path.parent.mkdir(parents=True, exist_ok=True)
    receipt_path.write_text(json.dumps(receipt, indent=2) + "\n", encoding="utf-8", newline="\n")
    print("PASS strict XLIX replay: generic library, five actual adapters, 75 axiom audits")


if __name__ == "__main__":
    main()

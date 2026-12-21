"""Strictly build the Paper L libraries and retained upstream targets, then audit declarations."""

from __future__ import annotations

import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import tempfile

from validate_sources import MANIFEST, PACKAGE, ROOT, require, verify


LEAN = ROOT / PACKAGE / "lean"
ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
TARGETS = [
    "@witnessGeometry/WitnessGeometry",
    "ComposableWitnessGeometry", "ActualGrid", "ActualComparisonGrid",
]


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def capture(command, cwd, env, *, log_path=None):
    result = subprocess.run(command, cwd=cwd, env=env, text=True, stdout=subprocess.PIPE,
                            stderr=subprocess.STDOUT, encoding="utf-8", errors="replace")
    if log_path is not None:
        log_path.write_text(result.stdout, encoding="utf-8", newline="\n")
    errors = [line for line in result.stdout.splitlines() if "error" in line.lower()]
    require(result.returncode == 0,
            f"command failed: {command}\n" + "\n".join((errors or result.stdout.splitlines()[-10:])[:30]))
    return result.stdout.strip()


def audit_requests(record, root=ROOT):
    prefix = f"{PACKAGE}/lean/"
    paths = sorted(name for name in record["files"] if name.startswith(prefix)
                   and "/upstream/" not in name and name.endswith(".lean"))
    imports, declared, resolved = [], [], []
    for name in paths:
        imports.append(name.removeprefix(prefix).removesuffix(".lean").replace("/", "."))
        source = (root / name).read_text(encoding="utf-8-sig")
        names = re.findall(r"#print\s+axioms\s+([^\s/]+)", source)
        declared.extend(names)
        for target in names:
            if "." not in target:
                # These retained files use one explicit namespace, not global short names.
                namespaces = re.findall(r"^namespace (\S+)\s*$", source, re.M)
                require(len(namespaces) == 1 and source.rstrip().endswith(f"end {namespaces[0]}"),
                        f"ambiguous short audit name: {name}: {target}")
                target = f"{namespaces[0]}.{target}"
            resolved.append(target)
    require(declared == record["lean"]["audit_targets"], "source-declared audit requests differ")
    require(len(resolved) == len(set(resolved)), "resolved audit names are not unique")
    return imports, resolved


def checked_audits(stdout, expected):
    found = re.findall(r"'([^']+)' (?:depends on axioms:\s*\[([^]]*)\]|does not depend on any axioms)", stdout)
    require([name for name, _ in found] == expected, "missing, duplicated or unknown axiom-audit declaration")
    audited = []
    for name, values in found:
        axioms = sorted(value.strip() for value in values.split(",") if value.strip())
        require(set(axioms) <= ALLOWED_AXIOMS, f"unexpected axioms for {name}: {axioms}")
        audited.append({"declaration": name, "axioms": axioms})
    return audited


def dependencies(lake, env):
    lock = json.loads((LEAN / "lake-manifest.json").read_bytes())
    packages = []
    for row in lock["packages"]:
        if row["type"] != "git":
            continue
        path = LEAN / ".lake/packages" / row["name"]
        require(capture(["git", "rev-parse", "HEAD"], path, env) == row["rev"],
                f"external dependency revision differs: {row['name']}")
        require(not capture(["git", "status", "--porcelain", "--untracked-files=no"], path, env),
                f"tracked external dependency edits: {row['name']}")
        packages.append({"name": row["name"], "url": row["url"], "rev": row["rev"]})
    require(len(packages) == 9, "expected nine external Git dependencies")
    version = capture([lake, "env", "lean", "--version"], LEAN, env)
    require("version 4.33.0," in version and
            "commit d8b18978322de05a8f3dba51ef03cf5461676c17," in version,
            f"unexpected Lean binary: {version}")
    return packages, version


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lake", default=os.environ.get("RIME_LAKE_EXE", "lake"))
    parser.add_argument("--threads", type=int, default=2)
    parser.add_argument("--source-archive", action="store_true",
                        help="replay an independently extracted companion without repository history")
    parser.add_argument("--receipt", type=Path, default=ROOT / "output/paper50-v1/lean/lean-replay.run.json")
    args = parser.parse_args()
    require(args.threads > 0, "thread count must be positive")
    receipt_path = args.receipt.resolve()
    require(receipt_path.is_relative_to(ROOT / "output"), "runtime receipt must stay under output/")
    receipt_path.parent.mkdir(parents=True, exist_ok=True)
    receipt_path.unlink(missing_ok=True)
    record, module_count = verify(check_git=not args.source_archive, reader_required=not args.source_archive)
    inputs = {name: row["sha256"] for name, row in record["files"].items()}
    inputs[MANIFEST] = digest(ROOT / MANIFEST)
    inputs[Path(__file__).relative_to(ROOT).as_posix()] = digest(Path(__file__))
    for filename in ("validate_sources.py", "prepare_sources.py"):
        path = Path(__file__).with_name(filename)
        inputs[path.relative_to(ROOT).as_posix()] = digest(path)
    env = dict(os.environ, LEAN_NUM_THREADS=str(args.threads), PYTHONUTF8="1")
    external, version = dependencies(args.lake, env)
    log_path = receipt_path.with_suffix(".build.log")
    prefix = f"{PACKAGE}/lean/upstream/paper48/"
    # Some published libraries have namespace modules but no aggregate root.
    # Enumerating their source modules avoids inventing a missing root file.
    upstream_targets = ["@paper48_companion/+" + name.removeprefix(prefix).removesuffix(".lean").replace("/", ".")
                        for name in record["files"] if name.startswith(prefix) and name.endswith(".lean")]
    command = [args.lake, "--rehash", "--no-cache", "--wfail", "build", *upstream_targets, *TARGETS]
    with log_path.open("w", encoding="utf-8", newline="\n") as log:
        result = subprocess.run(command, cwd=LEAN, env=env, stdout=log, stderr=subprocess.STDOUT)
    build_log = log_path.read_text(encoding="utf-8", errors="replace")
    require(result.returncode == 0, f"strict Lake build failed; see {log_path}")
    require(not re.search(r"(?m)^(?:warning|error):", build_log), "strict build logged a warning or error")
    audit_imports, requested = audit_requests(record)
    with tempfile.TemporaryDirectory(prefix="paper50-audit-", dir=LEAN / ".lake") as directory:
        require(Path(directory).resolve().is_relative_to((LEAN / ".lake").resolve()),
                "temporary audit directory escaped the workspace")
        audit_source = Path(directory) / "Audit.lean"
        audit_source.write_text(
            "\n".join(f"import {name}" for name in audit_imports) + "\n\n" +
            "\n".join(f"#print axioms {name}" for name in requested) + "\n",
            encoding="utf-8", newline="\n")
        audit_path = receipt_path.with_suffix(".audit.log")
        audit_log = capture([args.lake, "env", "lean", "-DwarningAsError=true", str(audit_source)], LEAN, env,
                            log_path=audit_path)
        inherited_source = LEAN / "upstream/paper49/Audit.lean"
        inherited_names = re.findall(r"^#print axioms (\S+)$", inherited_source.read_text(encoding="utf-8"), re.M)
        inherited_audit_path = receipt_path.with_suffix(".upstream-audit.log")
        inherited_log = capture([args.lake, "env", "lean", "-DwarningAsError=true", "-o",
                                 str(Path(directory) / "UpstreamAudit.olean"), str(inherited_source)], LEAN, env,
                                log_path=inherited_audit_path)
    audited = checked_audits(audit_log, requested)
    inherited_audits = checked_audits(inherited_log, inherited_names)
    require(dependencies(args.lake, env) == (external, version), "dependency state changed during replay")
    require(all(digest(ROOT / name) == expected for name, expected in inputs.items()),
            "source or replay inputs changed during kernel replay")
    receipt = {
        "status": "PASS_STRICT_LOCAL_LEAN_REPLAY", "publication_identity": None,
        "lean_version": version, "threads": args.threads, "inputs": inputs,
        "external_dependencies": external, "build_command": command,
        "warning_count": 0, "local_and_vendored_module_count": module_count,
        "audit_count": len(audited), "audited_declarations": audited,
        "upstream_xlix_audit_count": len(inherited_audits), "upstream_xlix_audits": inherited_audits,
        "build_log_sha256": digest(log_path),
        "audit_log_sha256": digest(audit_path),
        "upstream_audit_log_sha256": digest(inherited_audit_path),
        "cache_boundary": "Matching external dependency caches reused; Paper L and retained upstream targets built in this package. Not a network-cold rebuild of Mathlib.",
    }
    receipt_path.write_text(json.dumps(receipt, indent=2) + "\n", encoding="utf-8", newline="\n")
    print(f"PASS strict Paper L build: zero warnings, {len(audited)} declaration audits")
    print(receipt_path)


if __name__ == "__main__":
    main()

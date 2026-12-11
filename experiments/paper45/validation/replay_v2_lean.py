"""Strictly build the self-contained XLV v2 proof workspace and audit its claims."""

from __future__ import annotations

import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys


PACKAGE = Path(__file__).resolve().parents[1]
ROOT = PACKAGE.parents[1]
LEAN = PACKAGE / "lean"
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
AUDITS = {"FusionLogEn/AxiomAudit.lean": 406, "FusionLogAllR/AxiomAudit.lean": 69,
          "InheritedAudit.lean": 9}


def require(condition, message):
    if not condition:
        raise ValueError(message)


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def inputs():
    paths = [path for path in LEAN.rglob("*.lean") if ".lake" not in path.relative_to(LEAN).parts]
    paths += [LEAN / name for name in ("lakefile.toml", "lake-manifest.json", "lean-toolchain")]
    paths += [PACKAGE / "source-provenance.v2.json", PACKAGE / "claim-map.v2.json", Path(__file__)]
    return {path.relative_to(ROOT).as_posix(): sha(path) for path in sorted(paths)}


def dependencies():
    lock = json.loads((LEAN / "lake-manifest.json").read_text(encoding="utf-8"))
    require(len(lock["packages"]) == 9 and all(item["type"] == "git" for item in lock["packages"]),
            "only nine pinned external Git packages are allowed")
    require((LEAN / "lean-toolchain").read_text().strip() == "leanprover/lean4:v4.33.0", "toolchain changed")
    for item in lock["packages"]:
        path = LEAN / ".lake/packages" / item["name"]
        require(path.is_dir(), f"missing external dependency: {item['name']}")
        commit = subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=path, text=True).strip()
        require(commit == item["rev"], f"external revision drift: {item['name']}")
    return lock["packages"]


def audit_records(relative, stdout, count):
    expected = re.findall(r"^#print axioms (\S+)$", (LEAN / relative).read_text(encoding="utf-8-sig"), re.M)
    records = re.findall(r"'([^']+)' (?:depends on axioms:\s*\[([^]]*)\]|does not depend on any axioms)", stdout)
    require(len(expected) == count and [name for name, _ in records] == expected, f"audit coverage differs: {relative}")
    result = []
    for name, text in records:
        axioms = sorted(item.strip() for item in text.split(",") if item.strip())
        require(set(axioms) <= ALLOWED, f"unexpected axiom for {name}: {axioms}")
        result.append({"declaration": name, "axioms": axioms})
    return result


def run(command, log):
    result = subprocess.run(command, cwd=LEAN, text=True, encoding="utf-8", errors="replace", capture_output=True)
    text = result.stdout + result.stderr
    log.write_text(text, encoding="utf-8", newline="\n")
    require(result.returncode == 0, f"Lean command failed; see {log}")
    require(not re.search(r"(?im)^warning:|^error:", text), f"Lean diagnostics are not clean; see {log}")
    return text


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lake", default=os.environ.get("RIME_LAKE_EXE", "lake"))
    parser.add_argument("--receipt", type=Path, default=ROOT / "output/paper45-v2/lean-replay.run.json")
    args = parser.parse_args()
    receipt_path = args.receipt.resolve()
    require(not receipt_path.is_relative_to(ROOT) or receipt_path.is_relative_to(ROOT / "output"),
            "repository-local runtime receipts must be under output/, outside frozen evidence")
    receipt_path.unlink(missing_ok=True)
    receipt_path.parent.mkdir(parents=True, exist_ok=True)
    before = inputs()
    provenance = json.loads((PACKAGE / "source-provenance.v2.json").read_text(encoding="utf-8"))
    for row in provenance["files"]:
        require(before.get(row["path"]) == row["sha256"], f"proof-source drift: {row['path']}")
    pinned = dependencies()
    version = subprocess.check_output([args.lake, "env", "lean", "--version"], cwd=LEAN,
                                      text=True, encoding="utf-8", errors="replace").strip()
    require("version 4.33.0," in version and "commit d8b18978322de05a8f3dba51ef03cf5461676c17," in version,
            f"unexpected Lean compiler: {version}")
    print("Building the XLV v2 workspace with warnings treated as errors", flush=True)
    run([args.lake, "--no-cache", "--wfail", "build"], receipt_path.with_suffix(".build.log"))
    audited = []
    for relative, count in AUDITS.items():
        log = receipt_path.parent / (receipt_path.stem + "." + relative.replace("/", "-") + ".log")
        text = run([args.lake, "env", "lean", "-DwarningAsError=true", relative], log)
        audited.extend(audit_records(relative, text, count))
        print(f"PASS {relative}: {count} audited declarations", flush=True)
    names = {row["declaration"] for row in audited}
    require(len(names) == len(audited) == 484, "duplicate or missing audit target")
    claims = json.loads((PACKAGE / "claim-map.v2.json").read_text(encoding="utf-8"))
    for claim in claims["claims"]:
        if claim["evidence"] == "lean":
            require(claim["declarations"] and set(claim["declarations"]) <= names,
                    f"claim is not covered by the kernel audit: {claim['claim']}")
        else:
            require(claim["evidence"] == "paper-consequence" and not claim["declarations"], "ambiguous claim layer")
    require(inputs() == before and dependencies() == pinned, "inputs or dependencies changed during replay")
    receipt = {"status": "PASS_STRICT_XLV_V2_LEAN", "publication_identity": None, "paper_version": "2.0",
               "lean_version": version, "external_dependencies": pinned, "inputs": before,
               "audited_declarations": audited, "audit_count": len(audited), "warnings_as_errors": True,
               "warning_count": 0, "runtime_receipt_separate_from_retained_evidence": True,
               "scope": "all local proof libraries and all 484 audit targets; only pinned external dependency caches reused"}
    receipt_path.write_text(json.dumps(receipt, indent=2) + "\n", encoding="utf-8", newline="\n")
    print(f"PASS XLV v2: strict workspace build and {len(audited)} axiom audits")


if __name__ == "__main__":
    try:
        main()
    except (OSError, ValueError, KeyError, subprocess.CalledProcessError) as error:
        print(f"FAIL XLV v2 Lean: {error}", file=sys.stderr)
        raise SystemExit(1)

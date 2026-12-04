"""Build the fixed Paper XLVIII proof closure and check its three axiom audits."""

from __future__ import annotations

import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess


PACKAGE = Path(__file__).resolve().parents[1]
ROOT = PACKAGE.parents[1]
LEAN = PACKAGE / "lean"
AUDITS = {"AxiomAudit": 11, "CountingAudit": 6, "SharpDepthAudit": 13}
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}


def require(condition, message):
    if not condition:
        raise ValueError(message)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lake", default=os.environ.get("RIME_LAKE_EXE", "lake"))
    parser.add_argument("--receipt", type=Path)
    args = parser.parse_args()
    output = args.receipt or PACKAGE / "results/lean-replay.v1.json"
    # A failed run must never leave an earlier PASS at the requested receipt path.
    output.unlink(missing_ok=True)
    provenance = json.loads((PACKAGE / "source-provenance.v1.json").read_text(encoding="utf-8"))
    for item in provenance["files"]:
        if "role" not in item:
            require(hashlib.sha256((ROOT / item["path"]).read_bytes()).hexdigest() == item["sha256"],
                    f"source digest drift: {item['path']}")
    lock = json.loads((LEAN / "lake-manifest.json").read_text(encoding="utf-8"))
    for item in lock["packages"]:
        require(item["type"] == "git", "external dependencies must be Git-pinned")
        path = LEAN / ".lake/packages" / item["name"]
        if path.is_dir():
            actual = subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=path, text=True).strip()
            require(actual == item["rev"], f"external revision drift: {item['name']}")
    version = subprocess.check_output([args.lake, "env", "lean", "--version"], cwd=LEAN, text=True)
    require("version 4.33.0," in version and
            "commit d8b18978322de05a8f3dba51ef03cf5461676c17," in version,
            f"unexpected Lean binary: {version.strip()}")
    subprocess.run([args.lake, "build", "Paper48"], cwd=LEAN, check=True)
    audited = []
    for module, count in AUDITS.items():
        targets = re.findall(r"^#print axioms (\S+)$", (LEAN / f"{module}.lean").read_text(), re.M)
        result = subprocess.run([args.lake, "env", "lean", "-DwarningAsError=true", f"{module}.lean"],
                                cwd=LEAN, text=True, capture_output=True, check=True)
        records = re.findall(r"'([^']+)' (?:depends on axioms: \[([^]]*)\]|does not depend on any axioms)",
                             result.stdout)
        require([name for name, _ in records] == targets and len(targets) == count,
                f"unexpected audit declaration set: {module}")
        for name, dependencies in records:
            axioms = sorted(a.strip() for a in dependencies.split(",") if a.strip())
            require(set(axioms) <= ALLOWED, f"unexpected axioms for {name}: {axioms}")
            audited.append({"declaration": name, "axioms": axioms})
        print(f"PASS {module}: {count} declarations", flush=True)
    inputs = [*LEAN.rglob("*.lean"), LEAN / "lakefile.toml", LEAN / "lake-manifest.json",
              LEAN / "lean-toolchain"]
    inputs = [p for p in inputs if ".lake" not in p.relative_to(LEAN).parts]
    receipt = {"status": "PASS_LOCAL_LEAN_REPLAY", "publication_identity": None,
               "lean_version": version.strip(), "external_dependencies": lock["packages"],
               "inputs": {p.relative_to(ROOT).as_posix(): hashlib.sha256(p.read_bytes()).hexdigest()
                          for p in sorted(inputs)}, "audited_declarations": audited,
               "audit_count": len(audited),
               "scope": "Paper XLVIII proof sources rebuilt; pinned external dependency caches may be reused"}
    output.parent.mkdir(parents=True, exist_ok=True)
    output.write_text(json.dumps(receipt, indent=2) + "\n", encoding="utf-8", newline="\n")
    print(f"PASS Paper XLVIII Lean: {len(audited)} audited declarations")


if __name__ == "__main__":
    main()

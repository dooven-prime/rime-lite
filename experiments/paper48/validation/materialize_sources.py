"""Extract the selected Paper XLVIII inputs without changing their bytes."""

from __future__ import annotations

import argparse
import hashlib
import json
from pathlib import Path
import re
import subprocess


ROOT = Path(__file__).resolve().parents[3]
PACKAGE = ROOT / "experiments/paper48"
UPSTREAM = "364d088753a736b0bee7fa59492eb7cd7b031326"
SOURCE = "experiments/exploratory/history_context_algebra"
ROOTS = (
    "experiments/fusion_log_compression/lean/upstream/",
    "experiments/fusion_log_compression/lean/",
    "experiments/fusion_log_compression/lean_m4/",
    "experiments/fusion_log_compression/lean_m4c/",
    "experiments/fusion_log_compression/lean_m4d/",
    "experiments/fusion_log_compression/lean_m5/",
)
CONTROLS = ("order_sensitivity", "summary_composition", "consumer_contexts",
            "circular_log_quotients", "two_packet_depth")


def git(*args):
    return subprocess.check_output(["git", *args], cwd=ROOT)


def imports(raw):
    return re.findall(r"^import\s+(\S+)", raw.decode("utf-8-sig"), re.M)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("research_root", type=Path)
    args = parser.parse_args()
    research = args.research_root.resolve()
    entries = []

    def save(destination, raw, source, commit=None):
        path = ROOT / destination
        if path.exists() and path.read_bytes() != raw:
            raise ValueError(f"refusing to overwrite edited candidate: {destination}")
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_bytes(raw)
        entries.append({"path": destination, "source_path": source,
                        "source_commit": commit,
                        "sha256": hashlib.sha256(raw).hexdigest()})

    paper_source = "papers/unnumbered/history_context_algebra/MANUSCRIPT.md"
    save("papers/paper48/Paper XLVIII.md", (research / paper_source).read_bytes(), paper_source)
    for name in CONTROLS:
        for suffix in (f"{name}.py", f"tests/test_{name}.py"):
            save(f"experiments/paper48/controls/{suffix}",
                 (research / SOURCE / suffix).read_bytes(), f"{SOURCE}/{suffix}")
    for suffix in ("tests/conftest.py", "LICENSE.aigc-lite"):
        save(f"experiments/paper48/controls/{suffix}",
             (research / SOURCE / suffix).read_bytes(), f"{SOURCE}/{suffix}")

    local = {}
    for path in sorted((research / SOURCE / "lean").glob("*.lean")):
        raw = path.read_bytes()
        local[path.stem] = raw
        save(f"experiments/paper48/lean/{path.name}", raw, f"{SOURCE}/lean/{path.name}")

    paths = git("ls-tree", "-r", "--name-only", UPSTREAM, "--", *ROOTS).decode().splitlines()
    upstream = {}
    for path in paths:
        if not path.endswith(".lean"):
            continue
        prefix = next(root for root in ROOTS if path.startswith(root))
        module = path[len(prefix):-5].replace("/", ".")
        upstream[module] = path
    pending = [m for raw in local.values() for m in imports(raw)]
    visited = set(local)
    while pending:
        module = pending.pop()
        if module in visited:
            continue
        visited.add(module)
        if module not in upstream:
            if module.split(".")[0] not in {"Mathlib", "Batteries", "Aesop", "Qq", "Lean", "Std", "Init"}:
                raise ValueError(f"unresolved Lean dependency: {module}")
            continue
        path = upstream[module]
        raw = git("show", f"{UPSTREAM}:{path}")
        save(f"experiments/paper48/lean/{module.replace('.', '/')}.lean", raw, path, UPSTREAM)
        pending.extend(imports(raw))

    # The edited reader has separate provenance; extracted proof/control bytes stay fixed.
    entries[0]["role"] = "editorial_baseline_not_a_candidate_byte_lock"
    manifest = {"schema": "paper48-source-provenance-v1", "publication_identity": None,
                "upstream_tag": "fusion-log-m5-source-v1.0", "upstream_commit": UPSTREAM,
                "local_source_status": "unpublished research inputs; no Git commit asserted",
                "files": sorted(entries, key=lambda item: item["path"])}
    output = PACKAGE / "source-provenance.v1.json"
    output.write_text(json.dumps(manifest, indent=2) + "\n", encoding="utf-8", newline="\n")
    print(f"Extracted {len(local)} local Lean modules and "
          f"{sum(e['source_commit'] is not None for e in entries)} upstream modules.")


if __name__ == "__main__":
    main()

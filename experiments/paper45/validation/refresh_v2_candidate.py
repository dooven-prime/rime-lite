"""Explicitly refresh an unpublished XLV v2 candidate after local acceptance."""

from __future__ import annotations

import argparse
import json
from pathlib import Path
import shutil
import subprocess
import sys

from validate_v2_candidate import MANIFEST, PACKAGE, ROOT, inventory, read_json, sha, validate, check_lean_receipt
from verify_v2_companion import CONTROL_PROVENANCE, MANIFEST as COMPANION_MANIFEST, make_control_provenance, make_manifest


def write_json(path, value):
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(json.dumps(value, indent=2) + "\n", encoding="utf-8", newline="\n")


def source_provenance():
    path = ROOT / PACKAGE / "source-provenance.v2.json"
    provenance = read_json(path)
    entries = {row["path"]: row for row in provenance["files"]}
    lean = ROOT / PACKAGE / "lean"
    actual = {p.relative_to(ROOT).as_posix(): p for p in lean.rglob("*.lean")
              if ".lake" not in p.relative_to(lean).parts}
    if not set(entries) <= set(actual):
        raise ValueError("a previously imported source was removed")
    for relative, source in actual.items():
        digest = sha(source)
        if relative not in entries:
            entries[relative] = {"path": relative, "source_path": None, "source_tag": None,
                                 "source_commit": None, "source_sha256": None,
                                 "role": "v2 package integration and explicit claim audit"}
        row = entries[relative]
        row["sha256"] = digest
        if row.get("source_sha256") and row["source_sha256"] != digest:
            row["adaptation"] = "v2 warning cleanup; prior instance hypotheses retained with explicit compatibility binders"
    provenance["files"] = [entries[key] for key in sorted(entries)]
    write_json(path, provenance)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--sources-only", action="store_true")
    args = parser.parse_args()
    source_provenance()
    if args.sources_only:
        print("Refreshed v2 source provenance; no acceptance or publication claimed")
        return
    runtime = ROOT / "output/paper45-v2"
    proof = read_json(runtime / "lean-replay.run.json")
    check_lean_receipt(proof)
    for relative, digest in proof["inputs"].items():
        if sha(ROOT / relative) != digest:
            raise ValueError(f"proof input changed after acceptance: {relative}")
    reader = read_json(runtime / "reader-build.run.json")
    for relative, digest in reader["inputs"].items():
        if sha(ROOT / relative) != digest:
            raise ValueError(f"reader input changed after build: {relative}")
    control = ROOT / PACKAGE / "controls/joint_radius_control.py"
    finite = json.loads(subprocess.check_output([sys.executable, "-O", "-B", str(control)], text=True))
    results = ROOT / PACKAGE / "results"
    results.mkdir(exist_ok=True)
    shutil.copyfile(runtime / "lean-replay.run.json", results / "lean-replay.v2.json")
    shutil.copyfile(runtime / "reader-build.run.json", results / "reader-build.v2.json")
    write_json(results / "finite-controls.v2.json", finite)
    write_json(ROOT / CONTROL_PROVENANCE, make_control_provenance())
    write_json(ROOT / COMPANION_MANIFEST, make_manifest(ROOT))
    files = sorted(inventory(ROOT))
    manifest = {"schema": "rime.paper45.review-candidate.v2", "paper_version": "2.0",
                "status": "LOCAL_REVIEW_CANDIDATE", "publication_identity": None,
                "formalization_entrypoint": f"{PACKAGE}/FORMALIZATION_MAP.v2.md",
                "separate_archives": {"paper": "papers/paper45/paper45_v2_arxiv.pdf",
                                      "source_manifest": COMPANION_MANIFEST},
                "intended_content_tag": "paper45-v2.0", "independent_network_cold_mathlib_claimed": False,
                "historical_v1_tag": "paper45-v1.0", "historical_v1_commit": "4d9aaa31a9062c627d7655e3f2085215fe0a3434",
                "files": {relative: sha(ROOT / relative) for relative in files}}
    write_json(ROOT / MANIFEST, manifest)
    validate()
    print(f"PASS refreshed unpublished XLV v2 candidate: {len(files)} bound files")


if __name__ == "__main__":
    main()

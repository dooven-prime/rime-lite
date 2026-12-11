"""Materialize the XLV v2 proof inputs without copying compiled outputs."""

from __future__ import annotations

import argparse
import hashlib
import json
from pathlib import Path
import subprocess


PACKAGE = Path(__file__).resolve().parents[1]
ROOT = PACKAGE.parents[1]
LEAN = PACKAGE / "lean"
INHERITED = {
    "RegisteredAbsorptionChains", "FusionLogCompression", "FusionLogReplay",
    "FusionLogInterpretation", "FusionLogSchedule", "FusionLogEnumeration",
}


def git(*args):
    return subprocess.check_output(["git", *args], cwd=ROOT)


def sha(data):
    return hashlib.sha256(data).hexdigest()


def materialize(relative, data):
    target = LEAN / relative
    if target.exists() and target.read_bytes() != data:
        raise ValueError(f"refusing to overwrite an edited input: {target}")
    target.parent.mkdir(parents=True, exist_ok=True)
    target.write_bytes(data)
    return target.relative_to(ROOT).as_posix()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--research-root", required=True, type=Path)
    args = parser.parse_args()
    research = args.research_root.resolve() / "experiments/exploratory/fusion_log_radius"
    entries = []
    for tag, prefix in (
        ("paper48-v1.0", "experiments/paper48/lean/"),
        ("paper45-v1.0", "experiments/fusion_log_compression/lean_all_r/"),
    ):
        commit = git("rev-parse", f"{tag}^{{commit}}").decode().strip()
        paths = git("ls-tree", "-r", "--name-only", commit, "--", prefix).decode().splitlines()
        for source in paths:
            relative = Path(source[len(prefix):])
            if relative.suffix != ".lean":
                continue
            if tag == "paper48-v1.0" and relative.parts[0].removesuffix(".lean") not in INHERITED:
                continue
            data = git("show", f"{commit}:{source}")
            path = materialize(relative, data)
            entries.append({"path": path, "source_path": source, "source_tag": tag,
                            "source_commit": commit, "source_sha256": sha(data), "sha256": sha(data)})
    for source in sorted([research / "FusionLogEn.lean", *(research / "FusionLogEn").rglob("*.lean")]):
        data = source.read_bytes()
        path = materialize(source.relative_to(research), data)
        entries.append({"path": path,
                        "source_path": "experiments/exploratory/fusion_log_radius/" + source.relative_to(research).as_posix(),
                        "source_tag": None, "source_commit": None,
                        "source_sha256": sha(data), "sha256": sha(data)})
    upstream = git("rev-parse", "paper48-v1.0^{commit}").decode().strip()
    materialize(Path("lean-toolchain"), git("show", f"{upstream}:experiments/paper48/lean/lean-toolchain"))
    lock = json.loads(git("show", f"{upstream}:experiments/paper48/lean/lake-manifest.json"))
    if len(lock["packages"]) != 9 or any(item["type"] != "git" for item in lock["packages"]):
        raise ValueError("expected only the nine pinned external Git dependencies")
    lock["name"] = "paper45_companion"
    materialize(Path("lake-manifest.json"), (json.dumps(lock, indent=2) + "\n").encode())
    provenance = {
        "schema": "rime.paper45.v2-source-provenance.v1", "paper_version": "2.0",
        "publication_identity": None,
        "local_source_status": "unreleased research inputs; no source Git commit invented",
        "dependency_boundary": "one local workspace; only locked external Git packages may be shared",
        "files": sorted(entries, key=lambda row: row["path"]),
    }
    (PACKAGE / "source-provenance.v2.json").write_text(
        json.dumps(provenance, indent=2) + "\n", encoding="utf-8", newline="\n")
    print(f"Materialized {len(entries)} Lean sources; compiled outputs were not copied")


if __name__ == "__main__":
    main()

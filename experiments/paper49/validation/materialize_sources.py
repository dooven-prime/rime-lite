"""Extract selected XLIX research inputs and the byte-exact XLVIII dependency."""

from __future__ import annotations

import argparse
import hashlib
import json
from pathlib import Path
import subprocess


ROOT = Path(__file__).resolve().parents[3]
PACKAGE = ROOT / "experiments/paper49"
RESEARCH = "experiments/exploratory/witness_geometry"
XLVIII = "47894d37dd082e809287d72300c4bf79c53a456f"


def git(*args):
    return subprocess.check_output(["git", *args], cwd=ROOT)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("research_root", type=Path)
    args = parser.parse_args()
    source_root = args.research_root.resolve()
    entries = []

    def save(path, raw, source_path, commit=None, role=None):
        destination = ROOT / path
        if destination.exists() and destination.read_bytes() != raw:
            raise ValueError(f"refusing to overwrite edited candidate: {path}")
        destination.parent.mkdir(parents=True, exist_ok=True)
        destination.write_bytes(raw)
        entry = {"path": path, "source_path": source_path,
                 "source_commit": commit, "sha256": hashlib.sha256(raw).hexdigest()}
        if role:
            entry["role"] = role
        entries.append(entry)

    manuscript = "papers/unnumbered/dynamical_dimension_inflation/MANUSCRIPT.md"
    save("papers/paper49/Paper XLIX.md", (source_root / manuscript).read_bytes(),
         manuscript, role="editorial_baseline_not_a_candidate_byte_lock")
    for path in sorted((source_root / RESEARCH / "lean").rglob("*.lean")):
        relative = path.relative_to(source_root / RESEARCH / "lean")
        if ".lake" not in relative.parts:
            save(f"experiments/paper49/lean/{relative.as_posix()}", path.read_bytes(),
                 path.relative_to(source_root).as_posix())
    for name in ("lakefile.toml", "lake-manifest.json", "lean-toolchain"):
        path = source_root / RESEARCH / "lean" / name
        save(f"experiments/paper49/lean/{name}", path.read_bytes(),
             path.relative_to(source_root).as_posix())
    for name in ("local_restriction.py", "replay_local_restriction.py"):
        path = source_root / RESEARCH / name
        save(f"experiments/paper49/controls/{name}", path.read_bytes(),
             path.relative_to(source_root).as_posix())
    prefix = "experiments/paper48/lean/"
    paths = git("ls-tree", "-r", "--name-only", XLVIII, "--", prefix).decode().splitlines()
    for source in paths:
        if source.endswith(".lean") or source[len(prefix):] in {
                "lakefile.toml", "lake-manifest.json", "lean-toolchain"}:
            save("experiments/paper49/lean/upstream/paper48/" + source[len(prefix):],
                 git("show", f"{XLVIII}:{source}"), source, XLVIII)
    raw_control = "experiments/paper48/controls/circular_log_quotients.py"
    save("experiments/paper49/controls/upstream/circular_log_quotients.py",
         git("show", f"{XLVIII}:{raw_control}"), raw_control, XLVIII)
    provenance = {
        "schema": "paper49-source-provenance-v1", "publication_identity": None,
        "upstream_release": "paper48-v1.0", "upstream_commit": XLVIII,
        "mathematical_routing_owner": {
            "release": "paper45-v1.0", "commit": "4d9aaa31a9062c627d7655e3f2085215fe0a3434",
            "doi": "10.5281/zenodo.24187197"},
        "local_source_status": "unpublished research inputs; no Git commit asserted",
        "files": sorted(entries, key=lambda entry: entry["path"]),
    }
    (PACKAGE / "source-provenance.v1.json").write_text(
        json.dumps(provenance, indent=2) + "\n", encoding="utf-8", newline="\n")
    print(f"Extracted {len(entries)} source/configuration inputs without changing their bytes.")


if __name__ == "__main__":
    main()

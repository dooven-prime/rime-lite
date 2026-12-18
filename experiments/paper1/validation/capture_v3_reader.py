"""Explicitly record edited, unpublished reader inputs without refreshing proofs."""

from __future__ import annotations

import json
from pathlib import Path

from import_v3_sources import MANIFEST, PACKAGE, ROOT, digest, require, source_mapping


def main():
    path = ROOT / MANIFEST
    record = json.loads(path.read_bytes())
    require(record["status"] == "LOCAL_PREPARATION_NOT_RELEASE_CANDIDATE" and
            record["publication_identity"] is None, "only unpublished preparation metadata can be edited")
    files = record["files"]
    manuscript = "papers/paper1/Paper I.md"
    if manuscript in files:
        origin = files.pop(manuscript)
        record["manuscript_origin"] = {
            "source_path": origin["source_path"], "source_git_commit": None,
            "source_sha256": origin["source_sha256"],
            "initial_import_sha256": origin["sha256"],
            "initial_path_substitutions": origin["path_substitutions"],
        }
    notes = []
    for relative in tuple(files):
        if not relative.startswith(f"{PACKAGE}/review/source-notes/"):
            continue
        original = files.pop(relative)
        if (ROOT / relative).exists():
            require(digest((ROOT / relative).read_bytes()) == original["sha256"],
                    f"source note changed before consolidation: {relative}")
        notes.append({
            "source_path": original["source_path"], "source_sha256": original["source_sha256"],
            "disposition": "Scope consolidated in experiments/paper1/README.md; source note not distributed.",
        })
    if notes:
        record["omitted_source_notes"] = notes
    require(set(files) == set(source_mapping()), "unexpected proof/provenance inventory")
    for relative, row in files.items():
        require(digest((ROOT / relative).read_bytes()) == row["sha256"] == row["source_sha256"],
                f"refusing to refresh changed proof/provenance input: {relative}")
    reader_paths = (
        manuscript, "papers/paper1/references-v3.bib", f"{PACKAGE}/reader-profile.v3.json",
        f"{PACKAGE}/validation/build_v3_reader.py",
        "figures/paper1/render.py", "figures/style.py", f"{PACKAGE}/results/figure_data.json",
        "figures/paper1/fig1_spectral_collapse_v3.pdf",
        "figures/paper1/fig1_spectral_collapse_v3.png",
    )
    record["reader_inputs"] = {relative: digest((ROOT / relative).read_bytes()) for relative in reader_paths}
    record["reader_status"] = "LOCAL_READER_SOURCES_RECORDED"
    record["scope"][0] = "Unchanged research proof sources and edited reader inputs have separate identities."
    record["scope"][2] = "No matching full-group upper bound or SOS result is imported."
    path.write_text(json.dumps(record, indent=2, ensure_ascii=True) + "\n", encoding="utf-8", newline="\n")
    print(f"Recorded {len(reader_paths)} reader inputs; all {len(files)} proof/provenance digests unchanged")


if __name__ == "__main__":
    main()

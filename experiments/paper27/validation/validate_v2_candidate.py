"""Verify the fixed reader pair and replay inputs for Paper XXVII v2."""

from __future__ import annotations

import argparse
import hashlib
import json
from pathlib import Path
import re
import subprocess
import sys


PACKAGE = Path(__file__).resolve().parents[1]
ROOT = PACKAGE.parents[1]
LEAN = PACKAGE / "lean"
CANDIDATE = PACKAGE / "results/candidate.v2.json"
SCHEMA = "rime.paper27.reader-candidate.v2"
TAG = "paper27-v2.0"
URL_ROOT = f"https://github.com/dooven-prime/rime-lite/blob/{TAG}"
MANUSCRIPT = "papers/paper27/Paper XXVII.md"
SUPPLEMENT = "papers/paper27/Five-Cell Elimination Supplement.md"
READER = "papers/paper27/paper27_v2_arxiv.pdf"
SUPPLEMENT_PDF = "papers/paper27/paper27_v2_five_cell_supplement.pdf"
OWNED_INPUTS = {
    MANUSCRIPT,
    SUPPLEMENT,
    "papers/paper27/references-v2.bib",
    "experiments/paper27/reader-profile.v2.json",
    "experiments/paper27/validation/build_v2_reader.py",
    "figures/paper27/fig1_entry_relation_interface_v2.pdf",
    "figures/paper27/render_v2.py",
}
SHARED_INPUTS = {
    "papers/tex/_build.py",
    "papers/tex/_postprocess.py",
    "papers/tex/_clean_hrule.py",
}
V1_MANIFEST_SHA256 = "4b2f3fffa926d0aca1473d56253de9b0463d478fcc64f459ab362762c26f8375"
V28_SOURCES = {
    "Paper28.lean": "1effcdf124256abc2f19c07c9f104bd11d9cc8007435266ae68931d88cf8902a",
    "Paper28/Alignment.lean": "41ae33c296a81fe47cf918f6a2d512be1e0e890548c8301763e374488cc84d88",
    "Paper28/Credit.lean": "43dc051b272a7737add795fa356c6712f5e5280d61befad9be0b3ecbf4c60593",
    "Paper28/Return.lean": "f27e51b993efa744a93c79ca6f2892b3f39af763f26200b17c4b2a5828ed98e8",
}
AUDIT = LEAN / "Paper27AxiomAudit.lean"
AUDIT_COUNT = 212
AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
AUDIT_ROW = re.compile(
    r"^'(Rime\.Paper27\.\S+)' (?:depends on axioms:\s*\[([^\]]*)\]"
    r"|does not depend on any axioms)[^\S\r\n]*$",
    re.M,
)


def require(condition, message):
    if not condition:
        raise ValueError(message)


def sha(path):
    return hashlib.sha256((ROOT / path).read_bytes()).hexdigest()


def verify_v1():
    path = PACKAGE / "release-manifest.json"
    require(sha(path) == V1_MANIFEST_SHA256, "v1 manifest drift")
    for row in json.loads(path.read_bytes())["artifacts"]:
        name = row["path"]
        if name == MANUSCRIPT:
            # The v1 source remains at the published tag; this is the v2 source path.
            continue
        if name == "papers/paper27/paper27_arxiv.pdf":
            name = "papers/paper27/paper27_v1_arxiv.pdf"
        require(sha(name) == row["sha256"], f"historical bytes differ: {name}")


def verify_reader(receipt):
    for field, value in {
        "status": "PASS_LOCAL_PAPER27_V2_READER_BUILD",
        "publication_identity": None,
        "version": "2.0",
        "content_tag": TAG,
        "reader_pdf": READER,
        "reader_tag_url": f"{URL_ROOT}/{READER}",
        "named_statements": 21,
        "proof_blocks": 3,
        "figure_count": 1,
        "bibliography_entries": 18,
    }.items():
        require(receipt[field] == value, f"unexpected reader-build field: {field}")
    companion = receipt["supplement"]
    require(companion["pdf"] == SUPPLEMENT_PDF, "incorrect supplement path")
    require(companion["tag_url"] == f"{URL_ROOT}/{SUPPLEMENT_PDF}", "incorrect supplement URL")
    require(companion["sections"] == [f"S.{i}" for i in range(1, 6)], "supplement section drift")
    rows = companion["table_rows"]
    require(len(rows) == 15 and sum(rows) == 178, "supplement table inventory differs")
    for artifact in (receipt, companion):
        require(artifact["pages"] > 0, "missing PDF page count")
        require(0 <= artifact["max_overfull_pt"] <= 0.5, "recorded PDF layout overflow")
    require(sha(READER) == receipt["reader_pdf_sha256"], "reader PDF digest drift")
    require(sha(SUPPLEMENT_PDF) == companion["sha256"], "supplement PDF digest drift")
    for name, url in ((MANUSCRIPT, companion["tag_url"]), (SUPPLEMENT, receipt["reader_tag_url"])):
        require(f"]({url})" in (ROOT / name).read_text(encoding="utf-8"), f"missing tag link: {name}")
    inputs = receipt["inputs"]
    require(set(inputs) == OWNED_INPUTS | SHARED_INPUTS, "reader input inventory differs")
    for name, digest in inputs.items():
        require(re.fullmatch(r"[0-9a-f]{64}", digest), f"invalid build digest: {name}")
        # The shared TeX hashes describe the recorded build, not future shared edits.
        if name in OWNED_INPUTS:
            require(sha(name) == digest, f"reader input digest drift: {name}")


def replay_inputs():
    vendored = LEAN / "vendor/paper28"
    vendor_sources = sorted(vendored.rglob("*.lean"))
    vendor_bytes = {path.relative_to(vendored).as_posix(): sha(path) for path in vendor_sources}
    require(vendor_bytes == V28_SOURCES, "vendored XXVIII v1 sources differ")
    files = [
        *LEAN.glob("*.lean"),
        *(LEAN / "Paper27").rglob("*.lean"),
        *vendor_sources,
        *(LEAN / name for name in ("lakefile.toml", "lake-manifest.json", "lean-toolchain")),
        PACKAGE / "shortest_exit_fiber_replay.py",
        PACKAGE / "shortest_exit_fiber_affine.py",
        PACKAGE / "results/shortest_exit_fiber_replay.json",
        PACKAGE / "BRIDGE_CONTRACT.v2.md",
        PACKAGE / "FORMALIZATION_MAP.v2.md",
        Path(__file__).resolve(),
    ]
    return {path.relative_to(ROOT).as_posix(): sha(path) for path in sorted(files)}


def audit_summary(path):
    source = AUDIT.read_text(encoding="utf-8")
    expected = re.findall(r"^#print axioms (Rime\.Paper27\.\S+)$", source, re.M)
    require(len(expected) == len(set(expected)) == AUDIT_COUNT, "expected 212 distinct audit targets")
    actual = {}
    log = path.read_text(encoding="utf-8-sig")
    end = 0
    for record in AUDIT_ROW.finditer(log):
        unexpected = log[end:record.start()].strip()
        require(not unexpected, f"unexpected Lean output: {unexpected}")
        end = record.end()
        name, text = record.groups()
        used = {axiom.strip() for axiom in (text or "").split(",") if axiom.strip()}
        require(name not in actual, f"duplicate audit row: {name}")
        require(used <= AXIOMS, f"nonstandard axioms for {name}: {sorted(used - AXIOMS)}")
        actual[name] = sorted(used)
    require(not log[end:].strip(), f"unexpected Lean output: {log[end:].strip()}")
    require(list(actual) == expected, "axiom output does not match the declared targets in order")
    canonical = json.dumps(actual, ensure_ascii=False, sort_keys=True, separators=(",", ":"))
    return {"declarations": AUDIT_COUNT, "sha256": hashlib.sha256(canonical.encode()).hexdigest()}


def replay_controls():
    commands = (
        ("shortest_exit_fiber_replay.py",),
        (
            "validation/validate_n7_extremal_negative_cell_exhaustion.py",
            str(PACKAGE / "results/single_defect_n7_extremal_negative_cell_exhaustion_v1.json"),
            "--replay",
        ),
    )
    for script, *args in commands:
        subprocess.run(
            [sys.executable, "-O", "-B", str(PACKAGE / script), *args],
            cwd=ROOT, check=True, timeout=180,
        )
    print("PASS Paper XXVII v2 shortest-exit and inherited five-cell replays")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--record-reader-build", type=Path, help="record after a local build and audit")
    parser.add_argument("--audit-log", type=Path)
    parser.add_argument("--replay", action="store_true")
    args = parser.parse_args()
    try:
        verify_v1()
        inputs = replay_inputs()
        if args.record_reader_build:
            require(args.audit_log and not args.replay, "recording needs a fresh audit and no replay flag")
            receipt = json.loads(args.record_reader_build.read_bytes())
            verify_reader(receipt)
            candidate = {
                "schema": SCHEMA,
                "reader_build": receipt,
                "replay_inputs": inputs,
                "axiom_audit": audit_summary(args.audit_log),
            }
            CANDIDATE.write_text(json.dumps(candidate, indent=2) + "\n", encoding="utf-8", newline="\n")
            print(f"Recorded {CANDIDATE.relative_to(ROOT).as_posix()}")
        candidate = json.loads(CANDIDATE.read_bytes())
        require(candidate["schema"] == SCHEMA, "unexpected candidate schema")
        verify_reader(candidate["reader_build"])
        locked = candidate["replay_inputs"]
        require(set(locked) == set(inputs), "replay input inventory differs")
        for name, digest in inputs.items():
            require(locked[name] == digest, f"replay input digest drift: {name}")
        print("PASS Paper XXVII v2 reader, supplement, historical bytes, and replay inputs")
        if args.replay:
            replay_controls()
        if args.audit_log:
            require(audit_summary(args.audit_log) == candidate["axiom_audit"], "axiom audit digest drift")
            print(f"PASS Paper XXVII v2 axiom replay ({AUDIT_COUNT} declarations)")
    except (KeyError, OSError, TypeError, ValueError, subprocess.SubprocessError) as error:
        parser.exit(1, f"FAIL Paper XXVII v2 candidate: {error}\n")


if __name__ == "__main__":
    main()

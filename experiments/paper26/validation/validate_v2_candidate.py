"""Validate the Paper XXVI v2 reader and optionally replay its evidence."""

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
SCHEMA = "rime.paper26.reader-candidate.v2"
READER = "papers/paper26/paper26_v2_arxiv.pdf"
OWNED_READER_INPUTS = {
    "papers/paper26/Paper XXVI.md",
    "papers/paper26/references-v2.bib",
    "figures/paper26/v2/fig1_scale_comparison.pdf",
    "experiments/paper26/reader-profile.v2.json",
    "experiments/paper26/validation/build_v2_reader.py",
}
SHARED_BUILD_INPUTS = {
    "papers/tex/_build.py",
    "papers/tex/_postprocess.py",
    "papers/tex/_clean_hrule.py",
}
V1_BYTES = {
    "papers/paper26/paper26_v1_arxiv.pdf": "fbe14856a4458d5982a88d64638fcae628048f80dc7929944d59c89f278613cf",
    "figures/paper26/fig1_deterministic_stochastic_separation.png": "4be08d843eed97baf8e396b3a284bbd94c8d28bfa2cb1e9c9d986e8f29a9aaa2",
    "experiments/paper26/lean/Formalization/TAIII.lean": "82b141cca408a88bfe0f6480a0bd8420e0588ecdc3b68a1fc4c47faf2d7ac7fe",
}
AUDIT_SOURCE = LEAN / "Paper26AxiomAudit.lean"
RETAINED_AUDIT = PACKAGE / "logs/axiom_audit.log"
AUDIT_ROW = re.compile(
    r"'(Rime\.Paper26\.\S+)' (?:depends on axioms: \[([^\]]*)\]"
    r"|does not depend on any axioms)"
)
AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
AUDIT_COUNT = 175


def require(condition, message):
    if not condition:
        raise ValueError(message)


def relative(path):
    return path.relative_to(ROOT).as_posix()


def sha(path):
    return hashlib.sha256((ROOT / path).read_bytes()).hexdigest()


def verify_reader(receipt):
    for field, value in {
        "status": "PASS_LOCAL_PAPER26_V2_READER_BUILD",
        "publication_identity": None,
        "version": "2.0",
        "reader_pdf": READER,
        "named_statements": 24,
        "proof_blocks": 22,
        "figure_count": 1,
        "bibliography_entries": 17,
    }.items():
        require(receipt[field] == value, f"unexpected reader-build field: {field}")
    require(0 <= receipt["max_overfull_pt"] <= 0.5, "reader build recorded a layout overflow")
    inputs = receipt["inputs"]
    require(set(inputs) == OWNED_READER_INPUTS | SHARED_BUILD_INPUTS, "reader input inventory differs")
    # Shared TeX hashes describe the build, not later master checkouts.
    for name, digest in inputs.items():
        require(re.fullmatch(r"[0-9a-f]{64}", digest), f"invalid build digest: {name}")
        if name in OWNED_READER_INPUTS:
            require(sha(name) == digest, f"reader input drift: {name}")
    require(sha(READER) == receipt["reader_pdf_sha256"], "v2 reader digest drift")
    for name, digest in V1_BYTES.items():
        require(sha(name) == digest, f"historical input drift: {name}")


def replay_input_hashes():
    proof_manifest = LEAN / "formalization-manifest.v2.json"
    declared = json.loads(proof_manifest.read_bytes())
    sources = [LEAN / "Paper26V2.lean", *(LEAN / "Formalization").glob("*.lean")]
    require(set(map(relative, sources)) == set(declared["source_files"]), "Lean source inventory differs")
    require(declared["audited_declarations"] == AUDIT_COUNT, "Lean audit count changed")
    files = [
        *sources, AUDIT_SOURCE, proof_manifest,
        *(LEAN / name for name in ("lakefile.toml", "lakefile.v2.toml", "lake-manifest.json", "lean-toolchain")),
        PACKAGE / "review_controls.py",
        PACKAGE / "distance_envelope_replay.py",
        PACKAGE / "results/distance_envelope_replay.json",
        PACKAGE / "validation/render_v2_figure.py",
    ]
    return {relative(path): sha(path) for path in sorted(files)}


def audited_axioms(path):
    source = AUDIT_SOURCE.read_text(encoding="utf-8")
    expected = re.findall(r"^#print axioms (Rime\.Paper26\.\S+)$", source, re.M)
    require(len(expected) == len(set(expected)) == AUDIT_COUNT, "expected 175 distinct audit targets")
    actual = {}
    for line in path.read_text(encoding="utf-8-sig").splitlines():
        if not line.strip():
            continue
        record = AUDIT_ROW.fullmatch(line.strip())
        require(record, f"unexpected Lean output: {line}")
        name, text = record.groups()
        axioms = {axiom.strip() for axiom in (text or "").split(",") if axiom.strip()}
        require(name not in actual, f"duplicate audit row: {name}")
        require(axioms <= AXIOMS, f"nonstandard axioms for {name}: {sorted(axioms - AXIOMS)}")
        actual[name] = axioms
    require(list(actual) == expected, "axiom output does not match the declared targets in order")
    return actual


def replay_controls():
    def run(name):
        # Ignore PYTHONOPTIMIZE: both controls use assertions for exact comparisons.
        process = subprocess.run(
            [sys.executable, "-E", "-B", str(PACKAGE / name)],
            cwd=ROOT, capture_output=True, text=True, timeout=120,
        )
        require(process.returncode == 0, f"{name} failed:\n{process.stderr}")
        return json.loads(process.stdout)

    distance = json.loads((PACKAGE / "results/distance_envelope_replay.json").read_bytes())
    require(run("distance_envelope_replay.py") == distance, "distance-layer replay differs")
    counts = run("review_controls.py")["finite_controls"]
    require(counts == {
        "automata": 745, "synchronizing": 561,
        "pair_endpoint_equalities": 164, "global_endpoint_equalities": 164,
        "cerny_pairs_n3_through_n12": 285, "rare_run_cases_k2_through_k4_r1_through_r6": 18,
        "pattern_waiting_cases": 246,
    }, "independent finite controls differ")
    print("PASS Paper XXVI v2 exact replays (561 synchronizing binary automata, 18 advance/reset cases)")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--record-reader-build", type=Path, help="record a new local candidate from its reader receipt")
    parser.add_argument("--replay", action="store_true")
    parser.add_argument("--audit-log", type=Path)
    args = parser.parse_args()
    try:
        current = replay_input_hashes()
        retained = audited_axioms(RETAINED_AUDIT)
        if args.record_reader_build:
            require(not (args.replay or args.audit_log), "recording is separate from CI replay")
            reader = json.loads(args.record_reader_build.read_bytes())
            verify_reader(reader)
            candidate = {"schema": SCHEMA, "reader_build": reader, "replay_inputs": current}
            CANDIDATE.write_text(json.dumps(candidate, indent=2) + "\n", encoding="utf-8", newline="\n")
            print(f"Recorded {relative(CANDIDATE)}")
        candidate = json.loads(CANDIDATE.read_bytes())
        require(candidate["schema"] == SCHEMA, "unexpected candidate schema")
        verify_reader(candidate["reader_build"])
        locked = candidate["replay_inputs"]
        require(set(locked) == set(current), "replay input inventory differs")
        for path, digest in current.items():
            require(locked[path] == digest, f"replay input digest drift: {path}")
        print("PASS Paper XXVI v2 reader, historical inputs, and replay digests")
        if args.replay:
            replay_controls()
        if args.audit_log:
            require(audited_axioms(args.audit_log) == retained, "runner and retained axiom sets differ")
            print(f"PASS Paper XXVI v2 axiom replay ({AUDIT_COUNT} declarations)")
    except (KeyError, OSError, TypeError, ValueError, subprocess.TimeoutExpired) as error:
        parser.exit(1, f"FAIL Paper XXVI v2 candidate: {error}\n")


if __name__ == "__main__":
    main()

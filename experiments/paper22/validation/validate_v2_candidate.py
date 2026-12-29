"""Check the retained Paper XXII v2 reader and, optionally, a fresh axiom audit."""

import argparse
import hashlib
import json
from pathlib import Path
import re


PACKAGE = Path(__file__).resolve().parents[1]
ROOT = PACKAGE.parents[1]
RECEIPT = PACKAGE / "results/reader-build.v2.json"
AUDIT = PACKAGE / "lean/Paper22AxiomAudit.lean"
READER = "papers/paper22/paper22_v2_arxiv.pdf"
V1_SHA256 = "0afd692acbbad36c5a0b6d2a84370f941c0cd5530d24fc6e10c0ee2937463408"
INHERITED = {
    # Geometry and transition producers from paper22-v1.0.
    "exact_rational_low_deficit.py": "7798fd17a3619d066081f8df60672af4a9034209348783198149b6dd9cc76098",
    "farey_catalan_structure.py": "4226019f2ab3f9080fb11ee88ccea466dd1b5634d24d2f4a4bfd9feccb8e2f5c",
    # Arithmetic follow-up e765776b, outside the v1.0 paper tag.
    "lean/Paper22.lean": "54a2f3f9322ad6ccfc2a0b8076d2a23ae15c074cc17c4156ecb906472e48a546",
    "lean/Paper22/Arithmetic.lean": "0e097a2cb4a3ad80295e9a84f70b820e5978770a10d998cab856787bf809b4c6",
    "lean/Paper22/TypedBridges.lean": "b23a19f5d0c7ca0e7b8b93016a6faf97f90f47ffa9b2d7b9b1be2491a4847c7d",
    "lean/lakefile.toml": "1fc07d7b9c4e8aba55cd93b0d2cc7fb67ce338036ba7b087dbacf0ebb958f7c1",
    "lean/lake-manifest.json": "f84e13f628f319f129e6c3add77553ad5f9e3344c4369e389f14dc1c3a1f9073",
    "lean/lean-toolchain": "302cd63c54178885b89e669f33b38f12f4dd7ae7e5cac537b3203e3768d8fb2b",
}
OWNED_INPUTS = (
    "papers/paper22/Paper XXII.md",
    "papers/paper22/references-v2.bib",
    "experiments/paper22/reader-profile.v2.json",
    "experiments/paper22/validation/build_v2_reader.py",
    "figures/paper22/fig1_reroot_attach_leaf.pdf",
    "figures/paper22/fig2_old_new_stabilization.pdf",
)
SHARED_INPUTS = (
    "papers/tex/_build.py",
    "papers/tex/_postprocess.py",
    "papers/tex/_clean_hrule.py",
)
AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
AUDIT_ROW = re.compile(
    r"'(Rime\.Paper22\.\S+)' (?:depends on axioms:\s*\[([^\]]*)\]"
    r"|does not depend on any axioms)"
)


def require(condition, message):
    if not condition:
        raise ValueError(message)


def sha(path):
    return hashlib.sha256((ROOT / path).read_bytes()).hexdigest()


def verify_reader():
    receipt = json.loads(RECEIPT.read_bytes())
    for field, value in {
        "status": "PASS_LOCAL_PAPER22_V2_READER_BUILD",
        "publication_identity": None,
        "version": "2.0",
        "reader_pdf": READER,
        "named_statements": 23,
        "proof_blocks": 21,
        "figure_count": 2,
        "bibliography_entries": 7,
    }.items():
        require(receipt[field] == value, f"unexpected reader-build field: {field}")
    require(0 <= receipt["max_overfull_pt"] <= 0.5, "reader build recorded a layout overflow")
    digests = receipt["inputs"]
    require(set(digests) == set(OWNED_INPUTS + SHARED_INPUTS), "reader input inventory differs")
    for path, digest in digests.items():
        require(re.fullmatch(r"[0-9a-f]{64}", digest), f"invalid digest: {path}")
    # The shared TeX hashes record the build environment, not a lock on later shared edits.
    for path in OWNED_INPUTS:
        require(sha(path) == digests[path], f"reader input drift: {path}")
    require(sha(READER) == receipt["reader_pdf_sha256"], "v2 reader digest drift")
    require(sha("papers/paper22/paper22_v1_arxiv.pdf") == V1_SHA256, "v1 reader digest drift")
    for path, digest in INHERITED.items():
        require(sha(PACKAGE / path) == digest, f"inherited source drift: {path}")
    print("PASS Paper XXII v2 reader, historical PDF, and inherited inputs")


def verify_audit(output, source):
    expected = re.findall(r"^#print axioms (Rime\.Paper22\.\S+)$", source, re.M)
    require(len(expected) == len(set(expected)) == 50, "expected 50 distinct axiom targets")
    actual = []
    for line in output.splitlines():
        if not line.strip():
            continue
        record = AUDIT_ROW.fullmatch(line.strip())
        require(record, f"unexpected Lean output: {line}")
        name, text = record.groups()
        used = {axiom.strip() for axiom in (text or "").split(",") if axiom.strip()}
        require(used <= AXIOMS, f"nonstandard axiom in {name}: {sorted(used - AXIOMS)}")
        actual.append(name)
    require(actual == expected, "axiom output does not match the 50 targets in order")
    print("PASS Paper XXII v2 axiom audit (50 declarations, standard axioms only)")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--audit-log", type=Path)
    args = parser.parse_args()
    try:
        verify_reader()
        if args.audit_log:
            verify_audit(args.audit_log.read_text(encoding="utf-8-sig"), AUDIT.read_text(encoding="utf-8"))
    except (KeyError, OSError, TypeError, ValueError) as error:
        parser.exit(1, f"FAIL Paper XXII v2 candidate: {error}\n")


if __name__ == "__main__":
    main()

"""Recompute the bounded local realization checks using the frozen raw executor."""

from __future__ import annotations

import argparse
from contextlib import redirect_stdout
import hashlib
import importlib.util
import io
import json
from pathlib import Path
import sys


PACKAGE = Path(__file__).resolve().parents[1]
ROOT = PACKAGE.parents[1]
CONTROLS = PACKAGE / "controls"
sys.path.insert(0, str(CONTROLS))
from local_restriction import LocalRealization
import replay_local_restriction as replay


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def compute():
    raw_path = CONTROLS / "upstream/circular_log_quotients.py"
    spec = importlib.util.spec_from_file_location("paper49_frozen_raw", raw_path)
    raw = importlib.util.module_from_spec(spec)
    sys.modules[spec.name] = raw
    spec.loader.exec_module(raw)
    results = []
    transcript = io.StringIO()
    for n in (3, 4, 5):
        with redirect_stdout(transcript):
            replay.check(n, raw)
        states = raw._generated(n)
        quotient = {(None if x.rank == 1 else x.placement, x.log) for x in states}
        realization = LocalRealization(n)
        results.append({"n": n, "raw_joint_states": len(states), "quotient_states": len(quotient),
                        "letter_comparisons": 2 * len(quotient), "restriction_blocks": len(realization.blocks),
                        "coordinates": sum(len(b.indices) for b in realization.blocks),
                        "signed_fixture_word_length": 7, "signed_fixture_words": 255})
    inputs = (Path(__file__), raw_path, CONTROLS / "local_restriction.py",
              CONTROLS / "replay_local_restriction.py")
    return {"status": "PASS_FINITE_LOCAL_CONTROLS", "publication_identity": None,
            "scope": "bounded local restriction recovery, letter tables and signed off-code fixtures; not an all-parameter proof",
            "inputs": {p.relative_to(ROOT).as_posix(): digest(p) for p in inputs},
            "cases": results, "transcript": transcript.getvalue().splitlines()}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write-result", action="store_true")
    args = parser.parse_args()
    result = compute()
    path = PACKAGE / "results/local-controls.v1.json"
    if args.write_result:
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text(json.dumps(result, indent=2) + "\n", encoding="utf-8", newline="\n")
    elif result != json.loads(path.read_text(encoding="utf-8")):
        raise ValueError("finite controls disagree with the saved result or source hashes")
    print("\n".join(result["transcript"]))
    print("PASS Paper XLIX bounded local controls")


if __name__ == "__main__":
    main()

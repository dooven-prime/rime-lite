"""Recompute the retained finite controls; optionally save a new fixed result."""

from __future__ import annotations

import argparse
import json
from pathlib import Path
import sys


PACKAGE = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(PACKAGE / "controls"))
import circular_log_quotients as circular
import two_packet_depth as two


def compute():
    return {"scope": "finite consistency checks, not all-parameter proofs",
            "joint_census": [circular.census(n) for n in range(3, 6)],
            "joint_depth": [circular.distinguishing_depth(n) for n in range(3, 8)],
            "two_packet": [two.census(n, check_pairs=n <= 12) for n in range(3, 31)]}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write-result", action="store_true")
    args = parser.parse_args()
    path = PACKAGE / "results/finite-controls.v1.json"
    result = compute()
    if args.write_result:
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text(json.dumps(result, indent=2) + "\n", encoding="utf-8", newline="\n")
    elif result != json.loads(path.read_text(encoding="utf-8")):
        raise ValueError("finite controls disagree with the fixed result")
    print("PASS finite controls: joint census n=3..5; joint depth n=3..7; "
          "two-packet depth n=3..30; pairwise formula n=3..12")


if __name__ == "__main__":
    main()

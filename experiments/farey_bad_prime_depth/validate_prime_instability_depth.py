#!/usr/bin/env python3
"""Validate the finite Farey depth census and compare Paper XXII v2 data."""

from __future__ import annotations

import argparse
import hashlib
import json
import math
from pathlib import Path

from prime_instability_depth import build_result, farey_levels

ROOT = Path(__file__).resolve().parents[2]
RESULT = Path(__file__).resolve().parent / "results" / "kappa_finite_v1.json"
PAPER22 = ROOT / "experiments" / "paper22" / "results" / "sharp_stability_v2.json"
PAPER22_SHA256 = "4db9497ae5db065bc90aab8b105621db43a588ad0effec7a74b7c514d7f0400d"


def replay_root_word(root: str, word: str) -> tuple[int, int]:
    pair = (1, 0) if root == "(1,0)" else (0, 1)
    a, b = pair
    for letter in word:
        if letter == "L":
            a, b = a, a + b
        elif letter == "R":
            a, b = a + b, b
        else:
            raise AssertionError(f"unknown Farey letter {letter}")
    return a, b


def main(paper22_results: Path = PAPER22) -> None:
    paper22_bytes = paper22_results.read_bytes()
    if hashlib.sha256(paper22_bytes).hexdigest() != PAPER22_SHA256:
        raise ValueError("Paper XXII results do not match the v2.0 release")

    retained = json.loads(RESULT.read_text(encoding="utf-8"))
    scope = retained["scope"]
    expected = build_result(scope["max_depth"], scope["prime_cutoff"])
    if retained != expected:
        raise AssertionError("retained finite census differs from exact replay")

    levels = farey_levels(scope["max_depth"])
    record_by_prime = {row["prime"]: row for row in retained["records"]}
    for row in retained["records"]:
        prime = row["prime"]
        witness = row["witness"]
        pair = tuple(witness["pair"])
        if replay_root_word(witness["root"], witness["word"]) != pair:
            raise AssertionError(f"invalid path witness for p={prime}")
        if math.gcd(*pair) != 1 or len(witness["word"]) != row["kappa"]:
            raise AssertionError(f"nonprimitive or wrong-depth witness for p={prime}")
        value = pair[0] if witness["coordinate"] == "a" else pair[1]
        if value != witness["value"] or value <= 0 or value % prime != 0:
            raise AssertionError(f"bad divisible-coordinate witness for p={prime}")
        for earlier in levels[: row["kappa"]]:
            if any(a > 0 and a % prime == 0 or b > 0 and b % prime == 0 for a, b in earlier):
                raise AssertionError(f"nonminimal first depth for p={prime}")

    paper22 = json.loads(paper22_bytes)
    for row in paper22["rows"]:
        depth = row["k"]
        if depth > scope["max_depth"]:
            continue
        spectrum = sorted(
            {coordinate for a, b in levels[depth] for coordinate in (a, b) if coordinate > 0}
        )
        if spectrum != row["internal_det_spectrum"]:
            raise AssertionError(f"Paper XXII coordinate spectrum differs at k={depth}")
        finite_bad = sorted(
            p for p, record in record_by_prime.items() if record["kappa"] <= depth
        )
        if finite_bad != row["bad_primes"]:
            raise AssertionError(f"Paper XXII bad-prime set differs at k={depth}")

    print(
        "PASS: witness paths and minimal depths replay exactly; "
        "Farey spectra and cumulative bad-prime sets agree with Paper XXII v2"
    )


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--paper22-results",
        type=Path,
        default=PAPER22,
        help="path to sharp_stability_v2.json from the Paper XXII v2.0 release",
    )
    args = parser.parse_args()
    if not args.paper22_results.is_file():
        parser.error(
            f"Paper XXII v2.0 result not found: {args.paper22_results}; "
            "pass --paper22-results with the released file's path"
        )
    main(args.paper22_results)

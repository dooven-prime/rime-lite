#!/usr/bin/env python3
"""Exact finite census of first bad-prime depths in the positive Farey tree.

This is an independent exploratory enumerator. It does not import Paper XXII
code; its output can be cross-checked against the published v2 finite replay.
"""

from __future__ import annotations

import argparse
import json
from math import isqrt
from pathlib import Path
from typing import Any


def primes_upto(limit: int) -> list[int]:
    if limit < 2:
        return []
    sieve = bytearray(b"\x01") * (limit + 1)
    sieve[0:2] = b"\x00\x00"
    for p in range(2, isqrt(limit) + 1):
        if sieve[p]:
            start = p * p
            sieve[start : limit + 1 : p] = b"\x00" * (((limit - start) // p) + 1)
    return [p for p in range(2, limit + 1) if sieve[p]]


def fibonacci_through(index: int) -> list[int]:
    values = [0, 1]
    while len(values) <= index:
        values.append(values[-1] + values[-2])
    return values


def farey_levels(max_depth: int) -> list[dict[tuple[int, int], tuple[str, str]]]:
    """Return exact levels; each pair stores a deterministic root and word."""
    levels: list[dict[tuple[int, int], tuple[str, str]]] = [
        {(1, 0): ("(1,0)", ""), (0, 1): ("(0,1)", "")}
    ]
    for _depth in range(max_depth):
        next_level: dict[tuple[int, int], tuple[str, str]] = {}
        for (a, b), (root, word) in levels[-1].items():
            for letter, child in (("L", (a, a + b)), ("R", (a + b, b))):
                candidate = (root, word + letter)
                previous = next_level.get(child)
                if previous is None or candidate < previous:
                    next_level[child] = candidate
        levels.append(next_level)
    return levels


def prime_divisors(value: int, prime_set: set[int]) -> list[int]:
    """Return prime divisors up to the requested census cutoff."""
    remaining = value
    out: list[int] = []
    divisor = 2
    while divisor * divisor <= remaining:
        if remaining % divisor == 0:
            if divisor in prime_set:
                out.append(divisor)
            while remaining % divisor == 0:
                remaining //= divisor
        divisor += 1 if divisor == 2 else 2
    if remaining > 1 and remaining in prime_set:
        out.append(remaining)
    return out


def fibonacci_floor_depth(prime: int) -> int:
    values = fibonacci_through(3)
    depth = 1
    while values[depth + 1] < prime:
        depth += 1
        values = fibonacci_through(depth + 1)
    return depth


def build_result(max_depth: int = 16, prime_cutoff: int = 1000) -> dict[str, Any]:
    if max_depth < 1 or prime_cutoff < 2:
        raise ValueError("max_depth must be positive and prime_cutoff at least 2")

    primes = primes_upto(prime_cutoff)
    prime_set = set(primes)
    levels = farey_levels(max_depth)
    first: dict[int, tuple[int, tuple[str, str], tuple[int, int], str, int]] = {}

    for depth, level in enumerate(levels[1:], start=1):
        candidates: dict[int, tuple[tuple[str, str], tuple[int, int], str, int]] = {}
        for pair, route in level.items():
            for coordinate_name, value in (("a", pair[0]), ("b", pair[1])):
                if value <= 0:
                    continue
                for prime in prime_divisors(value, prime_set):
                    candidate = (route, pair, coordinate_name, value)
                    if prime not in candidates or candidate < candidates[prime]:
                        candidates[prime] = candidate
        for prime, (route, pair, coordinate_name, value) in candidates.items():
            first.setdefault(prime, (depth, route, pair, coordinate_name, value))

    records = []
    for prime in primes:
        hit = first.get(prime)
        if hit is None:
            continue
        depth, (root, word), (a, b), coordinate_name, value = hit
        records.append(
            {
                "prime": prime,
                "kappa": depth,
                "fibonacci_floor_depth": fibonacci_floor_depth(prime),
                "fibonacci_excess": depth - fibonacci_floor_depth(prime),
                "witness": {
                    "root": root,
                    "word": word,
                    "pair": [a, b],
                    "coordinate": coordinate_name,
                    "value": value,
                },
            }
        )

    histogram: dict[str, int] = {}
    excess_histogram: dict[str, int] = {}
    for record in records:
        key = str(record["kappa"])
        histogram[key] = histogram.get(key, 0) + 1
        excess = str(record["fibonacci_excess"])
        excess_histogram[excess] = excess_histogram.get(excess, 0) + 1

    return {
        "schema": "rime.exploratory.farey-bad-prime-depth.v1",
        "status": "exact finite enumeration; not an all-prime theorem",
        "conventions": {
            "depth_zero_roots": [[1, 0], [0, 1]],
            "left_move": "(a,b) -> (a,a+b)",
            "right_move": "(a,b) -> (a+b,b)",
            "kappa_depth": "number of moves; corresponds to V_(k+1) in Paper XXII v2",
        },
        "scope": {"max_depth": max_depth, "prime_cutoff": prime_cutoff},
        "summary": {
            "primes_checked": len(primes),
            "primes_hit_by_max_depth": len(records),
            "primes_not_hit_by_max_depth": [p for p in primes if p not in first],
            "depth_histogram": histogram,
            "fibonacci_excess_histogram": excess_histogram,
            "largest_coordinate_at_max_depth": max(max(pair) for pair in levels[-1]),
        },
        "records": records,
    }


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--max-depth", type=int, default=16)
    parser.add_argument("--prime-cutoff", type=int, default=1000)
    parser.add_argument("--out", type=Path)
    args = parser.parse_args()
    payload = json.dumps(build_result(args.max_depth, args.prime_cutoff), indent=2) + "\n"
    if args.out is None:
        print(payload, end="")
    else:
        args.out.parent.mkdir(parents=True, exist_ok=True)
        args.out.write_text(payload, encoding="utf-8")
        print(f"wrote {args.out}")


if __name__ == "__main__":
    main()

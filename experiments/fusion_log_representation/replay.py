"""Replay the finite geometric Fourier controls from raw circular executions."""

import argparse
from collections import Counter, deque
from functools import cache
import json
from math import comb, factorial, gcd
from pathlib import Path


BASELINE = Path(__file__).resolve().parent / "results/geometric-fourier-replay.v1.json"
EXTRA_CASES = ((3, 5, 2), (4, 6, 2), (3, 6, 3), (4, 5, 1))
CASES = tuple((t, max(3, t), s) for t in range(1, 7) for s in range(1, t + 1)) + EXTRA_CASES


@cache
def reachable_by_rank(t, n):
    # A bitmask names a union of initial packets. The fixed fusion ports
    # and resulting union are determined by the two ordered parent masks.
    seed = (), tuple(1 << q if q < t else 0 for q in range(n))
    ranks = {s: set() for s in range(1, t + 1)}
    ranks[t].add(seed)
    pending = deque([seed])
    while pending:
        log, placement = pending.popleft()
        left, right, *others = placement
        fused = left != 0 and right != 0
        collapsed_log = log + ((left, right),) if fused else log
        successors = (
            (log, placement[-1:] + placement[:-1]),
            (collapsed_log, (left | right, 0, *others)),
        )
        for successor in successors:
            layer = ranks[t - len(successor[0])]
            if successor not in layer:
                layer.add(successor)
                pending.append(successor)
    return ranks


def orbit_stabilizers(observations, t, n):
    """Count geometric orbits by stabilizer, directly from the action."""
    mask = (1 << t) - 1

    @cache
    def shift(packet, r):
        return ((packet << r) | (packet >> (t - r))) & mask

    remaining = set(observations)
    types = Counter()
    while remaining:
        log, placement = next(iter(remaining))
        orbit = set()
        stabilizer = []
        for r in range(t):
            rotated_log = tuple((shift(left, r), shift(right, r)) for left, right in log)
            renamed = tuple(shift(packet, r) for packet in placement)
            for k in range(n):
                target = rotated_log, renamed[-k:] + renamed[:-k]
                orbit.add(target)
                if target == (log, placement):
                    stabilizer.append((r, k))
        if not orbit <= remaining or len(orbit) * len(stabilizer) != t * n:
            raise ValueError("raw prefix observations do not form the expected geometric orbits")
        remaining.difference_update(orbit)
        types[tuple(stabilizer)] += 1
    return types


def spectrum_from_stabilizers(types, t, n):
    # A character occurs in C[G/H] exactly when its phase is trivial on H.
    return [
        [
            sum(count for stabilizer, count in types.items()
                if all((a * r * n + b * k * t) % (t * n) == 0 for r, k in stabilizer))
            for b in range(n)
        ]
        for a in range(t)
    ]


def divisors(order):
    return (e for e in range(1, order + 1) if order % e == 0)


def mobius(order):
    sign, p = 1, 2
    while p * p <= order:
        if order % p == 0:
            order //= p
            if order % p == 0:
                return 0
            sign = -sign
        p += 1
    return -sign if order > 1 else sign


def endpoint_multiplicity(t, n, s, a, b):
    if s == 1:
        return int(a == 0)
    total = 0
    for order in divisors(gcd(t, n, s)):
        ramanujan = sum(e * mobius(order // e) for e in divisors(order) if (a + b) % e == 0)
        total += s * comb(t // order, s // order) * comb(n // order, s // order) * ramanujan
    value, remainder = divmod(total, t * n)
    if remainder or value < 0:
        raise ValueError(f"invalid closed multiplicity for {(t, n, s, a, b)}")
    return value


def endpoint_character(t, n, s, r, k):
    if s == 1:
        return n * (k == 0)
    order = t // gcd(t, r)
    if r * n == k * t and s % order == 0:
        return s * comb(t // order, s // order) * comb(n // order, s // order)
    return 0


def differences(values):
    return [values[0]] + [new - old for old, new in zip(values, values[1:])]


def case_report(t, n, s):
    d = t - s
    joints = reachable_by_rank(t, n)[s]
    images = [{(log[:j], placement) for log, placement in joints} for j in range(d + 1)]
    dimensions = [len(image) for image in images]
    expected = [
        factorial(t) // (factorial(s) * factorial(d - j)) * s * comb(n, s)
        if s >= 2 else n * factorial(t) // factorial(t - j)
        for j in range(d + 1)
    ]
    if dimensions != expected:
        raise ValueError(f"prefix count mismatch for {(t, n, s)}")

    types = [orbit_stabilizers(image, t, n) for image in images]
    if any(set(layer) != {((0, 0),)} for layer in types[1:]):
        raise ValueError(f"nonfree positive-depth observation for {(t, n, s)}")
    regular = [sum(layer.values()) for layer in types[1:]]
    spectra = [spectrum_from_stabilizers(layer, t, n) for layer in types]
    base = [[endpoint_multiplicity(t, n, s, a, b) for b in range(n)] for a in range(t)]
    if spectra != [base] + [[[m] * n for _ in range(t)] for m in regular]:
        raise ValueError(f"Fourier multiplicity mismatch for {(t, n, s)}")
    if [sum(map(sum, layer)) for layer in spectra] != dimensions:
        raise ValueError(f"Fourier dimension mismatch for {(t, n, s)}")
    increments = [base] + [
        [[new[a][b] - old[a][b] for b in range(n)] for a in range(t)]
        for old, new in zip(spectra, spectra[1:])
    ]
    if any(value < 0 for layer in increments for row in layer for value in row):
        raise ValueError(f"negative increment multiplicity for {(t, n, s)}")

    characters = []
    for r in range(t):
        for k in range(n):
            fixed = [
                sum(count * (t * n // len(stabilizer)) for stabilizer, count in layer.items()
                    if (r, k) in stabilizer)
                for layer in types
            ]
            closed = [endpoint_character(t, n, s, r, k)] + [
                dim if r == k == 0 else 0 for dim in dimensions[1:]
            ]
            if fixed != closed:
                raise ValueError(f"fixed-point character mismatch for {(t, n, s, r, k)}")
            characters.append({
                "r": r, "k": k,
                "observation_characters": fixed,
                "increment_characters": differences(fixed),
            })

    return {
        "t": t, "n": n, "s": s, "d": d,
        "observation_dimensions": dimensions,
        "increment_dimensions": differences(dimensions),
        "positive_depth_regular_multiplicities": regular,
        "base_multiplicities": spectra[0],
        "increment_multiplicities": increments,
        "orbit_controls": [
            {"j": j, "orbits": sum(layer.values()), "stabilizer_types": [
                {"stabilizer": stabilizer, "orbits": count, "orbit_size": t * n // len(stabilizer)}
                for stabilizer, count in sorted(layer.items())
            ]}
            for j, layer in enumerate(types)
        ],
        "geometric_characters": characters,
    }


def build_report():
    return {
        "schema": "fusion-log-geometric-fourier-replay.v1",
        "scope": {
            "start": "t singleton packet tokens in cyclic order at sites 0 through t-1",
            "grid": "t=1..6, n=max(3,t), s=1..t, plus extra cases",
            "extra_cases_t_n_s": EXTRA_CASES,
            "matrix_indexing": "row a, column b",
        },
        "rows": [case_report(*case) for case in CASES],
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--baseline", type=Path, default=BASELINE,
                      help="verify an alternative baseline; default is the retained JSON")
    mode.add_argument("--write-new", type=Path,
                      help="write a regenerated baseline at a new path without overwriting")
    args = parser.parse_args()

    try:
        rendered = json.dumps(build_report(), indent=2, sort_keys=True) + "\n"
        if args.write_new:
            with args.write_new.open("x", encoding="utf-8", newline="\n") as output:
                output.write(rendered)
            print(f"Wrote {len(CASES)} cases to {args.write_new}")
        else:
            if args.baseline.read_text(encoding="utf-8") != rendered:
                raise ValueError(f"baseline differs from the exact replay: {args.baseline}")
            print(f"PASS: {len(CASES)} raw-execution cases, prefix counts and exact Fourier spectra")
    except (OSError, ValueError) as error:
        raise SystemExit(f"FAIL: {error}") from error


if __name__ == "__main__":
    main()

"""Exact Heisenberg fibre distances from integer lifts and area intervals.

This evaluator does not traverse the finite Cayley graph. It enumerates all
horizontal integer endpoints allowed by the length budget, including modular
wrapping. BFS is used only by the independent validation/report command.
"""

from __future__ import annotations

import argparse
from collections import Counter
import hashlib
import json
from math import isqrt
from pathlib import Path
from typing import Dict, Optional, Sequence, Set, Tuple


def ceil_sqrt(value: int) -> int:
    if value < 0:
        raise ValueError("square-root argument must be nonnegative")
    root = isqrt(value)
    return root + (root * root < value)


def area_capacity(a: int, b: int, k: int) -> int:
    """max_(i+j=k) (a+i)(b+j), using the clipped concave quadratic."""
    if min(a, b, k) < 0:
        raise ValueError("a, b, and k must be nonnegative integers")
    midpoint = (b + k - a) // 2
    candidates = {0, k, max(0, min(k, midpoint)), max(0, min(k, midpoint + 1))}
    return max((a + i) * (b + k - i) for i in candidates)


def integer_area_interval(a: int, b: int, budget: int) -> Optional[Tuple[int, int]]:
    """All central coordinates at the signed integer endpoint, length <= L.

    Reflections (x,y,z)->(-x,y,-z) and (x,-y,-z) are alphabet symmetries.
    No reflection changes the specified finite endpoint: its z coordinate is
    transformed along with x and y. The interval is inclusive.
    """
    distance = abs(a) + abs(b)
    if budget < distance:
        return None
    k = (budget - distance) // 2
    aa, bb = abs(a), abs(b)
    capacity = area_capacity(aa, bb, k)
    lo, hi = aa * bb - capacity, capacity
    if (a < 0) != (b < 0):
        return -hi, -lo
    return lo, hi


def _lift_range(modulus: int, residue: int, budget: int):
    # residue + j*m lies in [-L,L], including all nonshortest representatives.
    first = (-budget - residue + modulus - 1) // modulus
    last = (budget - residue) // modulus
    return (residue + j * modulus for j in range(first, last + 1))


def reachable_centres(modulus: int, x: int, y: int, budget: int) -> Set[int]:
    if modulus < 2 or budget < 0:
        raise ValueError("require modulus >= 2 and budget >= 0")
    x, y = x % modulus, y % modulus
    result: Set[int] = set()
    for a in _lift_range(modulus, x, budget):
        remaining = budget - abs(a)
        for b in _lift_range(modulus, y, remaining):
            interval = integer_area_interval(a, b, budget)
            if interval is None:
                continue
            lo, hi = interval
            if hi - lo + 1 >= modulus:
                return set(range(modulus))
            result.update(z % modulus for z in range(lo, hi + 1))
    return result


def fibre_distances(modulus: int, x: int, y: int) -> Dict[int, int]:
    """Exact first budget reaching each centre; no finite-group BFS calls.

    Independent termination budget: a shortest horizontal word followed by
    (XYX^-1Y^-1)^c, with 0 <= c < m, reaches every residue. It is deliberately
    crude; it is not the noncentral-extremum theorem being checked.
    """
    if modulus < 2:
        raise ValueError("modulus must be at least 2")
    x, y = x % modulus, y % modulus
    qdistance = min(x, modulus - x) + min(y, modulus - y)
    result: Dict[int, int] = {}
    for budget in range(qdistance, qdistance + 4 * (modulus - 1) + 1):
        for z in reachable_centres(modulus, x, y, budget):
            result.setdefault(z, budget)
        if len(result) == modulus:
            return result
    raise AssertionError("elementary commutator feasibility budget was exhausted")


def fibre_profile(modulus: int, x: int, y: int) -> dict:
    distances = fibre_distances(modulus, x, y)
    qdistance = min(x % modulus, modulus - x % modulus) + min(y % modulus, modulus - y % modulus)
    frequency = Counter(distance - qdistance for distance in distances.values())
    cumulative = {}
    running = 0
    for excess in range(max(frequency) + 1):
        running += frequency[excess]
        cumulative[str(excess)] = running
    return {
        "quotient_coordinate": [x % modulus, y % modulus],
        "quotient_distance": qdistance,
        "distance_by_centre": [distances[z] for z in range(modulus)],
        "maximum_premium": max(frequency),
        "f_exact_frequency": {str(k): frequency[k] for k in sorted(frequency)},
        "F_cumulative_frequency": cumulative,
    }


def predicted_extremal_fibres(modulus: int) -> Tuple[Set[Tuple[int, int]], int]:
    if modulus < 12:
        raise ValueError("the noncentral classification is declared for m >= 12")
    h = modulus // 2
    k = ceil_sqrt(4 * h)
    axes = {(1, 0), (modulus - 1, 0), (0, 1), (0, modulus - 1)}
    if modulus % 2 == 1 and k * k // 4 == h:
        axes |= {(x, y) for x in (1, modulus - 1) for y in (1, modulus - 1)}
    return axes, 2 * k


def validation_report(minimum: int = 2, maximum: int = 40, profile_maximum: int = 16) -> dict:
    if not 2 <= minimum <= maximum or not minimum <= profile_maximum <= maximum:
        raise ValueError("require 2 <= minimum <= profile_maximum <= maximum")
    if __package__:
        from .finite import bfs, heisenberg_group
    else:
        from finite import bfs, heisenberg_group
    rows = []
    for modulus in range(minimum, maximum + 1):
        distances = bfs(heisenberg_group(modulus)).distance
        amplitudes = {
            (x, y): max(distances[x, y, z] for z in range(modulus))
            - min(x, modulus - x) - min(y, modulus - y)
            for x in range(modulus) for y in range(modulus)
        }
        row = {"modulus": modulus, "elements_bfs_checked": modulus**3}
        if modulus >= 12:
            expected, radius = predicted_extremal_fibres(modulus)
            actual = {v for v, cost in amplitudes.items() if cost == radius - 2}
            if actual != expected or amplitudes[(0, 0)] != radius:
                raise AssertionError("central/next-extremum classification mismatch")
            if any(cost > radius - 2 for v, cost in amplitudes.items() if v != (0, 0)):
                raise AssertionError("nonidentity fibre reached central maximum")
            if any(cost > radius - 4 for v, cost in amplitudes.items() if v != (0, 0) and v not in expected):
                raise AssertionError("unclassified fibre exceeds next lower even budget")
            row.update(
                central_radius=radius,
                noncentral_maximum=radius - 2,
                next_extremal_fibres=[list(v) for v in sorted(actual)],
                classification="PASS_bounded_BFS_not_Lean_classification",
            )
        else:
            row["classification"] = "OUTSIDE_m_ge_12_claim"
        if modulus <= profile_maximum:
            for x in range(modulus):
                for y in range(modulus):
                    predicted = fibre_distances(modulus, x, y)
                    if any(predicted[z] != distances[x, y, z] for z in range(modulus)):
                        raise AssertionError("integer-area algorithm differs from independent BFS")
            row["area_algorithm_profiles_checked"] = modulus * modulus
        rows.append(row)
    return {
        "schema": "qmsg.area-fibre-profiles.v1",
        "research_status": "Computational Observation",
        "scope": "independent finite BFS classification and exact integer-lift algorithm comparison",
        "source_sha256": {
            name: hashlib.sha256(Path(__file__).with_name(name).read_bytes()).hexdigest()
            for name in ("fiber_profiles.py", "finite.py")
        },
        "parameters": {"BFS_moduli_inclusive": [minimum, maximum],
                       "all_fibre_area_algorithm_moduli_inclusive": [minimum, profile_maximum]},
        "moduli": rows,
        "sample_profiles": [fibre_profile(13, 1, 0), fibre_profile(13, 1, 1), fibre_profile(12, 1, 1)],
        "nonclaim": "the Python evaluator is not formally refined to the Lean area theorem or certified as a Lean computation",
    }


def main(argv: Optional[Sequence[str]] = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--min-modulus", type=int, default=2)
    parser.add_argument("--max-modulus", type=int, default=40)
    parser.add_argument("--profile-max-modulus", type=int, default=16)
    parser.add_argument("--output", type=Path)
    args = parser.parse_args(argv)
    report = validation_report(args.min_modulus, args.max_modulus, args.profile_max_modulus)
    serialized = json.dumps(report, sort_keys=True, indent=2, allow_nan=False) + "\n"
    if args.output is None:
        print(serialized, end="")
    else:
        args.output.parent.mkdir(parents=True, exist_ok=True)
        with args.output.open("x", encoding="utf-8") as stream:
            stream.write(serialized)
        print(str(args.output))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())

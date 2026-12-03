"""Four integer lifts and two exact capacities for Heisenberg cost profiles.

The cardinality calculation never enumerates central residues or group words.
The all-lift evaluator and the physical BFS are independent comparison controls.
The four-lift claim is restricted to modulus >= 12.
"""

from __future__ import annotations

import argparse
import hashlib
import json
from pathlib import Path
from typing import Optional, Sequence, Tuple

if __package__:
    from .fiber_profiles import ceil_sqrt, integer_area_interval
else:
    from fiber_profiles import ceil_sqrt, integer_area_interval


def four_intervals(modulus: int, x: int, y: int, budget: int):
    if modulus < 12 or budget < 0:
        raise ValueError("require modulus >= 12 and a nonnegative budget")
    x, y = x % modulus, y % modulus
    result = []
    for a in (x, x - modulus):
        for b in (y, y - modulus):
            interval = integer_area_interval(a, b, budget)
            if interval is not None:
                result.append((a, b, interval))
    return result


def two_capacities(modulus: int, x: int, y: int, budget: int) -> Tuple[int, int]:
    x, y = x % modulus, y % modulus
    capacities = [0, 0]
    for a, b, (lo, hi) in four_intervals(modulus, x, y, budget):
        if lo + hi != a * b or (a * b - x * y) % modulus:
            raise AssertionError("area interval centre is incompatible with the fibre")
        centre_parity = ((a * b - x * y) // modulus) % 2
        capacities[centre_parity] = max(capacities[centre_parity], min(modulus, hi - lo + 1))
    return tuple(capacities)


def reachable_count(modulus: int, x: int, y: int, budget: int) -> int:
    """At-most-budget centre count, with integer arithmetic only."""
    return min(modulus, sum(two_capacities(modulus, x, y, budget)))


def compressed_profile(modulus: int, x: int, y: int) -> dict:
    if modulus < 12:
        raise ValueError("the four-lift theorem requires modulus >= 12")
    x, y = x % modulus, y % modulus
    distance = min(x, modulus - x) + min(y, modulus - y)
    radius = 2 * ceil_sqrt(4 * (modulus // 2))
    cumulative = [reachable_count(modulus, x, y, distance + r) for r in range(radius + 1)]
    if cumulative[-1] != modulus or cumulative != sorted(cumulative):
        raise AssertionError("profile fails monotonicity or certified saturation budget")
    frequency = [cumulative[0]] + [b - a for a, b in zip(cumulative, cumulative[1:])]
    amplitude = next(r for r, count in enumerate(cumulative) if count == modulus)
    return {
        "quotient_coordinate": [x, y],
        "quotient_distance": distance,
        "maximum_premium": amplitude,
        "f_exact_frequency": {str(r): count for r, count in enumerate(frequency) if count},
        "F_cumulative_frequency": {str(r): count for r, count in enumerate(cumulative[:amplitude + 1])},
    }


def validation_report(minimum: int = 12, maximum: int = 30, bfs_maximum: int = 16) -> dict:
    if not 12 <= minimum <= maximum or bfs_maximum < minimum - 1:
        raise ValueError("require 12 <= minimum <= maximum and bfs_maximum >= minimum-1")
    if __package__:
        from .fiber_profiles import reachable_centres
        from .finite import bfs, heisenberg_group
    else:
        from fiber_profiles import reachable_centres
        from finite import bfs, heisenberg_group
    rows = []
    total = physical_checks = 0
    for modulus in range(minimum, maximum + 1):
        radius = 2 * ceil_sqrt(4 * (modulus // 2))
        exact = bfs(heisenberg_group(modulus)).distance if modulus <= bfs_maximum else None
        checked = 0
        for x in range(modulus):
            for y in range(modulus):
                d = min(x, modulus - x) + min(y, modulus - y)
                for budget in range(d, d + radius + 1):
                    all_lifts = reachable_centres(modulus, x, y, budget)
                    four = set()
                    for _, _, (lo, hi) in four_intervals(modulus, x, y, budget):
                        four.update(z % modulus for z in range(lo, hi + 1))
                    count = reachable_count(modulus, x, y, budget)
                    if four != all_lifts or count != len(all_lifts):
                        raise AssertionError((modulus, x, y, budget, "compressed formula mismatch"))
                    if exact is not None:
                        physical = {z for z in range(modulus) if exact[x, y, z] <= budget}
                        if physical != four:
                            raise AssertionError((modulus, x, y, budget, "physical BFS mismatch"))
                        physical_checks += 1
                    checked += 1
        rows.append({"modulus": modulus, "fibre_budgets": checked, "independent_physical_BFS": exact is not None})
        total += checked
    return {
        "schema": "qmsg.four-lift-two-capacity.v1",
        "research_status": "Computational Observation",
        "source_sha256": {name: hashlib.sha256(Path(__file__).with_name(name).read_bytes()).hexdigest()
                          for name in ("compressed_profiles.py", "fiber_profiles.py", "finite.py")},
        "parameters": {"moduli_inclusive": [minimum, maximum], "BFS_max_modulus": bfs_maximum,
                       "budget": "quotient_distance through quotient_distance+kernel_radius, inclusive"},
        "all_lift_comparison_count": total,
        "independent_BFS_comparison_count": physical_checks,
        "moduli": rows,
        "sample_odd_premium_profile": compressed_profile(13, 1, 6),
        "nonclaim": "bounded controls; the Python optimizer is not formally refined to Lean",
    }


def main(argv: Optional[Sequence[str]] = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--min-modulus", type=int, default=12)
    parser.add_argument("--max-modulus", type=int, default=30)
    parser.add_argument("--bfs-max-modulus", type=int, default=16)
    parser.add_argument("--output", type=Path)
    args = parser.parse_args(argv)
    report = validation_report(args.min_modulus, args.max_modulus, args.bfs_max_modulus)
    result = json.dumps(report, sort_keys=True, indent=2, allow_nan=False) + "\n"
    if args.output is None:
        print(result, end="")
    else:
        args.output.parent.mkdir(parents=True, exist_ok=True)
        with args.output.open("x", encoding="utf-8") as stream:
            stream.write(result)
        print(str(args.output))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())

"""Structural shortest-word enumeration in the marked finite Heisenberg group.

Distances use the four actual horizontal lifts. Counts use corner-suffix
coefficients or monotone tape coefficients, not a finite Cayley search.
"""

from collections import defaultdict
from functools import lru_cache
from math import comb

if __package__:
    from .compressed_profiles import four_intervals
    from .marked_suffix_coefficients import corner_suffix_count
else:
    from compressed_profiles import four_intervals
    from marked_suffix_coefficients import corner_suffix_count


def _area_lifts(m, z, lo, hi):
    return range(lo + (z - lo) % m, hi + 1, m)


def _distance(m, x, y, z):
    lo = min(x, m - x) + min(y, m - y)
    # A horizontal representative followed by commutator loops suffices.
    hi = lo + 4 * (m - 1)
    while lo < hi:
        mid = (lo + hi) // 2
        if any(_area_lifts(m, z, a, b) for _, _, (a, b) in four_intervals(m, x, y, mid)):
            hi = mid
        else:
            lo = mid + 1
    return lo


@lru_cache(maxsize=1024)
def _monotone_area_counts(width, north, south):
    states = {(0, 0, 0): 1}
    for x in range(width + 1):
        following = defaultdict(int)
        for (u, v, area), count in states.items():
            for p in range(north - u + 1):
                for q in range(south - v + 1):
                    following[u + p, v + q, area + x * (p - q)] += count * comb(p + q, p)
        states = following
    return {a: count for (u, v, a), count in states.items() if (u, v) == (north, south)}


def geodesic_count(m: int, x: int, y: int, z: int) -> tuple[int, int]:
    """Return (distance, marked shortest-word count), for m >= 12."""
    if m < 12:
        raise ValueError("four-lift enumeration requires m >= 12")
    x, y, z = x % m, y % m, z % m
    length = _distance(m, x, y, z)
    count = 0
    for x0, y0, _ in four_intervals(m, x, y, length):
        a, b = abs(x0), abs(y0)
        residual = length - a - b
        if residual % 2:
            continue
        k = residual // 2
        zz = -z if (x0 < 0) != (y0 < 0) else z
        for u in range(k + 1):
            v = k - u
            i, j = a + u, b + v
            for area in _area_lifts(m, zz, a * b - i * j, i * j):
                if u == 0:
                    count += _monotone_area_counts(a, j, v).get(area, 0)
                elif v == 0:
                    count += _monotone_area_counts(b, i, u).get(a * b - area, 0)
                else:
                    defect = i * j - max(area, a * b - area)
                    count += corner_suffix_count(i, j, defect, a, b)
    return length, count

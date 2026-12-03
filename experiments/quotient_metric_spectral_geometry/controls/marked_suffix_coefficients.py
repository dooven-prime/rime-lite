"""Truncated integer coefficients for marked suffixes of low-defect cycles."""

from functools import lru_cache


def _colour_multiplicities(i, a, x, r):
    # Eastward colours are always present. The open window forbids westward ones.
    return 2 - (x < i - r < x + a), 2 - (x < r < x + a)


def _area_coefficient(i, a, x, degree):
    coeff = [1] + [0] * degree
    for r in range(1, degree + 1):
        north, south = _colour_multiplicities(i, a, x, r)
        for _ in range(north + south):
            for d in range(r, degree + 1):
                coeff[d] += coeff[d - r]
    return coeff[degree]


def _boundary_coefficient(i, a, degree, south_limit):
    if degree <= south_limit:
        # Every recorded south letter costs at least one unit of area.
        return _area_coefficient(i, a, 0, degree)
    coeff = [[0] * (south_limit + 1) for _ in range(degree + 1)]
    coeff[0][0] = 1
    for r in range(1, degree + 1):
        north, south = _colour_multiplicities(i, a, 0, r)
        for _ in range(north):
            for d in range(r, degree + 1):
                for n in range(south_limit + 1):
                    coeff[d][n] += coeff[d - r][n]
        for _ in range(south):
            for d in range(r, degree + 1):
                for n in range(1, south_limit + 1):
                    coeff[d][n] += coeff[d - r][n - 1]
    return sum(coeff[degree])


@lru_cache(maxsize=8192)
def corner_suffix_count(i: int, j: int, defect: int, a: int, b: int) -> int:
    """Count literal W**a S**b cuts, summed over strict low-defect cycles."""
    if not (0 <= defect < min(i, j) and min(a, b) >= 0):
        raise ValueError("require strict low defect and nonnegative suffix counts")
    if a > i or b > j:
        return 0
    if a == 0:
        if b == 0:
            return 2 * (i + j) * _area_coefficient(i, 0, 0, defect)
        # A quarter turn sends south to west and swaps the side lengths.
        return corner_suffix_count(j, i, defect, b, 0)
    count = _boundary_coefficient(i, a, defect, j - b)
    last = min(i - a, defect // b) if b else i - a
    for x in range(1, last + 1):
        count += _area_coefficient(i, a, x, defect - b * x)
    return count

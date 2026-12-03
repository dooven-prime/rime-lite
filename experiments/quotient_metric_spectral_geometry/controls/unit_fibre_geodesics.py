"""Exact distances and shortest marked-word counts in thirteen nearby fibres."""

from math import isqrt


def _height_to_half_perimeter(height: int) -> int:
    return 1 + isqrt(4 * height - 1)


def _capacity(k: int) -> int:
    return k * k // 4


def _lifts(m: int, z: int, lo: int, hi: int) -> range:
    return range(lo + (z - lo) % m, hi + 1, m)


def four_partition_coefficients(limit: int) -> list[int]:
    counts = [1] + [0] * limit
    for _ in range(4):
        for part in range(1, limit + 1):
            for t in range(part, limit + 1):
                counts[t] += counts[t - part]
    return counts


def parity_coefficients(parity: int, limit: int) -> list[int]:
    """B_0 or B_1, using b^2 or b(b-1) for the imbalance."""
    if parity not in (0, 1) or limit < 0:
        raise ValueError("require parity 0 or 1 and nonnegative limit")
    p4 = four_partition_coefficients(limit)
    counts = [0] * (limit + 1)
    b = 0
    while (cost := b * (b + parity)) <= limit:
        # Odd half-perimeter pairs b with -1-b; even pairs b with -b.
        multiplicity = 2 if b or parity else 1
        for t in range(cost, limit + 1):
            counts[t] += multiplicity * p4[t - cost]
        b += 1
    return counts


def _residue(m: int, z: int) -> int:
    if m < 12:
        raise ValueError("nearby-fibre formulas require m >= 12")
    return z % m


def centre_geodesics(m: int, z: int) -> tuple[int, int]:
    """Return (distance, multiplicity) at (0, 0, z)."""
    z = _residue(m, z)
    if z == 0:
        return 0, 1
    h = min(z, m - z)
    k = _height_to_half_perimeter(h)
    cap = _capacity(k)
    counts = parity_coefficients(k % 2, cap - h)
    return 2 * k, 2 * k * sum(counts[cap - abs(a)] for a in _lifts(m, z, -cap, cap))


def axis_geodesics(m: int, z: int) -> tuple[int, int]:
    """Return (distance, multiplicity) on any of the four adjacent axes."""
    z = _residue(m, z)
    if z == 0:
        return 1, 1
    length, count = centre_geodesics(m, z)
    return length - 1, count // 4


def second_axis_geodesics(m: int, z: int) -> tuple[int, int]:
    """Return (distance, multiplicity) on any of the four axes at radius two."""
    z = _residue(m, z)
    h = min(z, m - z)
    if h <= 1:
        return (2, 1) if h == 0 else (4, 2)
    k = _height_to_half_perimeter(h)
    cap = _capacity(k)
    counts = parity_coefficients(k % 2, cap - h)
    twice_count = 0
    for a in _lifts(m, z, -cap, cap):
        t = cap - abs(a)
        twice_count += (k - 2) * counts[t] - 4 * sum(counts[:t])
    return 2 * k - 2, twice_count // 2


def straight_suffix_coefficient(i: int, j: int, defect: int, width: int) -> int:
    """Count W**width cuts of strict low-defect integer cycles."""
    if not (0 <= defect < min(i, j) and width >= 1):
        raise ValueError("require strict low defect and a nonempty west suffix")
    p4 = four_partition_coefficients(defect)
    total = 0
    for start in range(i - width + 1):
        coeffs = p4.copy()
        for column in range(start + 1, start + width):
            for offset in (column, i - column):
                for t in range(defect, offset - 1, -1):
                    coeffs[t] -= coeffs[t - offset]
        total += coeffs[defect]
    return total


def diagonal_geodesics(m: int, z: int) -> tuple[int, int]:
    """Return (distance, multiplicity) at (1, 1, z)."""
    z = _residue(m, z)
    h = min(max(z, 1 - z), 1 - (z - m))
    s = _height_to_half_perimeter(h)
    cap = _capacity(s)
    counts = parity_coefficients(s % 2, cap - h)
    return 2 * s - 2, sum(sum(counts[:cap - max(a, 1 - a) + 1])
                          for a in _lifts(m, z, 1 - cap, cap))

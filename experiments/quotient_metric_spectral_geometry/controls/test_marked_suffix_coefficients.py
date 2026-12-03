"""Independent literal-cycle oracle for the coefficient evaluator."""

from collections import Counter
from functools import lru_cache
import unittest

from marked_suffix_coefficients import corner_suffix_count
from unit_fibre_geodesics import four_partition_coefficients, straight_suffix_coefficient


@lru_cache(maxsize=None)
def _partitions(size, first=1):
    if size == 0:
        return ((),)
    return tuple((r,) + tail for r in range(first, size + 1)
                 for tail in _partitions(size - r, r))


def _corner_tuples(size, colours=4):
    if colours == 1:
        yield from ((p,) for p in _partitions(size))
        return
    for n in range(size + 1):
        for p in _partitions(n):
            for tail in _corner_tuples(size - n, colours - 1):
                yield (p,) + tail


def _literal_counts(i, j, defect):
    counts = Counter()
    suffixes = [(a, b, "W" * a + "S" * b) for a in range(i + 1) for b in range(j + 1)]
    for en, es, wn, ws in _corner_tuples(defect):
        gaps = [""] * (2 * i + 1)
        for r in en:
            gaps[i - r] += "N"
        for r in es:
            gaps[r] += "S"
        for r in wn:
            gaps[i + r] += "N"
        for r in ws:
            gaps[2 * i - r] += "S"
        gaps[i] = "N" * (j - len(en) - len(wn))
        gaps[-1] = "S" * (j - len(es) - len(ws))
        word = "".join(g + h for g, h in zip(gaps, "E" * i + "W" * i)) + gaps[-1]
        doubled = word + word
        for a, b, suffix in suffixes:
            counts[a, b] += sum(doubled.startswith(suffix, k) for k in range(len(word)))
    return counts


class MarkedSuffixCoefficientTests(unittest.TestCase):
    def test_all_suffix_sizes_against_literal_cycles(self):
        for i in range(1, 7):
            for j in range(1, 7):
                for defect in range(min(i, j)):
                    expected = _literal_counts(i, j, defect)
                    for a in range(i + 2):
                        for b in range(j + 2):
                            self.assertEqual(corner_suffix_count(i, j, defect, a, b),
                                             expected[a, b], (i, j, defect, a, b))

    def test_boundary_capacity_is_not_just_area(self):
        self.assertEqual(four_partition_coefficients(2)[2], 14)
        self.assertEqual(corner_suffix_count(3, 4, 2, 1, 3), 11)
        # Increasing j leaves the area and internal-window terms unchanged.
        self.assertEqual(corner_suffix_count(3, 5, 2, 1, 3), 14)

    def test_specializations(self):
        for i in range(2, 11):
            for defect in range(i):
                j = i + 1
                p4 = four_partition_coefficients(defect)
                self.assertEqual(corner_suffix_count(i, j, defect, 1, 1), sum(p4))
                self.assertEqual(corner_suffix_count(i, j, defect, 2, 0),
                                 (i - 1) * p4[-1] - 2 * sum(p4[:-1]))
                for a in range(1, i + 1):
                    self.assertEqual(corner_suffix_count(i, j, defect, a, 0),
                                     straight_suffix_coefficient(i, j, defect, a))


if __name__ == "__main__":
    unittest.main()

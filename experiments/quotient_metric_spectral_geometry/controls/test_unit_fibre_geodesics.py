"""Compare the unit-fibre formulas with actual marked word layers."""

import unittest

from marked_fourier_counts import exact_word_counts
from unit_fibre_geodesics import (
    axis_geodesics, centre_geodesics, diagonal_geodesics, four_partition_coefficients,
    second_axis_geodesics, straight_suffix_coefficient,
)


class UnitFibreGeodesicsTests(unittest.TestCase):
    def test_complete_fibres(self):
        for m in (*range(12, 25), 25, 33, 41):
            with self.subTest(m=m):
                layers = exact_word_counts(m, 20)
                for z in range(m):
                    placements = [((0, 0, z), centre_geodesics(m, z))]
                    placements.extend(((x % m, y % m, z), axis_geodesics(m, z))
                                      for x, y in ((1, 0), (-1, 0), (0, 1), (0, -1)))
                    placements.extend(((x % m, y % m, z), diagonal_geodesics(m, x * y * z))
                                      for x in (-1, 1) for y in (-1, 1))
                    placements.extend(((x % m, y % m, z), second_axis_geodesics(m, z))
                                      for x, y in ((2, 0), (-2, 0), (0, 2), (0, -2)))
                    for point, expected in placements:
                        length = next(i for i, layer in enumerate(layers) if point in layer)
                        self.assertEqual((length, layers[length][point]), expected, (m, point))

    def test_two_area_lifts_and_exceptional_diagonal(self):
        self.assertEqual(centre_geodesics(15, 7), (12, 336))
        self.assertEqual(axis_geodesics(15, 7), (11, 84))
        self.assertEqual(diagonal_geodesics(13, 7), (10, 58))

    def test_second_axis_fixed_count_and_parity_forms_agree(self):
        for m in range(12, 101):
            for z in range(2, m - 1):
                length, count = second_axis_geodesics(m, z)
                k = length // 2 + 1
                cap = k * k // 4
                p4 = four_partition_coefficients(cap - min(z, m - z))
                expected = 0
                for a in (z, z - m):
                    for i in range(1, k):
                        d = i * (k - i) - abs(a)
                        if d >= 0:
                            expected += (i - 1) * p4[d] - 2 * sum(p4[:d])
                self.assertEqual(count, expected, (m, z))

    def test_straight_suffix_windows_on_centre_budget(self):
        for m in (12, 15, 19, 33):
            layers = exact_word_counts(m, 20)
            for z in range(1, m):
                k = centre_geodesics(m, z)[0] // 2
                for a in range(1, k + 1):
                    count = sum(
                        straight_suffix_coefficient(i, k - i, d, a)
                        for lift in (z, z - m)
                        for i in range(1, k)
                        if (d := i * (k - i) - abs(lift)) >= 0
                    )
                    self.assertEqual(layers[2 * k - a].get((a, 0, z), 0), count, (m, a, z))


if __name__ == "__main__":
    unittest.main()

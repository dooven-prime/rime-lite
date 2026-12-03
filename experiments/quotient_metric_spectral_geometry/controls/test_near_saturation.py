"""Integer controls for the near-saturation and first-threshold formulas."""

from math import isqrt
import unittest

from marked_fourier_counts import exact_word_counts


def coloured_partition_counts(limit):
    counts = [1] + [0] * limit
    for _ in range(4):
        for part in range(1, limit + 1):
            for t in range(part, limit + 1):
                counts[t] += counts[t - part]
    return counts


def imbalance_sum(counts, t):
    return sum(counts[t - b * b] * (2 if b else 1)
               for b in range(isqrt(t) + 1))


class NearSaturationTests(unittest.TestCase):
    def test_near_saturation_and_boundary(self):
        for a in range(3, 8):
            with self.subTest(a=a):
                layers = exact_word_counts(2 * a * a, 4 * a)
                p4 = coloured_partition_counts(a)
                for t in range(a + 1):
                    z = a * a - t
                    centre, axis = (0, 0, z), (1, 0, z)
                    distance = 4 * a if t < a else 4 * a - 2
                    multiplicity = (4 * a * (2 if t == 0 else imbalance_sum(p4, t))
                                    if t < a else 2 * distance)
                    for point, length, count in ((centre, distance, multiplicity),
                                                 (axis, distance - 1, multiplicity // 4)):
                        self.assertTrue(all(point not in layer for layer in layers[:length]))
                        self.assertEqual(layers[length][point], count)
                z = a * (a - 1)
                # These layers are two steps above the new shortest length.
                corrected = imbalance_sum(p4, a) + 16 * (a - 1)
                self.assertEqual(layers[4 * a][(0, 0, z)], 4 * a * corrected)
                self.assertEqual(layers[4 * a - 1][(1, 0, z)], a * corrected)

    def test_axis_count_identity_including_wrapping(self):
        for m in range(2, 9):
            layers = exact_word_counts(m, 13)
            for length in range(13):
                for z in range(m):
                    self.assertEqual(layers[length + 1].get((0, 0, z), 0),
                                     4 * layers[length].get((1, 0, z), 0))


if __name__ == "__main__":
    unittest.main()

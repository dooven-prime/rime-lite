"""Exact independent marked-layer comparisons for the structural count."""

import unittest

from geodesic_enumeration import geodesic_count
from marked_fourier_counts import exact_word_counts


class GeodesicEnumerationTests(unittest.TestCase):
    def test_all_group_elements(self):
        for m in (12, 13, 15, 16):
            with self.subTest(m=m):
                shortest = {}
                for length, layer in enumerate(exact_word_counts(m, 22)):
                    for g, count in layer.items():
                        shortest.setdefault(g, (length, count))
                self.assertEqual(len(shortest), m ** 3)
                for g, result in shortest.items():
                    self.assertEqual(geodesic_count(m, *g), result, (m, g))


if __name__ == "__main__":
    unittest.main()

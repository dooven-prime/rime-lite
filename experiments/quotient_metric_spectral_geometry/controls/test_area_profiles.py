"""Independent exact controls for area reachability and marked-word counts."""

from collections import defaultdict
from itertools import product
import unittest

import numpy as np

from fiber_profiles import (area_capacity, fibre_distances, fibre_profile,
                            integer_area_interval, predicted_extremal_fibres,
                            reachable_centres)
from finite import bfs, heisenberg_group, marked_adjacency
from marked_fourier_counts import (central_character_blocks, count_control,
                                   exact_word_counts)


class AreaProfileTests(unittest.TestCase):
    def test_fixed_counts_intervals_independent_word_enumeration(self):
        # Exhaustive marked words, grouped by the entire count tuple.
        for length in range(8):
            observed = defaultdict(set)
            for word in product(range(4), repeat=length):
                counts = tuple(word.count(c) for c in range(4))
                x = y = z = 0
                for c in word:
                    if c == 0:
                        x += 1
                    elif c == 1:
                        x -= 1
                    elif c == 2:
                        y += 1
                        z += x
                    else:
                        y -= 1
                        z -= x
                observed[counts].add(z)
            for (xp, xm, yp, ym), actual in observed.items():
                if xp < xm or yp < ym:
                    continue
                a, b, i, j = xp - xm, yp - ym, xm, ym
                capacity = (a + i) * (b + j)
                self.assertEqual(actual, set(range(a * b - capacity, capacity + 1)))

    def test_capacity_closed_optimization_matches_full_allocation(self):
        for a, b, k in product(range(9), repeat=3):
            self.assertEqual(area_capacity(a, b, k), max((a + i) * (b + k - i) for i in range(k + 1)))

    def test_signed_area_intervals(self):
        for a, b in product(range(-3, 4), repeat=2):
            interval = integer_area_interval(a, b, abs(a) + abs(b))
            self.assertEqual(interval, (min(0, a * b), max(0, a * b)))
        self.assertIsNone(integer_area_interval(3, -2, 4))

    def test_wrapping_is_needed_and_is_included(self):
        for m in range(2, 9):
            distances = bfs(heisenberg_group(m)).distance
            for x in range(m):
                for y in range(m):
                    actual = fibre_distances(m, x, y)
                    self.assertEqual(actual, {z: distances[x, y, z] for z in range(m)})
        # At m=3 the nonshortest integer representative (-2,1) reaches
        # central residue 2 in length 3, whereas (1,1) has area only 0 or 1.
        self.assertEqual(integer_area_interval(1, 1, 3), (0, 1))
        self.assertIn(2, reachable_centres(3, 1, 1, 3))
        self.assertEqual(fibre_distances(3, 1, 1)[2], 3)

    def test_next_extremum_classification_even_odd_and_threshold(self):
        for m in (12, 13, 14, 19, 20, 25):
            exact = bfs(heisenberg_group(m)).distance
            expected, radius = predicted_extremal_fibres(m)
            actual = set()
            for x in range(m):
                for y in range(m):
                    premium = max(exact[x, y, z] for z in range(m)) - min(x, m - x) - min(y, m - y)
                    if (x, y) != (0, 0):
                        self.assertLessEqual(premium, radius - 2)
                    if premium == radius - 2:
                        actual.add((x, y))
            self.assertEqual(actual, expected)

    def test_frequency_and_cumulative_are_distinct(self):
        profile = fibre_profile(13, 1, 1)
        self.assertEqual(sum(profile["f_exact_frequency"].values()), 13)
        self.assertEqual(list(profile["F_cumulative_frequency"].values())[-1], 13)
        self.assertEqual(profile["maximum_premium"], 8)

    def test_marked_counts_match_dense_exact_matrix_powers(self):
        m = 3
        group = heisenberg_group(m)
        adjacency = marked_adjacency(group).astype(object)
        state = np.zeros(m**3, dtype=object)
        state[0] = 1
        for length, layer in enumerate(exact_word_counts(m, 8)):
            self.assertEqual(state.tolist(), [layer.get(v, 0) for v in group.elements])
            self.assertEqual(sum(layer.values()), 4**length)
            state = state @ adjacency

    def test_first_count_and_shortest_word_multiplicity(self):
        group = heisenberg_group(3)
        distances = bfs(group).distance
        hit = {}
        for length, layer in enumerate(exact_word_counts(3, max(distances.values()))):
            for v, number in layer.items():
                hit.setdefault(v, (length, number))
        self.assertEqual({v: h[0] for v, h in hit.items()}, distances)
        self.assertEqual(hit[(0, 0, 0)], (0, 1))
        self.assertEqual(exact_word_counts(2, 1)[1][(1, 0, 0)], 2)

    def test_central_character_block_coefficients_and_inverse(self):
        for m in (2, 3, 4, 5):
            report = count_control(m, 8)
            self.assertLess(report["block_matrix_coefficient_max_residual"], 1e-7)
            self.assertLess(report["inverse_transform_max_residual"], 1e-7)
            self.assertTrue(report["zero_character_quotient_counts_exact"])
        # Hermiticity checks the phase convention at reverse Y edges.
        for matrix in central_character_blocks(5):
            np.testing.assert_allclose(matrix, matrix.conjugate().T, atol=1e-12)


if __name__ == "__main__":
    unittest.main()

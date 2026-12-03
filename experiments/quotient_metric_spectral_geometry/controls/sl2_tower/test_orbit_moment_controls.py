from collections import Counter, defaultdict
from itertools import product
from math import prod
import unittest

from adjoint_metrics import adjoint_metrics
from kernel_half_ball import kernel_profiles_from_half_ball
from orbit_moment_controls import (
    packed_moment, power_sums, recover_weighted_histogram, sufficient_order,
)
from sl2_layers import adjoint_label, kernel_element, marked_layers, shortest_routes


class OrbitMomentTests(unittest.TestCase):
    def test_mod_three_class_intersections_and_orders(self):
        orbits = adjoint_metrics(3)["orbits"]
        expected = {
            "zero": ([1], 1),
            "nilpotent:square": ([2, 2], 2),
            "nilpotent:nonsquare": ([2, 2], 2),
            "nonsplit:2": ([2, 4], 3),
            "split:1": ([2, 2, 8], 5),
        }
        self.assertEqual({k: (row["zero_cost_intersection_sizes"],
                              sufficient_order(row["zero_cost_intersection_sizes"]))
                          for k, row in orbits.items()}, expected)

    def test_actual_first_hit_histograms(self):
        weights = {k: r["zero_cost_intersection_sizes"]
                   for k, r in adjoint_metrics(3)["orbits"].items()}
        profile, _ = kernel_profiles_from_half_ball(3, 5, 13)
        groups = defaultdict(list)
        for t in product(range(3), repeat=3):
            groups[adjoint_label(t, 3)].append(profile[kernel_element(t, 3, 5)])
        for label, records in groups.items():
            first = min(cost for cost, _ in records)
            values = [count if cost == first else 0 for cost, count in records]
            order = sufficient_order(weights[label])
            self.assertEqual(recover_weighted_histogram(weights[label], power_sums(values, order)),
                             Counter(values))

    def test_three_is_sharp_for_abstract_weights_two_four(self):
        a, b = [0, 0, 3, 3, 3, 3], [4, 4, 1, 1, 1, 1]
        self.assertEqual(power_sums(a, 2), power_sums(b, 2))
        self.assertEqual((power_sums(a, 3)[3], power_sums(b, 3)[3]), (108, 132))
        self.assertEqual(recover_weighted_histogram([2, 4], power_sums(a, 3)), Counter(a))
        self.assertEqual(recover_weighted_histogram([2, 4], power_sums(b, 3)), Counter(b))

    def test_four_orders_for_fixed_split_weights(self):
        seen = set()
        for x in range(41):
            for y in range(41):
                for z in range(y, 41):
                    moments = tuple(8 * x**k + 2 * y**k + 2 * z**k for k in range(1, 5))
                    self.assertNotIn(moments, seen)
                    seen.add(moments)
        self.assertEqual(len(seen), 35_301)
        weights = [8, 2, 2]
        self.assertEqual(sufficient_order(weights), 5)
        self.assertEqual(sufficient_order(weights, fixed_weights=True), 4)
        for x, y, z in ((0, 1, 2), (7, 7, 3), (4, 4, 4)):
            values = [x] * 8 + [y] * 2 + [z] * 2
            self.assertEqual(recover_weighted_histogram(weights, power_sums(values, 4),
                                                       fixed_weights=True), Counter(values))

    def test_mixed_moments_recover_the_cross_length_pairing(self):
        a, b = [(2, 0), (2, 1), (3, 1)], [(2, 1), (2, 1), (3, 0)]
        self.assertEqual(sorted(x for x, _ in a), sorted(x for x, _ in b))
        self.assertEqual(sorted(y for _, y in a), sorted(y for _, y in b))
        for pairs, hit in ((a, 2), (b, 3)):
            base = 4
            packed = tuple(packed_moment(pairs, base, k) for k in range(4))
            histogram = recover_weighted_histogram([1, 1, 1], packed)
            self.assertEqual(histogram, Counter(x + base * y for x, y in pairs))
            self.assertEqual({x: n for x, n in histogram.items() if 0 < x < base}, {hit: 1})

    def test_actual_mixed_moments_recover_a_geodesic_layer(self):
        level = 5
        endpoints = [kernel_element(t, 3, 2) for t in product(range(3), repeat=3)
                     if adjoint_label(t, 3) == "nilpotent:nonsquare"]
        layers = list(marked_layers(9, level))
        pairs = [(sum(c.get(g, 0) for c in layers), sum(c.get(g, 0) for c in layers[:-1]))
                 for g in endpoints]
        self.assertTrue(any(previous for _, previous in pairs))
        self.assertTrue(any(current and not previous for current, previous in pairs))
        base = 1 + sum(4 ** t for t in range(level + 1))
        moments = tuple(packed_moment(pairs, base, k) for k in range(3))
        decoded = recover_weighted_histogram([2, 2], moments)
        hit = Counter({packed: n for packed, n in decoded.items() if 0 < packed < base})
        full = shortest_routes(9, 648)
        self.assertEqual(hit, Counter(full[g].multiplicity for g in endpoints
                                     if full[g].length == level))

    def test_actual_word_count_prefix_packs_jointly_from_ordered_mix(self):
        B = 8
        base = 1 + 4**B
        layers = list(marked_layers(9, B))
        tangents = [t for t in product(range(3), repeat=3) if adjoint_label(t, 3) == "split:1"]
        rows = [tuple(layer.get(kernel_element(t, 3, 2), 0) for layer in layers)
                for t in tangents]
        encoded = [sum(value * base**i for i, value in enumerate(row)) for row in rows]
        self.assertEqual(Counter(encoded).total(), 12)
        self.assertGreater(len(set(encoded)), 1)
        for value, row in zip(encoded, rows):
            self.assertEqual(tuple(value // base**i % base for i in range(B + 1)), row)

        for k in range(1, 5):
            from_mixed = sum(base**sum(loc) * sum(prod(row[i] for i in loc) for row in rows)
                             for loc in product(range(B + 1), repeat=k))
            self.assertEqual(from_mixed, sum(value**k for value in encoded))


if __name__ == "__main__":
    unittest.main()

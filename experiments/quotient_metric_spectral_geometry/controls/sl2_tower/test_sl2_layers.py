from collections import Counter, defaultdict
from itertools import product
import unittest

from adjoint_metrics import adjoint_metrics, free_neighbors
from kernel_half_ball import kernel_costs_from_half_ball, kernel_profiles_from_half_ball
from sl2_layers import (
    IDENTITY, MARKS, adjoint_label, conjugate, group_order, inverse, kernel_element,
    marked_layers, mul, reduce, replay, scan_layer, shortest_routes, tangent_matrix,
)


class SL2LayersTests(unittest.TestCase):
    def test_exhaustive_adjacent_layers(self):
        for p, j, sigma, radius, spread in (
            (3, 2, 3, 8, 2),
            (3, 3, 9, 14, 2),
            (5, 2, 5, 14, 4),
            (7, 2, 7, 17, 10),
        ):
            with self.subTest(p=p, j=j):
                report = scan_layer(p, j)
                self.assertEqual(report["kernel_systole"], sigma)
                self.assertEqual(report["kernel_radius"], radius)
                self.assertEqual(report["maximum_orbit_spread"], spread)
                self.assertLessEqual(spread, 2 * report["adjoint_quotient_diameter"])
                self.assertEqual(sum(report["lift_premium_histogram"].values()), report["ambient_order"])
                if p == 7:
                    split = report["orbits"]["nilpotent:nonsquare"]["cost_split"]
                    self.assertEqual(split["near"]["element"], replay("V" * 7, 49))
                    self.assertEqual(split["far"]["element"], replay("V" * 28, 49))
                    self.assertEqual((split["near"]["distance"], split["far"]["distance"]), (7, 17))

    def test_weighted_orbit_diameters(self):
        for p, ordinary, weighted in ((3, 3, 2), (5, 5, 3), (7, 6, 5)):
            with self.subTest(p=p):
                report = adjoint_metrics(p)
                self.assertEqual(report["maximum_ordinary_diameter"], ordinary)
                self.assertEqual(report["maximum_zero_cost_diameter"], weighted)
                self.assertEqual(len(report["orbits"]), p + 2)

    def test_layer_four_has_no_orbit_split(self):
        report = scan_layer(3, 4, max_vertices=500_000)
        self.assertEqual(report["ambient_order"], 472_392)
        self.assertEqual((report["kernel_systole"], report["kernel_radius"],
                          report["maximum_orbit_spread"]), (17, 20, 0))
        self.assertEqual({label: data["distance_histogram"]
                          for label, data in report["orbits"].items()}, {
            "zero": {0: 1}, "nilpotent:nonsquare": {20: 4}, "nilpotent:square": {20: 4},
            "nonsplit:2": {17: 6}, "split:1": {20: 12},
        })
        for label in ("nilpotent:nonsquare", "nilpotent:square"):
            self.assertEqual(report["orbits"][label]["shortest_word_multiplicity_histogram"],
                             {8: 2, 12: 2})
        costs, visited = kernel_costs_from_half_ball(3, 4, 10)
        for t in product(range(3), repeat=3):
            hist = report["orbits"][adjoint_label(t, 3)]["distance_histogram"]
            self.assertEqual(costs[kernel_element(t, 3, 4)], next(iter(hist)))
        self.assertLess(visited, report["ambient_order"])

    def test_half_ball_reports_exact_cutoff(self):
        full = shortest_routes(9, 648)
        costs, _ = kernel_costs_from_half_ball(3, 2, 2)
        self.assertEqual(costs, {g: r.length for g, r in full.items()
                                 if r.length <= 4 and reduce(g, 3) == IDENTITY})

    def test_half_ball_multiplicities_at_even_odd_and_empty_cuts(self):
        for p, j, r in ((3, 2, 0), (3, 2, 4), (3, 4, 10)):
            with self.subTest(level=j, radius=r):
                full = shortest_routes(p ** j, group_order(p, j))
                profiles, _ = kernel_profiles_from_half_ball(p, j, r)
                self.assertEqual(profiles, {g: (record.length, record.multiplicity)
                                            for g, record in full.items()
                                            if record.length <= 2 * r
                                            and reduce(g, p ** (j - 1)) == IDENTITY})

    def test_multiplicity_loss_with_constant_distance_in_all_nonzero_orbits(self):
        for j, r, expected in (
            (4, 10, {
                "nilpotent:square": {8: 2, 12: 2}, "nilpotent:nonsquare": {8: 2, 12: 2},
                "nonsplit:2": {10: 4, 14: 2}, "split:1": {4: 2, 10: 8, 16: 2},
            }),
            (5, 13, {
                "nilpotent:square": {20: 2, 32: 2}, "nilpotent:nonsquare": {20: 2, 32: 2},
                "nonsplit:2": {4088: 2, 4092: 4}, "split:1": {3: 8, 4: 2, 6: 2},
            }),
        ):
            with self.subTest(level=j):
                profile, visited = kernel_profiles_from_half_ball(3, j, r)
                self.assertEqual(len(profile), 27)
                mults, lengths = defaultdict(Counter), defaultdict(set)
                for t in product(range(3), repeat=3):
                    label = adjoint_label(t, 3)
                    if label != "zero":
                        cost, count = profile[kernel_element(t, 3, j)]
                        mults[label][count] += 1
                        lengths[label].add(cost)
                self.assertEqual(dict(mults), expected)
                self.assertTrue(all(len(costs) == 1 for costs in lengths.values()))
                self.assertEqual(max(max(row) - min(row) for row in mults.values()), 12)
                if j == 4:
                    a, b = (kernel_element(t, 3, 4) for t in ((0, 0, 1), (1, 2, 1)))
                    self.assertEqual(conjugate(replay("U", 81), a, 81), b)
                    self.assertEqual((profile[a], profile[b]), ((20, 12), (20, 8)))
                if j == 5:
                    self.assertEqual(visited, 73_656)
                    self.assertEqual(kernel_profiles_from_half_ball(3, j, 14)[0], profile)
                    samples = mults["nilpotent:square"]
                    S = sum(count * size for count, size in samples.items())
                    Q = sum(count ** 2 * size for count, size in samples.items())
                    self.assertEqual((S, Q, 4 * Q - S ** 2), (104, 2848, 576))
                    self.assertGreater(S ** 2, 3 * Q)

    def test_deeper_half_ball_profiles(self):
        for p, j, r, sigma, radius, spread in (
            (3, 5, 14, 22, 26, 0),
            (5, 3, 13, 17, 23, 2),
        ):
            with self.subTest(p=p, j=j):
                costs, _ = kernel_costs_from_half_ball(p, j, r)
                self.assertEqual(len(costs), p ** 3)
                self.assertEqual(min(v for v in costs.values() if v), sigma)
                self.assertEqual(max(costs.values()), radius)
                profiles = {}
                for t in product(range(p), repeat=3):
                    profiles.setdefault(adjoint_label(t, p), set()).add(costs[kernel_element(t, p, j)])
                self.assertEqual(max(max(v) - min(v) for v in profiles.values()), spread)
                if p == 5:
                    self.assertEqual({k: v for k, v in profiles.items() if len(v) > 1},
                                     {"split:1": {18, 20}})
                    a, b = (kernel_element(t, p, j) for t in ((1, 0, 0), (3, 4, 3)))
                    self.assertEqual(conjugate(replay("uv", 125), a, 125), b)
                    self.assertEqual((costs[a], costs[b]), (18, 20))

    def test_zero_edges_preserve_actual_marked_counts(self):
        p, j = 3, 2
        n = p ** j
        tangents = list(product(range(p), repeat=3))
        J, D = (0, -1, 1, 0), (-1, 0, 0, 1)
        # inverse() in the controls is for determinant one; D is its own inverse.
        self.assertEqual({conjugate(J, g, n) for g in MARKS.values()},
                         {reduce(g, n) for g in MARKS.values()})
        self.assertEqual({mul(mul(D, g, n), D, n) for g in MARKS.values()},
                         {reduce(g, n) for g in MARKS.values()})
        for t in tangents:
            g = kernel_element(t, p, j)
            self.assertEqual(tuple(kernel_element(s, p, j) for s in free_neighbors(t, p)),
                             (inverse(g, n), conjugate(J, g, n), mul(mul(D, g, n), D, n)))
        for counts in marked_layers(n, 5):
            for t in tangents:
                count = counts.get(kernel_element(t, p, j), 0)
                self.assertTrue(all(counts.get(kernel_element(s, p, j), 0) == count
                                    for s in free_neighbors(t, p)))
            pair = ([t for t in tangents if adjoint_label(t, p) == label]
                    for label in ("nilpotent:square", "nilpotent:nonsquare"))
            a, b = (sum(counts.get(kernel_element(t, p, j), 0) for t in orbit)
                    for orbit in pair)
            self.assertEqual(a, b)

    def test_composite_kernel_compares_actual_word_metrics(self):
        p = 3
        routes = {j: shortest_routes(p ** j, group_order(p, j)) for j in (2, 3)}

        def costs(j, i):
            lengths = [r.length for g, r in routes[j].items()
                       if g != IDENTITY and reduce(g, p ** i) == IDENTITY]
            return min(lengths), max(lengths)

        lo, top, composite = costs(2, 1), costs(3, 2), costs(3, 1)
        self.assertEqual(composite[0], min(lo[0], top[0]))
        self.assertLessEqual(max(lo[1], top[1]), composite[1])
        self.assertLessEqual(composite[1], lo[1] + top[1])

    def test_truncated_profiles_split_literal_words(self):
        # Check the short cutoff and then a word that enters at the upper step.
        short = {"".join(w) for n in range(5) for w in product(MARKS, repeat=n)}

        def profile(words, top, bottom):
            return {w for w in words if replay(w, bottom) == IDENTITY
                    and replay(w, top) != IDENTITY}

        self.assertEqual(profile(short, 27, 3), profile(short, 9, 3))
        words = short | {"V" * 9}
        lower, upper = profile(words, 9, 3), profile(words, 27, 9)
        self.assertEqual(upper, {"V" * 9})
        self.assertTrue(lower.isdisjoint(upper))
        self.assertEqual(profile(words, 27, 3), lower | upper)

    def test_addition_and_adjoint_at_two_levels(self):
        p = 3
        tangents = list(product(range(p), repeat=3))
        for j in (2, 3):
            m = p ** j
            for a in tangents:
                g = kernel_element(a, p, j)
                for b in tangents:
                    h = kernel_element(b, p, j)
                    k = kernel_element(reduce(tuple(x + y for x, y in zip(a, b)), p), p, j)
                    self.assertEqual(mul(g, h, m), k)
                for mark in MARKS:
                    s = replay(mark, m)
                    t = conjugate(reduce(s, p), tangent_matrix(a), p)[:3]
                    self.assertEqual(conjugate(s, g, m), kernel_element(t, p, j))

    def test_literal_cost_split_and_conjugated_alphabet(self):
        m = 9
        g = replay("VVV", m)
        h = replay("UVVVu", m)
        s = replay("U", m)
        self.assertEqual(conjugate(s, g, m), h)
        self.assertNotEqual(g, inverse(h, m))
        tangents = list(product(range(3), repeat=3))
        twisted_marks = {mark: conjugate(s, reduce(x, m), m) for mark, x in MARKS.items()}
        c1, c2 = list(marked_layers(m, 5)), list(marked_layers(m, 5, twisted_marks))
        self.assertEqual([c.get(g, 0) for c in c1[:4]], [0, 0, 0, 1])
        self.assertEqual([c.get(h, 0) for c in c1], [0, 0, 0, 0, 0, 2])
        self.assertEqual(c2[3][h], 1)
        for left, right in zip(c1, c2):
            for label in {adjoint_label(t, 3) for t in tangents}:
                orbit = [kernel_element(t, 3, 2) for t in tangents if adjoint_label(t, 3) == label]
                self.assertEqual(sum(left.get(y, 0) for y in orbit), sum(right.get(y, 0) for y in orbit))

    def test_reject_invalid_or_unbudgeted_layers(self):
        for p, j in ((2, 2), (9, 2), (3, 1), (3, 4)):
            with self.assertRaises(ValueError):
                scan_layer(p, j)


if __name__ == "__main__":
    unittest.main()

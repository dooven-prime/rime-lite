import unittest
from fractions import Fraction

from arithmetic import prime_cayley
from kernel_return import even_return_certificate, marked_endpoint_counts


class KernelReturnTests(unittest.TestCase):
    def test_exact_defect_and_fixed_pushforward(self):
        for high, low, threshold in ((9, 3, 2), (27, 9, 2), (25, 5, 11),
                                     (15, 5, 5), (16, 4, 7), (21, 7, 2)):
            graph = prime_cayley(high, threshold)
            quotient = graph.pushforward(low)
            N, M = len(graph.units), len(quotient.units)
            for steps in (2, 4, 6, 8):
                with self.subTest(high=high, low=low, X=threshold, steps=steps):
                    certificate = even_return_certificate(graph, low, steps)
                    source_counts = marked_endpoint_counts(graph, steps)
                    lower_counts = marked_endpoint_counts(quotient, steps)
                    self.assertEqual(sum(source_counts.values()), graph.degree ** steps)
                    for h in quotient.units:
                        self.assertEqual(lower_counts[h], sum(
                            source_counts[g] for g in graph.units if g % low == h
                        ))
                        if M * lower_counts[h] > certificate.new_mode_trace_numerator:
                            self.assertTrue(all(source_counts[g] > 0 for g in graph.units
                                                if g % low == h))
                    self.assertEqual(max(abs(N * source_counts[g] - M * lower_counts[g % low])
                                         for g in graph.units),
                                     certificate.new_mode_trace_numerator)

    def test_two_steps_cover_kernel_of_nine_to_three(self):
        graph = prime_cayley(9, 2)
        result = even_return_certificate(graph, 3, 2)
        self.assertEqual((result.source_scaled_return, result.quotient_scaled_return), (12, 8))
        self.assertTrue(result.certifies_kernel_ball)
        self.assertEqual(max(graph.distances()[g] for g in graph.units if g % 3 == 1), 2)

    def test_odd_and_zero_steps_and_empty_walk_rejected(self):
        for steps in (0, 1, 3):
            with self.assertRaisesRegex(ValueError, "positive even"):
                even_return_certificate(prime_cayley(9, 2), 3, steps)
        with self.assertRaisesRegex(ValueError, "nonempty"):
            even_return_certificate(prime_cayley(8, 2), 4, 2)

    def test_integer_short_word_obstruction(self):
        for high, low, X in ((9, 3, 2), (27, 9, 2), (81, 27, 2),
                             (25, 5, 5), (16, 8, 3)):
            for g, length in prime_cayley(high, X).distances().items():
                if g != 1 and g % low == 1:
                    self.assertGreater(X ** length, low)

    def test_first_moment_mismatch_can_be_odd(self):
        graph = prime_cayley(49, 3)
        quotient = graph.pushforward(7)
        distances = graph.distances()
        self.assertEqual(len(distances), len(graph.units))
        systole = min(length for g, length in distances.items() if g != 1 and g % 7 == 1)
        self.assertEqual(systole, 3)
        N, M = len(graph.units), len(quotient.units)
        moments = []
        for L in range(1, systole + 1):
            cg = marked_endpoint_counts(graph, L)[1]
            ch = marked_endpoint_counts(quotient, L)[1]
            scale = graph.degree ** L
            moments.append((Fraction(N * cg - M * ch, (N - M) * scale),
                            Fraction(ch, scale)))
        self.assertEqual(moments, [(0, 0), (Fraction(1, 4), Fraction(1, 4)),
                                   (Fraction(-1, 48), Fraction(1, 8))])

    def test_sharp_second_lift_gap_at_each_near_layer(self):
        for high, low, threshold, systole in ((9, 3, 2, 2), (49, 7, 3, 3)):
            with self.subTest(high=high, low=low):
                graph = prime_cayley(high, threshold)
                distances = graph.distances()
                quotient_distances = graph.pushforward(low).distances()
                self.assertEqual(len(distances), len(graph.units))
                self.assertEqual(min(length for g, length in distances.items()
                                     if g != 1 and g % low == 1), systole)
                for r in range(systole // 2 + 1):
                    gaps = []
                    for y, distance in quotient_distances.items():
                        if distance != r:
                            continue
                        lengths = sorted(length for g, length in distances.items() if g % low == y)
                        self.assertEqual(lengths[0], r)
                        gaps.append(lengths[1] - r)
                    self.assertEqual(min(gaps), systole - 2 * r)

    def test_marked_gap_detects_first_other_lift_even_at_zero(self):
        graph = prime_cayley(9, 2)
        quotient = graph.pushforward(3)
        distances = graph.distances()
        k = len(graph.units) // len(quotient.units)
        for u in graph.units:
            with self.subTest(u=u):
                others = [g for g in graph.units if g != u and g % 3 == u % 3]
                first_other = min(distances[g] for g in others)
                gaps = []
                for L in range(first_other + 2):
                    counts = marked_endpoint_counts(graph, L)
                    scale = graph.degree ** L
                    old = Fraction(marked_endpoint_counts(quotient, L)[u % 3], scale)
                    masked = Fraction(counts[u], scale) - old / k
                    gap = old - Fraction(k, k - 1) * masked
                    self.assertEqual(gap, Fraction(k * sum(counts[g] for g in others),
                                                   (k - 1) * scale))
                    gaps.append(gap)
                self.assertEqual(next(L for L, gap in enumerate(gaps) if gap > 0), first_other)


if __name__ == "__main__":
    unittest.main()

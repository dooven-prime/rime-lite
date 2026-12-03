"""Independent matrix/shortest-path and marked-operator calibration checks."""

import unittest

import numpy as np

if __package__:
    from .finite import (MarkedGroup, bfs, central_length_calibration, cyclic_group,
                         dihedral_group, dihedral_reflection_quotient,
                         heisenberg_group, heisenberg_prime_fourier_control,
                         heisenberg_quotient, marked_adjacency,
                         quotient_fibre_report, quotient_spectral_control)
else:
    from finite import (MarkedGroup, bfs, central_length_calibration, cyclic_group,
                        dihedral_group, dihedral_reflection_quotient,
                        heisenberg_group, heisenberg_prime_fourier_control,
                        heisenberg_quotient, marked_adjacency,
                        quotient_fibre_report, quotient_spectral_control)


def as_matrix(g):
    x, y, z = g
    return np.array([[1, x, z], [0, 1, y], [0, 0, 1]], dtype=np.int64)


class FiniteCalibrationTests(unittest.TestCase):
    def test_matrix_multiplication_agrees(self):
        for modulus in (2, 3):
            group = heisenberg_group(modulus)
            for g in group.elements:
                for h in group.elements:
                    np.testing.assert_array_equal(
                        as_matrix(group.multiply(g, h)) % modulus,
                        (as_matrix(g) @ as_matrix(h)) % modulus,
                    )

    def test_bfs_matches_independent_matrix_floyd_warshall(self):
        modulus = 3
        group = heisenberg_group(modulus)
        matrices = [as_matrix(g) for g in group.elements]
        index = {tuple(a.ravel()): i for i, a in enumerate(matrices)}
        infinity = 10**5
        distance = np.full((len(matrices), len(matrices)), infinity, dtype=np.int64)
        np.fill_diagonal(distance, 0)
        generators = [as_matrix(g) for _, g in group.letters]
        for i, g in enumerate(matrices):
            for s in generators:
                j = index[tuple(((g @ s) % modulus).ravel())]
                distance[i, j] = min(distance[i, j], 1)
        for k in range(len(matrices)):
            distance = np.minimum(distance, distance[:, k, None] + distance[None, k, :])
        exact = bfs(group)
        origin = group.elements.index(group.identity)
        self.assertEqual([exact.distance[g] for g in group.elements], distance[origin].tolist())

    def test_shortest_words_and_inverse_replay(self):
        for modulus in (2, 4, 7):
            group = heisenberg_group(modulus)
            exact = bfs(group)
            for g in group.elements:
                word = exact.word(g)
                self.assertEqual(group.evaluate(word), g)
                self.assertEqual(len(word), exact.distance[g])
                inverse = group.evaluate(group.inverse_word(word))
                self.assertEqual(group.multiply(g, inverse), group.identity)
                self.assertEqual(exact.distance[inverse], exact.distance[g])

    def test_commutator_identity_and_noncommutativity(self):
        group = heisenberg_group(7)
        self.assertEqual(group.evaluate(["X", "Y", "X-", "Y-"]), (0, 0, 1))
        self.assertNotEqual(group.evaluate(["X", "Y"]), group.evaluate(["Y", "X"]))

    def test_quotient_manhattan_cost_and_fibre_minima(self):
        for modulus in (2, 3, 6, 12):
            group = heisenberg_group(modulus)
            quotient = heisenberg_quotient(modulus)
            exact = bfs(quotient)
            for x, y in quotient.elements:
                self.assertEqual(exact.distance[(x, y)],
                                 min(x, modulus - x) + min(y, modulus - y))
            report = quotient_fibre_report(group, quotient, lambda g: g[:2])
            self.assertEqual(report["maximum_premium"], report["kernel_radius"])
            for row in report["fibres"]:
                self.assertEqual(row["minimum_distance"], row["quotient_distance"])
                self.assertEqual(sum(row["premium_histogram"].values()), modulus)

    def test_central_formula_composite_and_prime(self):
        for modulus in (12, 13, 16, 20):
            exact = bfs(heisenberg_group(modulus))
            for z in range(modulus):
                self.assertEqual(exact.distance[(0, 0, z)],
                                 central_length_calibration(modulus, z))
                self.assertLess(central_length_calibration(modulus, z), modulus)
        with self.assertRaises(ValueError):
            central_length_calibration(11, 1)

    def test_cyclic_and_dihedral_analytic_metrics(self):
        for modulus in range(2, 13):
            cyclic = cyclic_group(modulus)
            exact = bfs(cyclic)
            for g in cyclic.elements:
                self.assertEqual(exact.distance[g], min(g, modulus - g))
            dihedral = dihedral_group(modulus)
            dexact = bfs(dihedral)
            for a, b in dihedral.elements:
                self.assertEqual(dexact.distance[(a, b)], min(a, modulus - a) + b)

    def test_marked_loops_and_parallel_letters_are_retained(self):
        quotient = dihedral_reflection_quotient()
        np.testing.assert_array_equal(marked_adjacency(quotient), [[2, 1], [1, 2]])
        quotient2 = heisenberg_quotient(2)
        matrix = marked_adjacency(quotient2)
        self.assertEqual(int(matrix[0].sum()), 4)
        self.assertEqual(int(matrix[0, 2]), 2)
        report = quotient_spectral_control(dihedral_group(5), quotient, lambda g: g[1])
        self.assertEqual(report["intertwining_maximum_integer_error"], 0)
        self.assertEqual(report["identity_loop_weight_at_quotient_identity"], 2)

    def test_prime_irreducible_spectrum(self):
        for prime in (3, 5):
            control = heisenberg_prime_fourier_control(prime)
            self.assertLess(control["maximum_sorted_eigenvalue_error"], 1e-9)
            self.assertEqual(control["eigenvalue_count"], prime**3)
        with self.assertRaises(ValueError):
            heisenberg_prime_fourier_control(4)

    def test_invalid_markings_and_nongenerating_alphabet(self):
        with self.assertRaises(ValueError):
            MarkedGroup((0, 1), 0, lambda a, b: (a + b) % 2,
                        (("s", 1),), (1,), "bad_inverse")
        trivial_steps = MarkedGroup((0, 1), 0, lambda a, b: (a + b) % 2,
                                    (("e", 0),), (0,), "nongenerating")
        with self.assertRaises(ValueError):
            bfs(trivial_steps)


if __name__ == "__main__":
    unittest.main()

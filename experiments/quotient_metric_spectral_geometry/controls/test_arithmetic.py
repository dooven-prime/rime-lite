"""Finite arithmetic controls; exact graph assertions and numeric checks differ."""

from collections import Counter
from fractions import Fraction
import json
from pathlib import Path
import tempfile
import unittest

import numpy as np

from arithmetic import (
    UnitCayley,
    graph_report,
    main,
    prime_cayley,
    prime_character_spectrum,
    primes_through,
    reduction_report,
    threshold_scan,
)


class ArithmeticCayleyTests(unittest.TestCase):
    def test_prime_sieve_endpoints(self):
        self.assertEqual(primes_through(0), ())
        self.assertEqual(primes_through(2), (2,))
        self.assertEqual(primes_through(11), (2, 3, 5, 7, 11))

    def test_multiplicity_and_loops_are_preserved(self):
        graph = prime_cayley(5, 3)
        self.assertEqual(Counter(letter.residue for letter in graph.letters), {2: 2, 3: 2})
        self.assertEqual(graph.degree, 4)
        self.assertTrue(np.all(graph.adjacency().sum(axis=1) == 4))
        loops = prime_cayley(5, 11)
        self.assertEqual(sum(letter.residue == 1 for letter in loops.letters), 2)
        self.assertTrue(np.all(np.diag(loops.adjacency()) == 2))

    def test_empty_normalization_and_trivial_group_convention(self):
        self.assertIsNone(prime_cayley(2, 2).lazy_gap())
        singleton = prime_cayley(2, 3)
        self.assertEqual([letter.residue for letter in singleton.letters], [1, 1])
        np.testing.assert_array_equal(singleton.adjacency(), [[2]])
        self.assertEqual(singleton.diameter(), 0)
        self.assertEqual(singleton.lazy_gap(), 1.0)

    def test_disconnected_diameter_is_not_component_diameter(self):
        graph = prime_cayley(8, 3)
        self.assertEqual(graph.distances(), {1: 0, 3: 1})
        self.assertIsNone(graph.diameter())
        self.assertAlmostEqual(graph.lazy_gap(), 0.0)
        self.assertEqual(graph_report(8, 3)["component_count"], 2)
        self.assertEqual(prime_cayley(8, 5).diameter(), 2)

    def test_four_cycle_exact_distance_and_lazy_spectrum(self):
        graph = prime_cayley(5, 2)
        self.assertEqual(graph.distances(), {1: 0, 2: 1, 3: 1, 4: 2})
        self.assertEqual(graph.diameter(), 2)
        np.testing.assert_allclose(graph.lazy_spectrum(), [0, 0.5, 0.5, 1], atol=1e-12)

    def test_character_sums_match_independent_matrix_diagonalization(self):
        for modulus in (2, 3, 5, 7, 11, 13, 17, 19):
            for threshold in (0, 2, 7, 31):
                with self.subTest(modulus=modulus, threshold=threshold):
                    graph = prime_cayley(modulus, threshold)
                    character_values = prime_character_spectrum(graph)
                    self.assertLess(float(np.max(np.abs(character_values.imag))), 1e-9)
                    np.testing.assert_allclose(
                        np.sort(character_values.real),
                        np.linalg.eigvalsh(graph.adjacency()),
                        atol=1e-9,
                    )

    def test_each_character_is_an_eigenvector(self):
        # 3 is a primitive root modulo 7. The six independently evaluated
        # characters verify A chi = lambda chi, not only an eigenvalue list.
        graph = prime_cayley(7, 31)
        unit_index = {unit: i for i, unit in enumerate(graph.units)}
        for frequency in range(6):
            character = np.zeros(6, dtype=np.complex128)
            for exponent in range(6):
                character[unit_index[pow(3, exponent, 7)]] = np.exp(2j * np.pi * frequency * exponent / 6)
            eigenvalue = sum(character[unit_index[letter.residue]] for letter in graph.letters)
            np.testing.assert_allclose(graph.adjacency() @ character, eigenvalue * character, atol=1e-9)

    def test_exact_distances_agree_with_first_positive_matrix_power(self):
        for modulus in (5, 8, 9, 12, 15):
            graph = prime_cayley(modulus, 7)
            adjacency = graph.adjacency()
            unit_index = {unit: i for i, unit in enumerate(graph.units)}
            reach = np.eye(len(graph.units), dtype=np.int64)[unit_index[1]]
            first_hits = {}
            # Booleanized nonnegative multiplication avoids large integer
            # walk-count overflow while preserving positivity.
            for length in range(len(graph.units)):
                for unit, i in unit_index.items():
                    if reach[i] > 0:
                        first_hits.setdefault(unit, length)
                reach = (reach @ adjacency > 0).astype(np.int64)
            self.assertEqual(first_hits, graph.distances())

    def test_fixed_alphabet_reduction_not_a_new_target_walk(self):
        source = prime_cayley(15, 5)
        target = source.pushforward(5)
        self.assertEqual(source.degree, 2)
        self.assertEqual(target.degree, 2)
        self.assertEqual(prime_cayley(5, 5).degree, 4)
        report = reduction_report(15, 5, 5)
        self.assertEqual(report["integer_adjacency_intertwining_residual"], 0)
        self.assertFalse(report["source_and_target_connected"])
        self.assertNotIn("kernel_environment_radius", report)

    def test_prime_power_reduction_cost_and_visible_spectrum(self):
        report = reduction_report(9, 3, 5)
        self.assertTrue(report["source_and_target_connected"])
        self.assertEqual(report["kernel_size"], 3)
        self.assertEqual(report["kernel_environment_radius"], report["max_lifting_premium"])
        source = prime_cayley(9, 5)
        target = source.pushforward(3)
        high = np.linalg.eigvalsh(source.adjacency())
        for eigenvalue in np.linalg.eigvalsh(target.adjacency()):
            self.assertLess(float(np.min(np.abs(high - eigenvalue))), 1e-9)

    def test_normalized_gap_need_not_increase_with_threshold(self):
        # These exact 2x2 adjacencies give P=[[1-a,a],[a,1-a]].
        # Its nonconstant eigenvalue is 1-2a, so gap=2a=A[0,1]/degree.
        for threshold, matrix, expected_gap in (
            (2, [[0, 2], [2, 0]], Fraction(1)),
            (7, [[2, 4], [4, 2]], Fraction(2, 3)),
        ):
            graph = prime_cayley(3, threshold)
            np.testing.assert_array_equal(graph.adjacency(), matrix)
            self.assertEqual(Fraction(int(graph.adjacency()[0, 1]), graph.degree), expected_gap)
        self.assertAlmostEqual(prime_cayley(3, 2).lazy_gap(), 1.0)
        self.assertAlmostEqual(prime_cayley(3, 7).lazy_gap(), 2 / 3)
        report = threshold_scan(3, 7, 0.9, 1)
        self.assertEqual(report["X_gap_numerical_in_range"], 2)
        self.assertLess(report["prime_jump_trace"][-1]["lazy_gap_numerical"], 0.9)

    def test_prime_jump_scan_matches_integer_scan(self):
        for modulus in (2, 7, 8, 12):
            report = threshold_scan(modulus, 17, 0.2, 2)
            graphs = [(threshold, prime_cayley(modulus, threshold)) for threshold in range(18)]
            generation = next((x for x, graph in graphs if graph.diameter() is not None), None)
            diameter = next((x for x, graph in graphs if graph.diameter() is not None and graph.diameter() <= 2), None)
            gap = next((x for x, graph in graphs if graph.lazy_gap() is not None and graph.lazy_gap() >= 0.2), None)
            self.assertEqual(report["X_gen_exact_in_range"], generation)
            self.assertEqual(report["X_diam_exact_in_range"], diameter)
            self.assertEqual(report["X_gap_numerical_in_range"], gap)

    def test_invalid_scopes_are_rejected(self):
        with self.assertRaises(ValueError):
            UnitCayley(1, ())
        with self.assertRaises(ValueError):
            prime_cayley(5, -1)
        with self.assertRaises(ValueError):
            prime_cayley(9, 5).pushforward(5)
        with self.assertRaises(ValueError):
            prime_character_spectrum(prime_cayley(9, 5))

    def test_output_never_silently_replaces_a_result(self):
        with tempfile.TemporaryDirectory() as directory:
            output = Path(directory) / "result.json"
            self.assertEqual(main(["--moduli", "3", "--max-prime", "7", "--output", str(output)]), 0)
            payload = json.loads(output.read_text(encoding="utf-8"))
            self.assertEqual(payload["research_status"], "Computational Observation")
            self.assertEqual(len(payload["generator_source_sha256"]), 64)
            with self.assertRaises(FileExistsError):
                main(["--moduli", "3", "--max-prime", "7", "--output", str(output)])


if __name__ == "__main__":
    unittest.main()

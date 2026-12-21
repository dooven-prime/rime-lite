"""Check the EP decomposition and prevent confusing one commuting pair with a commuting family."""

from collections import Counter
from fractions import Fraction
from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "validation"))
from check_ep_algebra_v3 import check, core_generators


class ExactEPChecks(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.result = check()

    def test_simple_components_have_the_claimed_representation_multiplicities(self):
        rows = self.result["components"]
        self.assertEqual(Counter(row["simple_matrix_size"] for row in rows), {1: 4, 2: 4})
        self.assertEqual(sum(row["ep_dimension"] for row in rows), 144)
        self.assertTrue(all(row["representation_multiplicity"] == 12 for row in rows))

    def test_all_three_pairs_recover_the_full_commutator_norms(self):
        generators = core_generators()
        for pair, (a, c) in zip(("0,1", "0,2", "1,2"), ((0, 1), (0, 2), (1, 2))):
            expected = sum(Fraction(row["ep_commutator_frobenius_squared"][pair])
                           for row in self.result["components"])
            commutator = generators[a] * generators[c] - generators[c] * generators[a]
            self.assertEqual(expected, Fraction(15, 2))
            self.assertEqual(12 * sum(entry ** 2 for entry in commutator), expected)

    def test_one_commuting_axis_pair_does_not_make_the_family_commutative(self):
        profiles = Counter(tuple(Fraction(value) for value in row["ep_commutator_frobenius_squared"].values())
                           for row in self.result["components"] if row["simple_matrix_size"] == 2)
        self.assertEqual(profiles, Counter({
            (Fraction(3, 2), 0, Fraction(3, 2)): 1,
            (0, Fraction(3, 2), Fraction(3, 2)): 1,
            (Fraction(3, 2), Fraction(3, 2), 0): 1,
            (Fraction(9, 2), Fraction(9, 2), Fraction(9, 2)): 1,
        }))


if __name__ == "__main__":
    unittest.main()

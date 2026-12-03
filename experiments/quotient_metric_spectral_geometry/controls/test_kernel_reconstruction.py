"""Bounded integer controls for the two Phase-II examples."""

from collections import Counter
from dataclasses import replace
import unittest

from finite import bfs, dihedral_group, heisenberg_group
from marked_fourier_counts import exact_word_counts


class KernelReconstructionTests(unittest.TestCase):
    def test_square_saturation(self):
        for a in (3, 4, 5):
            with self.subTest(a=a):
                group = heisenberg_group(2 * a * a)
                target = (0, 0, a * a)
                layers = exact_word_counts(2 * a * a, 4 * a)
                self.assertTrue(all(target not in layer for layer in layers[:-1]))
                self.assertEqual(layers[-1][target], 8 * a)
                words = set()
                for up, down in (("Y", "Y-"), ("Y-", "Y")):
                    w = ("X",) * a + (up,) * a + ("X-",) * a + (down,) * a
                    words.update(w[i:] + w[:i] for i in range(4 * a))
                self.assertEqual(len(words), 8 * a)
                self.assertTrue(all(group.evaluate(list(w)) == target for w in words))

    def test_dihedral_conjugacy_erases_labelled_cost(self):
        group = dihedral_group(4)
        mul = group.multiply
        r, ri, s, s2 = (1, 0), (3, 0), (0, 1), (2, 1)
        other = replace(group, letters=tuple((name, mul(mul(r, g), ri))
                                             for name, g in group.letters))
        left, right = bfs(group).distance, bfs(other).distance
        self.assertEqual((left[s], left[s2], right[s], right[s2]), (1, 3, 3, 1))

        inverse = {g: next(h for h in group.elements if mul(g, h) == group.identity)
                   for g in group.elements}

        def twisted(counts, h):
            return sum(counts[mul(mul(inverse[g], h), g)] for g in group.elements)

        def next_layer(counts, marked_group):
            result = Counter()
            for g, count in counts.items():
                for _, a in marked_group.letters:
                    result[mul(g, a)] += count
            return result

        c1 = c2 = Counter({group.identity: 1})
        for _ in range(11):
            self.assertEqual(twisted(c1, s), twisted(c1, s2))
            self.assertTrue(all(twisted(c1, h) == twisted(c2, h) for h in group.elements))
            c1, c2 = next_layer(c1, group), next_layer(c2, other)


if __name__ == "__main__":
    unittest.main()

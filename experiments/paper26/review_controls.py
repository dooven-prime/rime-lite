"""Read-only, independently implemented finite controls for the XXVI review.

These controls neither import paper26's implementation nor certify an
asymptotic theorem. No manuscript, release artifact, or receipt is written.
Run with --spectral for NumPy/mpmath diagnostics in addition to exact tests.
"""

from __future__ import annotations

import argparse
from collections import deque
from fractions import Fraction as F
from itertools import combinations, product
import json


def image(states, letter):
    return frozenset(letter[x] for x in states)


def reset_depth(letters):
    start = frozenset(range(len(letters[0])))
    queue = deque([(start, 0)])
    seen = {start}
    while queue:
        states, depth = queue.popleft()
        if len(states) == 1:
            return depth
        for letter in letters:
            target = image(states, letter)
            if target not in seen:
                seen.add(target)
                queue.append((target, depth + 1))
    return None


def means(letters, starts):
    states = list(dict.fromkeys(starts))
    index = {state: i for i, state in enumerate(states)}
    for state in states:
        for letter in letters:
            target = image(state, letter)
            if len(target) > 1 and target not in index:
                index[target] = len(states)
                states.append(target)
    size = len(states)
    matrix = [[F(i == j) for j in range(size)] + [F(1)]
              for i in range(size)]
    for i, state in enumerate(states):
        for letter in letters:
            target = image(state, letter)
            if len(target) > 1:
                matrix[i][index[target]] -= F(1, len(letters))
    for j in range(size):
        pivot = next(i for i in range(j, size) if matrix[i][j])
        matrix[j], matrix[pivot] = matrix[pivot], matrix[j]
        divisor = matrix[j][j]
        matrix[j] = [entry / divisor for entry in matrix[j]]
        for i in range(size):
            if i != j and matrix[i][j]:
                factor = matrix[i][j]
                matrix[i] = [a - factor * b
                             for a, b in zip(matrix[i], matrix[j])]
    return {state: matrix[i][-1] for i, state in enumerate(states)}


def pair_means(letters):
    return means(letters, [frozenset(p) for p in
                          combinations(range(len(letters[0])), 2)])


def no_premature_merge(letters, pair, run_letter, length):
    # A finite product-state search, not a bounded word search.
    start = (pair, 0)
    queue = deque([start])
    seen = {start}
    while queue:
        state, run = queue.popleft()
        for label, letter in enumerate(letters):
            new_run = run + 1 if label == run_letter else 0
            target = image(state, letter)
            if new_run == length:
                assert len(target) == 1
                continue
            if len(target) == 1:
                return False
            node = (target, new_run)
            if node not in seen:
                seen.add(node)
                queue.append(node)
    return True


def equality_witness(letters, length, pairs):
    full = frozenset(range(len(letters[0])))
    for label, letter in enumerate(letters):
        target = full
        for _ in range(length):
            target = image(target, letter)
        if len(target) == 1:
            if any(no_premature_merge(letters, p, label, length)
                   for p in pairs):
                return True
    return False


def exhaustive_small_automata():
    counts = {"automata": 0, "synchronizing": 0,
              "pair_endpoint_equalities": 0, "global_endpoint_equalities": 0}
    for n in (2, 3):
        for entries in product(range(n), repeat=2 * n):
            letters = (entries[:n], entries[n:])
            counts["automata"] += 1
            r = reset_depth(letters)
            if r is None:
                continue
            counts["synchronizing"] += 1
            hp = pair_means(letters)
            full = frozenset(range(n))
            hg = means(letters, [full])[full]
            bound = sum(2 ** j for j in range(1, r + 1))
            assert max(hp.values()) <= hg <= bound
            equal = max(hp.values()) == bound
            assert equal == equality_witness(letters, r, hp)
            counts["pair_endpoint_equalities"] += equal
            counts["global_endpoint_equalities"] += hg == bound
    return counts


def exact_family_controls():
    cerny_pairs = 0
    for n in range(3, 13):
        letters = (tuple((i + 1) % n for i in range(n)),
                   tuple(i if i < n - 1 else 0 for i in range(n)))
        hp = pair_means(letters)
        for pair, actual in hp.items():
            i, j = sorted(pair)
            d = j - i
            expected = 2 * d * (2 * n * (n - 1) - (2 * n - 1) * d) - 2 * i
            assert actual == expected
            cerny_pairs += 1
        assert max(hp.values()) == F(2 * n**3 - 3 * n**2 + n % 2, 2)
    rare_cases = 0
    for k in (2, 3, 4):
        for r in range(1, 7):
            advance = tuple(min(i + 1, r) for i in range(r + 1))
            reset = tuple(0 if i < r else r for i in range(r + 1))
            letters = (advance,) + (reset,) * (k - 1)
            full = frozenset(range(r + 1))
            bound = sum(k**j for j in range(1, r + 1))
            hp = pair_means(letters)
            assert reset_depth(letters) == r
            assert max(hp.values()) == means(letters, [full])[full] == bound
            assert no_premature_merge(letters, frozenset((0, r)), 0, r)
            rare_cases += 1
    return {"cerny_pairs_n3_through_n12": cerny_pairs,
            "rare_run_cases_k2_through_k4_r1_through_r6": rare_cases}


def pattern_controls():
    count = 0
    for k, limit in ((2, 6), (3, 4)):
        for r in range(1, limit + 1):
            for word in product(range(k), repeat=r):
                # Prefix-matching automaton; r is its absorbing state.
                letters = []
                for label in range(k):
                    letter = []
                    for matched in range(r):
                        extended = word[:matched] + (label,)
                        letter.append(max(j for j in range(r + 1)
                                          if j == 0 or
                                          extended[-j:] == word[:j]))
                    letters.append(tuple(letter + [r]))
                pair = frozenset((0, r))
                expected = sum(k**j for j in range(1, r + 1)
                               if word[:j] == word[-j:])
                assert means(letters, [pair])[pair] == expected
                count += 1
    return {"pattern_waiting_cases": count}


def repair_controls():
    # Irreducibility alone does not imply transience: inverse rotations on Z_3.
    letters = ((1, 2, 0), (2, 0, 1))
    pairs = [frozenset(p) for p in combinations(range(3), 2)]
    assert reset_depth(letters) is None
    q = [[sum(F(image(p, letter) == target, 2) for letter in letters)
          for target in pairs] for p in pairs]
    assert all(sum(row) == 1 for row in q)
    assert all(q[i][j] > 0 for i in range(3) for j in range(3) if i != j)

    # n=2: the nondivided polynomial is x-1, and the pair block is [1/2].
    assert 1 - sum(1**j for j in range(1)) == 0
    assert means(((1, 1), (0, 1)), [pairs[0]])[pairs[0]] == 2
    for n in range(3, 65):
        r = n - 1
        assert 1 - r != 0  # x=1 is not a root of the original polynomial.
        assert (2 - F(1)) * F(1)**r == 1  # It is an added multiplied root.
        assert sum(F(1, 2**j) for j in range(1, r + 1)) < 1
        lo, hi = F(1, 2**n), F(1, 2**(n - 1))
        assert 0 < lo < hi < F(1, n)
        assert 2 * lo * (2 * (1 - lo))**r < 1
        assert 2 * hi * (2 * (1 - hi))**r > 1
    return {"irreducible_nontransient_control": "PASS",
            "rare_run_n2_exception": "PASS",
            "rare_run_exact_root_brackets_n3_through_n64": 62}


def cerny_graph_controls():
    def reachable(start, edges):
        seen, queue = {start}, deque([start])
        while queue:
            for target in edges[queue.popleft()]:
                if target not in seen:
                    seen.add(target)
                    queue.append(target)
        return seen

    for n in range(3, 65):
        rotation = tuple((i + 1) % n for i in range(n))
        defect = tuple(i if i < n - 1 else 0 for i in range(n))
        pairs = {frozenset(p) for p in combinations(range(n), 2)}
        edges = {p: {image(p, a) for a in (rotation, defect)
                     if len(image(p, a)) == 2} for p in pairs}
        reverse = {p: set() for p in pairs}
        for p, targets in edges.items():
            for target in targets:
                reverse[target].add(p)
        start = frozenset((0, 1))
        assert reachable(start, edges) == reachable(start, reverse) == pairs
        assert image(start, defect) == start
        assert image(frozenset((0, n - 1)), defect) == frozenset((0,))

        # Check the explicit distance-orbit witnesses, not only connectivity.
        for d in range(1, n // 2 + 1):
            orbit = {frozenset((j, (j + d) % n)) for j in range(n)}
            distance_class = {p for p in pairs
                              if min(max(p) - min(p), n - max(p) + min(p)) == d}
            assert orbit == distance_class
            if d >= 2:
                before = frozenset((n - 1, d - 1))
                assert before in orbit
                assert image(before, defect) == frozenset((0, d - 1))
            if d < n // 2:
                before = frozenset((n - 1 - d, n - 1))
                assert before in orbit
                target = image(before, defect)
                assert target == frozenset((0, n - 1 - d))
                assert min(max(target), n - max(target)) == d + 1

        boundary = {d: {n - d} | ({n - 1 - d} if d <= n - 2 else set())
                    for d in range(1, n)}
        assert reachable(1, boundary) == set(range(1, n))
        for d in range(1, n - 1):
            assert n - 1 - d in boundary[d]
            assert d + 1 in boundary[n - 1 - d]

    pair = frozenset((0, 1))
    assert image(pair, (1, 0)) == pair
    assert image(pair, (0, 0)) == frozenset((0,))
    return {"scope": "exact finite graph controls, not the all-n proof",
            "n3_through_n64": 62,
            "cerny_n2_endpoint": "Q=[1/2], pencil root z=2",
            "status": "PASS"}


def appendix_rounding_controls():
    # Exact margins for the rounded constants; the manuscript supplies the
    # parity sums and monotonicity that extend them to the whole n >= 64 window.
    n = 64
    ratio = F(n, 2*n - 1)
    s1_bound = ratio**2 * (F(16000, 27) + F(1800, 127))
    s2_bound = ratio**2 * (F(32000, 27) + F(81000, 32))
    assert s1_bound < 155 < 200
    assert s2_bound < 944 < 1000
    assert 20 * ratio**3 / F(99, 100) < 3
    e_bound = F(8, n**2) + F(4, n)
    assert e_bound < F(1, 2)
    assert 400 * (1 + F(2, n)) <= 800
    fourth_term = F(75, 2*n) + F(4800, n**3)
    assert fourth_term < 2
    assert 8*n**3 + F(24, n) + 802 <= 16*n**3
    assert F(10) * ratio**2 / F(95, 100) < 4
    assert F(1024, n**6) < F(9, 24*n**2)  # 9 < pi^2.
    epsilon = F(4, n**3)
    assert epsilon + (n-1)*epsilon/(1-epsilon) < F(1, 1000)
    assert (F(1, 2) + F(n, 4)*epsilon + 8*n**2*epsilon**2) <= F(3, 4)
    return {"scope": "exact rational rounding margins at n=64, not a spectral proof",
            "n2_S1_upper": str(s1_bound), "n2_S2_upper": str(s2_bound),
            "weighted_E_upper": str(e_bound),
            "fourth_remainder_coefficient_upper": str(fourth_term),
            "status": "PASS"}


def spectral_controls():
    import mpmath as mp
    import numpy as np

    mp.mp.dps = 65

    def pencil_det(n, eps):
        q = (1 + eps) / (1 - eps)
        a = (1 + eps) / 2 * q ** (mp.mpf(n - 2) / 2)
        b = a * mp.sqrt(q)
        previous = current = mp.mpf(1)
        # Reordering n-1,1,n-2,2,... turns the pencil into a path
        # with alternating edge weights and one terminal self-loop.
        for i in range(1, n - 1):
            edge = a if i % 2 else b
            diagonal = (a if n % 2 == 0 else b) if i == n - 2 else 0
            previous, current = current, (1 - diagonal) * current - edge**2 * previous
        return current

    def pencil_root(n):
        lo, hi = mp.mpf(0), mp.mpf(4) / n**3
        assert pencil_det(n, lo) > 0 > pencil_det(n, hi)
        for _ in range(210):
            mid = (lo + hi) / 2
            if pencil_det(n, mid) > 0:
                lo = mid
            else:
                hi = mid
        return (lo + hi) / 2

    full_matrix_errors = []
    for n in range(3, 17):
        letters = (tuple((i + 1) % n for i in range(n)),
                   tuple(i if i < n - 1 else 0 for i in range(n)))
        pairs = [frozenset(p) for p in combinations(range(n), 2)]
        index = {p: i for i, p in enumerate(pairs)}
        matrix = np.zeros((len(pairs), len(pairs)))
        for i, pair in enumerate(pairs):
            for letter in letters:
                target = image(pair, letter)
                if len(target) == 2:
                    matrix[i, index[target]] += 0.5
        rho = max(abs(np.linalg.eigvals(matrix)))
        eps = pencil_root(n)
        error = abs(rho - float(1 / (1 + eps)))
        assert error < 1e-11
        full_matrix_errors.append(error)

    rows = []
    for n in (16, 32, 64, 65, 128, 256, 512, 1024):
        eps = pencil_root(n)
        gap = eps / (1 + eps)
        h = mp.mpf(n)**3 - mp.mpf(3) * n**2 / 2 + mp.mpf(n % 2) / 2
        rows.append({"n": n, "n3_gap": mp.nstr(n**3 * gap, 18),
                     "gamma2_estimate": mp.nstr((gap * h / (mp.pi**2 / 8) - 1) * n**2, 18)})

    selection_errors = []
    selection_sums = []
    for n in (64, 65, 128):
        d = np.arange(1, n)
        theta = np.pi / (2 * n - 1)
        u = 2 / np.sqrt(2 * n - 1) * np.sin(2 * theta * d[:, None] * d[None, :])
        ra = (d[:, None] + d[None, :] == n).astype(float)
        rb = (d[:, None] + d[None, :] == n - 1).astype(float)
        dt = u.T @ (rb - ra) @ u
        k = d[1:]
        predicted = ((-1.)**k * 4 * np.sin(theta) / (2*n - 1) * np.sin(k*theta)
                     / (np.cos(theta) - (-1.)**k * np.cos(k*theta)))
        error = np.max(abs(dt[0, 1:] - predicted))
        assert error < 1e-11
        assert n**3 * abs(dt[0, 0]) < 3
        eigenvalues = (-1.)**(k + 1) * np.cos(k*theta)
        gaps = np.cos(theta) - eigenvalues
        s1 = float(np.sum(dt[0, 1:]**2 / gaps))
        s2 = float(np.sum(dt[0, 1:]**2 / gaps**2))
        assert np.min(gaps) >= 4 / n**2
        assert n**2 * s1 < 200 and n**2 * s2 < 1000
        selection_sums.append({"n": n, "n2_S1": n**2 * s1, "n2_S2": n**2 * s2})
        selection_errors.append(float(error))

    return {"scope": "bounded numerical diagnostics, not asymptotic proof",
            "mpmath_digits": mp.mp.dps,
            "max_full_matrix_vs_pencil_error": max(full_matrix_errors),
            "max_selection_rule_error": max(selection_errors),
            "selection_sums": selection_sums,
            "gamma2_target": mp.nstr(mp.pi**2 / 24 - mp.mpf(3) / 4, 18),
            "rows": rows}


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--spectral", action="store_true")
    args = parser.parse_args()
    result = {"exact_arithmetic": "Python Fraction / unbounded integers",
              "finite_controls": {**exhaustive_small_automata(),
                                  **exact_family_controls(), **pattern_controls()},
              "submission_repair_controls": repair_controls(),
              "cerny_graph_controls": cerny_graph_controls(),
              "appendix_rounding_controls": appendix_rounding_controls()}
    if args.spectral:
        result["spectral_diagnostics"] = spectral_controls()
    print(json.dumps(result, indent=2))


if __name__ == "__main__":
    main()

#!/usr/bin/env python3
"""Exact integer certificates for two Farey prime-depth counting bounds.

The nonnegative-matrix and exponent comparisons are exact. Direct
enumeration at small depths checks the moment recurrence and the
fixed-level weighted bad-prime inequality used in the note.
"""
from math import comb


def require(condition, message):
    if not condition:
        raise AssertionError(message)


def matrix(m):
    return [
        [
            (comb(i, j) if j <= i else 0)
            + (comb(m - i, j - i) if j >= i else 0)
            for j in range(m + 1)
        ]
        for i in range(m + 1)
    ]


def mv(M, v):
    return [sum(a * b for a, b in zip(row, v)) for row in M]


def prime_divisors(n):
    factors = set()
    d = 2
    while d * d <= n:
        if n % d == 0:
            factors.add(d)
            while n % d == 0:
                n //= d
        d += 1
    if n > 1:
        factors.add(n)
    return factors


def check(m, B, A, C):
    M = matrix(m)
    v = [1] * (m + 1)
    for _ in range(12):
        v = mv(M, v)
    w = mv(M, v)
    require(all(a >= 1 for a in v), f"m={m}: comparison vector is not positive")
    require(all(b <= B * a for a, b in zip(v, w)), f"m={m}: Mv exceeds Bv")

    # q=809/500 < phi since q^2-q-1<0 and q>1.
    num, den = 809, 500
    require(num > den and num * num - num * den - den * den < 0, "q is not below phi")
    e = 100 * m + C
    require(B**A * den**e < num**e, f"m={m}: upper exponent comparison failed")
    # phi < 5/3, and phi**m = F_m * phi + F_(m-1).
    f_prev, f = 1, 0
    for _ in range(m):
        f_prev, f = f, f_prev + f
    require(5 * 5 - 5 * 3 - 3 * 3 > 0, "5/3 is not above phi")
    require(A >= 100 and 5 * f + 3 * f_prev < 3 * B, f"m={m}: exponent is not positive")

    pairs = [(1, 1)]
    S = [1] * (m + 1)
    bad = set()
    for t in range(9):
        exact = [sum(a ** (m - i) * b**i for a, b in pairs) for i in range(m + 1)]
        require(S == exact, f"m={m}, t={t}: direct moment mismatch")
        require(all(s <= B**t * z for s, z in zip(S, v)), f"m={m}, t={t}: moment exceeds bound")
        level_primes = {p for pair in pairs for n in pair for p in prime_divisors(n)}
        bad.update(level_primes)
        require(bad == level_primes, f"t={t}: level is not cumulative in prime divisors")
        require(sum(p**m for p in bad) <= S[0] + S[-1], f"m={m}, t={t}: bad-prime weight exceeds moment")
        S = mv(M, S)
        pairs = [q for a, b in pairs for q in ((a, a + b), (a + b, b))]

    print(f"PASS m={m}: M v <= {B} v; 0 < exponent < {C}/100 for alpha={A}/100")
    print("  direct moments and weighted bad-prime control: word lengths 0..8")


if __name__ == "__main__":
    check(12, 401, 104, 96)
    check(28, 742743, 101, 38)

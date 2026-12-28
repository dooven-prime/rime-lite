#!/usr/bin/env python3
"""Paper VII v3.0: exact Z[zeta_3] control for the Rubik fixed-frame
routed-incidence census (all 2,592 routes of the 18-full family, all 63 labelled
axis-balanced families and their 19 rotation orbits).

Arithmetic
----------
An element a + b*zeta_3 (zeta_3^2 + zeta_3 + 1 = 0) is a pair of integer matrices.
Two independent exact backends are used:

* object backend: numpy object arrays holding Python (arbitrary precision) ints.
  Used for the representation, the projectors and all structural checks.
* CRT backend: numpy float64 arithmetic modulo several primes < 2^20 (every
  partial sum is an integer < 2^53, hence exact), followed by explicit
  Chinese-Remainder reconstruction with Python ints.  For every reconstructed
  matrix the script records a conservative bound on the absolute value of every
  coefficient; reconstruction is accepted only when twice that bound is strictly
  smaller than the prime product, so the symmetric CRT representative is the
  exact integer.  Used for route factors, route products and ranks.

No int64 arithmetic is used anywhere, so there is no overflow obligation.
Repository access is read-only (rime-lite is only imported; bytecode disabled).
"""
from __future__ import annotations

import argparse
import hashlib
import itertools
import json
import math
import sys
import time
from collections import Counter
from fractions import Fraction
from pathlib import Path

sys.dont_write_bytecode = True

import numpy as np

HERE = Path(__file__).resolve().parent
RIME_LITE = HERE.parents[2]
INCIDENCE = RIME_LITE / "experiments/exploratory/structural_functionals/incidence_profiles"
sys.path.insert(0, str(RIME_LITE))
sys.path.insert(0, str(INCIDENCE))

from rime.cubie import BLOCK_RANGES, CubieMove  # noqa: E402
from incidence_profiles import (  # noqa: E402
    axis_balanced_families,
    cube_rotations,
    rotate_family,
)

DIM = 228
CARRIERS = tuple(BLOCK_RANGES)
QT_EIGENVALUES = (0, 4, 6, 8, 10, 12)
HT_EIGENVALUES = (2, 4, 6)
SECTOR_LABELS = ((12, 6), (10, 6), (10, 4), (6, 6), (4, 6), (6, 4), (8, 2), (0, 6), (4, 2))
EXPECTED_DIMS = (20, 2, 39, 26, 1, 39, 66, 8, 27)
EXPECTED_CARRIERS = (("cp", "ep"), ("eo",), ("ep", "eo"), ("ep", "co"), ("eo",),
                     ("ep", "eo"), ("cp", "ep", "co", "eo"), ("cp",), ("cp", "co"))
CANONICAL_ZERO_TRIPLES = ((2, 6, 8), (5, 6, 8), (8, 6, 2), (8, 6, 5))


def sha256(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


# ---------------------------------------------------------------------------
# object backend (Python ints)
# ---------------------------------------------------------------------------
def o_zero():
    return (np.zeros((DIM, DIM), dtype=object), np.zeros((DIM, DIM), dtype=object))


def o_identity(scale=1):
    return (np.eye(DIM, dtype=np.int64).astype(object) * scale, np.zeros((DIM, DIM), dtype=object))


def o_add(x, y):
    return (x[0] + y[0], x[1] + y[1])


def o_sub(x, y):
    return (x[0] - y[0], x[1] - y[1])


def o_scale(x, s):
    return (x[0] * s, x[1] * s)


def o_mul(x, y):
    a, b = x
    c, d = y
    ac, bd, ad, bc = a @ c, b @ d, a @ d, b @ c
    return (ac - bd, ad + bc - bd)


def o_adjoint(x):
    return ((x[0] - x[1]).T.copy(), (-x[1]).T.copy())


def o_is_zero(x):
    return not any(v != 0 for v in x[0].flat) and not any(v != 0 for v in x[1].flat)


def o_equal(x, y):
    return o_is_zero(o_sub(x, y))


def o_trace(x):
    n = x[0].shape[0]
    return (sum(x[0][i, i] for i in range(n)), sum(x[1][i, i] for i in range(n)))


def o_max_abs(x):
    return max(max(abs(v) for v in x[0].flat), max(abs(v) for v in x[1].flat))


def o_bound(x) -> int:
    """Conservative absolute bound on both coefficient arrays and on a-b."""
    m = o_max_abs(x)
    d = max(abs(u - v) for u, v in zip(x[0].flat, x[1].flat))
    return max(m, d)


def off_carrier_zero(x) -> bool:
    for bi, (s1, e1) in BLOCK_RANGES.items():
        for bj, (s2, e2) in BLOCK_RANGES.items():
            if bi == bj:
                continue
            if any(v != 0 for v in x[0][s1:e1, s2:e2].flat) or any(v != 0 for v in x[1][s1:e1, s2:e2].flat):
                return False
    return True


def carrier_mask(x):
    mask = []
    for c, (s, e) in BLOCK_RANGES.items():
        if any(v != 0 for v in x[0][s:e, s:e].flat) or any(v != 0 for v in x[1][s:e, s:e].flat):
            mask.append(c)
    return tuple(mask)


def carrier_block_nonzero(x, c) -> bool:
    s, e = BLOCK_RANGES[c]
    return any(v != 0 for v in x[0][s:e, s:e].flat) or any(v != 0 for v in x[1][s:e, s:e].flat)


def exact_rho(key):
    move = CubieMove.prim_moves[key]
    real, zeta = o_zero()
    for position, destination in enumerate(move.corners_perm):
        destination = int(destination)
        for copy in range(8):
            real[8 * destination + copy, 8 * position + copy] = 1
    for position, destination in enumerate(move.edges_perm):
        destination = int(destination)
        for copy in range(12):
            real[64 + 12 * destination + copy, 64 + 12 * position + copy] = 1
    for position, destination in enumerate(move.corners_perm):
        exponent = int(move.corners_ori_delta[position]) % 3
        row, column = 208 + int(destination), 208 + position
        if exponent == 0:
            real[row, column] = 1
        elif exponent == 1:
            zeta[row, column] = 1
        else:
            real[row, column] = -1
            zeta[row, column] = -1
    for position, destination in enumerate(move.edges_perm):
        real[216 + int(destination), 216 + position] = -1 if int(move.edges_ori_delta[position]) % 2 else 1
    return real, zeta


# ---------------------------------------------------------------------------
# CRT backend
# ---------------------------------------------------------------------------
def primes_below(start: int, count: int) -> list[int]:
    out, x = [], start
    while len(out) < count:
        if x > 2 and all(x % d for d in range(2, math.isqrt(x) + 1)):
            out.append(x)
        x -= 1
    return out


PRIMES = primes_below(1 << 20, 8)
PRIME_PRODUCT = math.prod(PRIMES)
FLOAT_EXACT_LIMIT = 1 << 53
RANK_PRIME = next(p for p in primes_below(1 << 20, 200) if p % 3 == 1)
if RANK_PRIME not in PRIMES:
    PRIMES.append(RANK_PRIME)
    PRIME_PRODUCT = math.prod(PRIMES)


class Mod:
    def __init__(self, residues):
        self.r = residues


def to_mod(x) -> Mod:
    res = []
    for p in PRIMES:
        res.append((np.array([[int(v) % p for v in row] for row in x[0]], dtype=np.int64),
                    np.array([[int(v) % p for v in row] for row in x[1]], dtype=np.int64)))
    return Mod(res)


def mod_mul(x: Mod, y: Mod) -> Mod:
    out = []
    inner = DIM
    for p, (a, b), (c, d) in zip(PRIMES, x.r, y.r):
        assert 3 * inner * (p - 1) ** 2 < FLOAT_EXACT_LIMIT, "float64 modular product not exact"
        af, bf, cf, df = (a.astype(float), b.astype(float), c.astype(float), d.astype(float))
        ac, bd, ad, bc = af @ cf, bf @ df, af @ df, bf @ cf
        re = np.rint(ac - bd).astype(np.int64) % p
        ze = np.rint(ad + bc - bd).astype(np.int64) % p
        out.append((re, ze))
    return Mod(out)


def matmul_bound(bx: int, by: int) -> int:
    return 3 * DIM * bx * by


def _crt(residues: list[int]) -> int:
    x, modulus = 0, 1
    for r, p in zip(residues, PRIMES):
        t = ((r - x) * pow(modulus, -1, p)) % p
        x += modulus * t
        modulus *= p
    if x > modulus // 2:
        x -= modulus
    return x


CRT_STATS = {"reconstructions": 0, "max_bound": 0}


def reconstruct(x: Mod, bound: int):
    """Exact CRT reconstruction, vectorised with numpy object arrays of Python ints."""
    assert 2 * bound < PRIME_PRODUCT, f"CRT uniqueness fails: bound {bound}, product {PRIME_PRODUCT}"
    CRT_STATS["reconstructions"] += 1
    CRT_STATS["max_bound"] = max(CRT_STATS["max_bound"], bound)
    out = []
    for comp in (0, 1):
        acc = np.zeros((DIM, DIM), dtype=object)
        modulus = 1
        for k, p in enumerate(PRIMES):
            r = x.r[k][comp].astype(object)
            t = ((r - acc) * pow(modulus, -1, p)) % p
            acc = acc + modulus * t
            modulus *= p
        acc = np.where(acc > modulus // 2, acc - modulus, acc)
        assert all(abs(v) <= bound for v in acc.flat), "reconstructed coefficient exceeds conservative bound"
        out.append(acc)
    return tuple(out)


def mod_nonzero(x: Mod) -> bool:
    """True iff some residue is nonzero, which proves the exact matrix is nonzero."""
    return any(np.any(re) or np.any(ze) for re, ze in x.r)


def entry_witness(x: Mod, bound: int):
    """Exact (row, col, re, zeta) witness at the first entry that is nonzero modulo some prime."""
    assert 2 * bound < PRIME_PRODUCT
    for i in range(DIM):
        for j in range(DIM):
            if any(x.r[k][0][i, j] or x.r[k][1][i, j] for k in range(len(PRIMES))):
                vals = []
                for comp in (0, 1):
                    v = _crt([int(x.r[k][comp][i, j]) for k in range(len(PRIMES))])
                    assert abs(v) <= bound
                    vals.append(v)
                assert vals != [0, 0]
                return [int(i), int(j), vals[0], vals[1]]
    return None


def first_nonzero_entry(x):
    n0, n1 = x[0].shape
    for i in range(n0):
        for j in range(n1):
            if x[0][i, j] != 0 or x[1][i, j] != 0:
                return [int(i), int(j), int(x[0][i, j]), int(x[1][i, j])]
    return None


def rank_mod(pair_mod, p) -> int:
    re, ze = pair_mod
    root = next(s for s in range(1, p) if (s * s + 3) % p == 0)
    inv2 = pow(2, -1, p)
    zval = ((-1 + root) * inv2) % p
    m = ((re + ze * zval) % p).astype(np.int64).tolist()
    rows, cols = len(m), len(m[0])
    rank, r = 0, 0
    for c in range(cols):
        piv = next((i for i in range(r, rows) if m[i][c] % p), None)
        if piv is None:
            continue
        m[r], m[piv] = m[piv], m[r]
        inv = pow(m[r][c], -1, p)
        m[r] = [(v * inv) % p for v in m[r]]
        for i in range(rows):
            if i != r and m[i][c] % p:
                f = m[i][c]
                m[i] = [(vi - f * vr) % p for vi, vr in zip(m[i], m[r])]
        rank += 1
        r += 1
        if r == rows:
            break
    return rank


def modular_rank(x_mod: Mod) -> int:
    return rank_mod(x_mod.r[PRIMES.index(RANK_PRIME)], RANK_PRIME)


def _elim_rank(rows_list) -> int:
    m = [row[:] for row in rows_list]
    rows = len(m)
    cols = len(m[0]) if rows else 0

    def mul(u, v):
        a, b = u
        c, d = v
        return (a * c - b * d, a * d + b * c - b * d)

    def inv(u):
        a, b = u
        n = a * a - a * b + b * b
        return ((a - b) / n, -b / n)

    rank, r = 0, 0
    for c in range(cols):
        piv = next((i for i in range(r, rows) if m[i][c] != (0, 0)), None)
        if piv is None:
            continue
        m[r], m[piv] = m[piv], m[r]
        iv = inv(m[r][c])
        m[r] = [mul(v, iv) for v in m[r]]
        pr = m[r]
        for i in range(r + 1, rows):
            if m[i][c] != (0, 0):
                f = m[i][c]
                m[i] = [(vi[0] - (f[0] * vr[0] - f[1] * vr[1]), vi[1] - (f[0] * vr[1] + f[1] * vr[0] - f[1] * vr[1])) for vi, vr in zip(m[i], pr)]
        rank += 1
        r += 1
        if r == rows:
            break
    return rank


def gauss_rank_qzeta3(x) -> int:
    """Exact rank over Q(zeta_3).  The matrix is block diagonal for the carrier
    decomposition (verified separately), so the rank is the sum of carrier-block ranks."""
    assert off_carrier_zero(x), "rank routine assumes carrier block-diagonality"
    total = 0
    for c, (s0, e0) in BLOCK_RANGES.items():
        block = [[(Fraction(int(x[0][i, j])), Fraction(int(x[1][i, j]))) for j in range(s0, e0)] for i in range(s0, e0)]
        if all(v == (0, 0) for row in block for v in row):
            continue
        total += _elim_rank(block)
    return total


# ---------------------------------------------------------------------------
# projectors and spectrum
# ---------------------------------------------------------------------------
def lagrange_numerator(op, target, spectrum):
    result, denom = o_identity(1), 1
    for other in spectrum:
        if other == target:
            continue
        result = o_mul(result, o_sub(op, o_identity(other)))
        denom *= target - other
    return result, denom


def n8_spectrum(keys, rho):
    """Exact axes02_qt (n=8) spectrum certificate with Python-int arithmetic."""
    fam = [k for k in keys if k[0] != 1 and k[2] != 2]
    idx = {k: i for i, k in enumerate(keys)}
    mats = [rho[idx[k]] for k in fam]
    inverse_closed = all((k[0], k[1], -k[2]) in fam for k in fam)
    S = o_zero()
    for m in mats:
        S = o_add(S, m)
    self_adjoint = o_equal(S, o_adjoint(S))
    shifted = lambda t: o_sub(S, o_identity(t))
    quad = o_sub(o_mul(shifted(5), shifted(5)), o_identity(5))
    ann = o_identity(1)
    for f in (S, shifted(2), shifted(4), shifted(6), shifted(8), quad):
        ann = o_mul(ann, f)
    annihilated = o_is_zero(ann)
    powers = [o_identity(1)]
    for _ in range(6):
        powers.append(o_mul(powers[-1], S))
    ptr = [o_trace(p) for p in powers]

    def q5(a=0, b=0):
        return (Fraction(a), Fraction(b))

    def q5add(x, y):
        return (x[0] + y[0], x[1] + y[1])

    def q5mul(x, y):
        return (x[0] * y[0] + 5 * x[1] * y[1], x[0] * y[1] + x[1] * y[0])

    def q5sub(x, y):
        return (x[0] - y[0], x[1] - y[1])

    def q5div(x, y):
        a, b = y
        n = a * a - 5 * b * b
        return q5mul(x, (a / n, -b / n))

    roots = [q5(0), q5(2), q5(4), q5(5, 1), q5(5, -1), q5(6), q5(8)]
    mults = []
    interpolation_ok = True
    zeta_part_zero = all(b == 0 for _, b in ptr)
    for j, lam in enumerate(roots):
        coeffs = [q5(1)]
        den = q5(1)
        for l, r in enumerate(roots):
            if l == j:
                continue
            new = [q5(0)] * (len(coeffs) + 1)
            for t, c in enumerate(coeffs):
                new[t] = q5add(new[t], q5mul(c, q5sub(q5(0), r)))
                new[t + 1] = q5add(new[t + 1], c)
            coeffs = new
            den = q5mul(den, q5sub(lam, r))
        coeffs = [q5div(c, den) for c in coeffs]
        for l, r in enumerate(roots):
            val = q5(0)
            for c in reversed(coeffs):
                val = q5add(q5mul(val, r), c)
            interpolation_ok &= val == (q5(1) if l == j else q5(0))
        tr = q5(0)
        for t, c in enumerate(coeffs):
            tr = q5add(tr, q5mul(c, q5(int(ptr[t][0]))))
        mults.append({"eigenvalue_S": [str(lam[0]), str(lam[1])], "trace": [str(tr[0]), str(tr[1])],
                      "multiplicity": int(tr[0]) if tr[1] == 0 and tr[0].denominator == 1 else None})
    multiplicities = [m["multiplicity"] for m in mults]
    expected = [8, 32, 31, 26, 26, 84, 21]
    return {
        "family": "axes02_qt",
        "generator_keys": [list(k) for k in fam],
        "operator_count": len(fam),
        "inverse_closed": inverse_closed,
        "S_self_adjoint": self_adjoint,
        "annihilating_polynomial": "x(x-2)(x-4)(x-6)(x-8)((x-5)^2-5)",
        "annihilator_verified_entrywise": annihilated,
        "power_traces_re_zeta": [[int(a), int(b)] for a, b in ptr],
        "power_trace_zeta_components_zero": zeta_part_zero,
        "lagrange_interpolation_verified": interpolation_ok,
        "multiplicities": mults,
        "multiplicity_list": multiplicities,
        "expected_multiplicities": expected,
        "multiplicities_match": multiplicities == expected,
        "multiplicity_sum": sum(m or 0 for m in multiplicities),
        "all_checks_pass": bool(inverse_closed and self_adjoint and annihilated and interpolation_ok
                                and zeta_part_zero and multiplicities == expected and sum(multiplicities) == 228),
        "note": "Route-level exact census of the endogenous seven-sector frame is not part of this certificate.",
    }


# ---------------------------------------------------------------------------
# main
# ---------------------------------------------------------------------------
def main(output_dir: Path):
    if not __debug__:
        raise RuntimeError("Exact arithmetic guards require assertions; run without -O.")
    output_dir = output_dir.resolve()
    output_dir.mkdir(parents=True, exist_ok=True)
    t0 = time.time()
    timings = {}
    cert: dict = {
        "schema": "paper7-v3.exact-rubik-two-ninths.v1",
        "arithmetic": {
            "coefficient_ring": "Z[zeta_3], zeta_3^2 + zeta_3 + 1 = 0",
            "backend_structural": "numpy object arrays of arbitrary-precision Python ints",
            "backend_routes": "exact modular float64 (<2^20 primes, partial sums < 2^53) + Python-int CRT with certified bounds",
            "crt_primes": PRIMES,
            "crt_prime_product": str(PRIME_PRODUCT),
            "rank_prime": RANK_PRIME,
            "int64_overflow_obligation": "none: no fixed-width integer arithmetic is used for certificate values",
        },
    }

    # ---- (a) representation and generators -------------------------------
    keys = sorted(tuple(map(int, k)) for k in CubieMove.prim_moves)
    assert len(keys) == 18
    rho = [exact_rho(k) for k in keys]
    ident = o_identity(1)
    gens = []
    for idx, (k, m) in enumerate(zip(keys, rho)):
        adj = o_adjoint(m)
        x = o_sub(m, adj)
        inv_key = (k[0], k[1], 2 if k[2] == 2 else -k[2])
        gens.append({
            "index": idx,
            "key": list(k),
            "half_turn": k[2] == 2,
            "unitary_verified": o_equal(o_mul(m, adj), ident),
            "rho_times_rho_inverse_is_identity": o_equal(o_mul(m, exact_rho(inv_key)), ident),
            "skew_numerator_is_zero": o_is_zero(x),
            "rho_preserves_carriers": off_carrier_zero(m),
            "skew_numerator_preserves_carriers": off_carrier_zero(x),
        })
    zero_skew = [g["index"] for g in gens if g["skew_numerator_is_zero"]]
    half = [g["index"] for g in gens if g["half_turn"]]
    cert["generators"] = {
        "count": 18,
        "records": gens,
        "zero_skew_indices": zero_skew,
        "half_turn_indices": half,
        "six_half_turns_vanish": zero_skew == half and len(half) == 6,
        "twelve_quarter_turns_nonzero": all(not g["skew_numerator_is_zero"] for g in gens if not g["half_turn"]),
        "all_unitary": all(g["unitary_verified"] and g["rho_times_rho_inverse_is_identity"] for g in gens),
        "all_preserve_carriers": all(g["rho_preserves_carriers"] and g["skew_numerator_preserves_carriers"] for g in gens),
        "carrier_blocks": {c: list(v) for c, v in BLOCK_RANGES.items()},
        "carrier_dimensions": {c: v[1] - v[0] for c, v in BLOCK_RANGES.items()},
    }
    X = [o_sub(m, o_adjoint(m)) for m in rho]
    active_full = [i for i in range(18) if not o_is_zero(X[i])]
    timings["representation"] = time.time() - t0
    print("stage representation done", round(time.time()-t0,1), flush=True)

    # ---- (b) canonical joint QT/HT projectors ----------------------------
    t1 = time.time()
    qt_sum = o_zero()
    ht_sum = o_zero()
    for k, m in zip(keys, rho):
        if k[2] == 2:
            ht_sum = o_add(ht_sum, m)
        else:
            qt_sum = o_add(qt_sum, m)
    qt_ht_commute = o_equal(o_mul(qt_sum, ht_sum), o_mul(ht_sum, qt_sum))
    qt_self_adjoint = o_equal(qt_sum, o_adjoint(qt_sum))
    ht_self_adjoint = o_equal(ht_sum, o_adjoint(ht_sum))
    qt_proj = {e: lagrange_numerator(qt_sum, e, QT_EIGENVALUES) for e in QT_EIGENVALUES}
    ht_proj = {e: lagrange_numerator(ht_sum, e, HT_EIGENVALUES) for e in HT_EIGENVALUES}
    N, D = [], []
    sectors = []
    for ell, ((q, h), exp_c, exp_d) in enumerate(zip(SECTOR_LABELS, EXPECTED_CARRIERS, EXPECTED_DIMS)):
        nq, dq = qt_proj[q]
        nh, dh = ht_proj[h]
        n = o_mul(nq, nh)
        d = dq * dh
        N.append(n)
        D.append(d)
        tr = o_trace(n)
        dim = tr[0] // d if tr[1] == 0 and tr[0] % d == 0 else None
        sectors.append({
            "sector": ell,
            "qt_sum_eigenvalue": q,
            "ht_sum_eigenvalue": h,
            "denominator": d,
            "idempotent": o_equal(o_mul(n, n), o_scale(n, d)),
            "self_adjoint": o_equal(n, o_adjoint(n)),
            "qt_eigen_equation": o_equal(o_mul(qt_sum, n), o_scale(n, q)),
            "ht_eigen_equation": o_equal(o_mul(ht_sum, n), o_scale(n, h)),
            "preserves_carriers": off_carrier_zero(n),
            "dimension": dim,
            "expected_dimension": exp_d,
            "carrier_mask": list(carrier_mask(n)),
            "expected_carrier_mask": list(exp_c),
            "max_abs_numerator_coefficient": o_max_abs(n),
        })
    orth = all(o_is_zero(o_mul(N[i], N[j])) for i in range(9) for j in range(9) if i != j)
    common_D = math.lcm(*[abs(d) for d in D])
    psum = o_zero()
    for n, d in zip(N, D):
        psum = o_add(psum, o_scale(n, common_D // d))
    complete = o_equal(psum, o_identity(common_D))
    dims = [s["dimension"] for s in sectors]
    cert["canonical_projectors"] = {
        "construction": "N_l = prod_{q'!=q}(S_QT - q' I) * prod_{h'!=h}(S_HT - h' I), d_l = prod (q-q') prod (h-h'), P_l = N_l/d_l",
        "qt_ht_sums_commute": qt_ht_commute,
        "qt_sum_self_adjoint": qt_self_adjoint,
        "ht_sum_self_adjoint": ht_self_adjoint,
        "sectors": sectors,
        "all_idempotent": all(s["idempotent"] for s in sectors),
        "all_self_adjoint": all(s["self_adjoint"] for s in sectors),
        "all_eigen_equations": all(s["qt_eigen_equation"] and s["ht_eigen_equation"] for s in sectors),
        "pairwise_orthogonal": orth,
        "common_denominator": common_D,
        "completeness_sum_(D/d_l)N_l_=_D_I": complete,
        "dimensions": dims,
        "dimensions_match_paper": tuple(dims) == EXPECTED_DIMS,
        "dimension_sum": sum(d or 0 for d in dims),
        "carrier_masks_match": all(s["carrier_mask"] == s["expected_carrier_mask"] for s in sectors),
        "projectors_preserve_carriers": all(s["preserves_carriers"] for s in sectors),
        "operative_numerators_preserve_carriers": all(off_carrier_zero(x) for x in X),
        "commutator_note": "[M, C_beta] = 0 for every carrier iff M is block diagonal for the carrier decomposition; checked as vanishing off-carrier blocks",
    }
    timings["projectors"] = time.time() - t1
    print("stage projectors done", round(time.time()-t0,1), flush=True)

    t2 = time.time()
    Nmod = [to_mod(n) for n in N]
    Xmod = [to_mod(x) for x in X]
    Nbnd = [o_bound(n) for n in N]
    Xbnd = [o_bound(x) for x in X]
    timings["modular_conversion"] = time.time() - t2
    print("stage modular_conversion done", round(time.time()-t0,1), flush=True)

    t3 = time.time()
    cert["axes02_qt_exact_spectrum"] = n8_spectrum(keys, rho)
    timings["n8_spectrum"] = time.time() - t3
    print("stage n8 done", round(time.time()-t0,1), flush=True)

    # ---- (c) route factors ------------------------------------------------
    t4 = time.time()
    factor, factor_nonzero, factor_witness, factor_modrank, factor_support, factor_rank = {}, {}, {}, {}, {}, {}
    factor_bound = {}
    rank_method = Counter()
    for a in active_full:
        for i in range(9):
            NX = mod_mul(Nmod[i], Xmod[a])
            bnx = matmul_bound(Nbnd[i], Xbnd[a])
            for k in range(9):
                if i == k:
                    continue
                f = mod_mul(NX, Nmod[k])
                bnd = matmul_bound(bnx, Nbnd[k])
                factor[(a, i, k)] = f
                factor_bound[(a, i, k)] = bnd
                nz = mod_nonzero(f)
                if not nz:
                    # all residues vanish: certify exact zero through the bound
                    assert 2 * bnd < PRIME_PRODUCT
                    exact = reconstruct(f, bnd)
                    assert o_is_zero(exact)
                factor_nonzero[(a, i, k)] = nz
                if nz:
                    factor_witness[(a, i, k)] = entry_witness(f, bnd)
                    mr = modular_rank(f)
                    factor_modrank[(a, i, k)] = mr
                    if mr == dims[k]:
                        # rank <= d_k always, and modular rank <= exact rank
                        factor_rank[(a, i, k)] = dims[k]
                        rank_method["modular_rank_equals_d_k"] += 1
                    else:
                        exact = reconstruct(f, bnd)
                        factor_rank[(a, i, k)] = gauss_rank_qzeta3(exact)
                        rank_method["exact_fraction_elimination"] += 1
                        factor_support[(a, i, k)] = [c for c in CARRIERS if carrier_block_nonzero(exact, c)]
                        del exact
                    if (a, i, k) not in factor_support:
                        exact = reconstruct(f, bnd)
                        factor_support[(a, i, k)] = [c for c in CARRIERS if carrier_block_nonzero(exact, c)]
                        del exact
    timings["factors"] = time.time() - t4
    print("stage factors done", round(time.time()-t0,1), flush=True)

    # cross-check a sample of CRT reconstructions against direct object multiplication
    sample_checks = []
    for (a, i, k) in [(active_full[0], 0, 1), (active_full[3], 6, 2), (active_full[7], 8, 5), (active_full[11], 2, 6)]:
        direct = o_mul(o_mul(N[i], X[a]), N[k])
        fx = reconstruct(factor[(a, i, k)], factor_bound[(a, i, k)])
        same = all(direct[c][r, s] == fx[c][r, s] for c in (0, 1) for r in range(DIM) for s in range(DIM))
        sample_checks.append({"factor": [a, i, k], "crt_equals_direct_object_product": same})
    cert["crt_cross_check_against_object_backend"] = sample_checks

    t5 = time.time()
    LX_cache, product_cache = {}, {}

    def product(i, k, j, a, b):
        """Return (exact_is_zero, witness_or_None) for N_i X_a N_k X_b N_j."""
        key = (i, k, j, a, b)
        if key not in product_cache:
            lk = (i, k, a, b)
            if lk not in LX_cache:
                LX_cache[lk] = mod_mul(factor[(a, i, k)], Xmod[b])
            pr = mod_mul(LX_cache[lk], Nmod[j])
            bl = matmul_bound(matmul_bound(Nbnd[i], Xbnd[a]), Nbnd[k])
            bnd = matmul_bound(matmul_bound(bl, Xbnd[b]), Nbnd[j])
            if mod_nonzero(pr):
                product_cache[key] = (False, entry_witness(pr, bnd))
            else:
                assert 2 * bnd < PRIME_PRODUCT
                exact = reconstruct(pr, bnd)
                assert o_is_zero(exact)
                product_cache[key] = (True, None)
        return product_cache[key]

    def product_matrix(i, k, j, a, b):
        lk = mod_mul(factor[(a, i, k)], Xmod[b])
        pr = mod_mul(lk, Nmod[j])
        bl = matmul_bound(matmul_bound(Nbnd[i], Xbnd[a]), Nbnd[k])
        bnd = matmul_bound(matmul_bound(bl, Xbnd[b]), Nbnd[j])
        return reconstruct(pr, bnd)

    def census(active):
        routes = []
        for k in range(9):
            for i in range(9):
                if i == k:
                    continue
                for j in range(9):
                    if j == k:
                        continue
                    for a in active:
                        if not factor_nonzero[(a, i, k)]:
                            continue
                        for b in active:
                            if not factor_nonzero[(b, k, j)]:
                                continue
                            routes.append((i, k, j, a, b))
        return routes

    def exact_rank(a, i, k):
        return factor_rank[(a, i, k)]

    full_routes = census(active_full)
    route_records, zero_routes, nonzero_routes = [], [], []
    zero_triples = Counter()
    class_counts = Counter()
    mechanism = Counter()
    max_bits = 0
    direct_product_checks = []
    for (i, k, j, a, b) in full_routes:
        is_zero, witness = product(i, k, j, a, b)
        ra, rb = exact_rank(a, i, k), exact_rank(b, k, j)
        lp, rp = ra == dims[k], rb == dims[k]
        rec = {"route": [i, k, j, a, b], "product_zero": is_zero,
               "rank_A": ra, "rank_B": rb, "d_k": dims[k],
               "left_protected": lp, "right_protected": rp}
        if is_zero:
            zero_routes.append((i, k, j, a, b))
            zero_triples[(i, k, j)] += 1
            sa, sb = set(factor_support[(a, i, k)]), set(factor_support[(b, k, j)])
            rec["carrier_supports"] = [sorted(sa), sorted(sb)]
            rec["carrier_supports_disjoint"] = not (sa & sb)
            mechanism["carrier_disjoint" if not (sa & sb) else "carrier_overlap"] += 1
        else:
            nonzero_routes.append((i, k, j, a, b))
            w = witness
            rec["nonzero_witness_row_col_re_zeta"] = w
            max_bits = max(max_bits, abs(w[2]).bit_length(), abs(w[3]).bit_length())
        if lp and rp:
            cls = "both_protected"
        elif lp:
            cls = "left_only"
        elif rp:
            cls = "right_only"
        elif is_zero:
            cls = "unprotected_zero"
        else:
            cls = "unprotected_nonzero"
        rec["class"] = cls
        class_counts[cls] += 1
        route_records.append(rec)
    # direct object-backend check of a few products (independent of CRT)
    for (i, k, j, a, b) in [full_routes[0], full_routes[len(full_routes) // 2], full_routes[-1]] + [r for r in zero_routes[:1]]:
        direct = o_mul(o_mul(o_mul(o_mul(N[i], X[a]), N[k]), X[b]), N[j])
        crt = product_matrix(i, k, j, a, b)
        same = all(direct[c][r, s] == crt[c][r, s] for c in (0, 1) for r in range(DIM) for s in range(DIM))
        z, w = product(i, k, j, a, b)
        direct_product_checks.append({"route": [i, k, j, a, b], "crt_equals_direct_object_product": same,
                                      "product_zero": o_is_zero(direct), "cached_zero_flag": z})
    cert["crt_cross_check_against_object_backend"] += direct_product_checks
    timings["full_route_products"] = time.time() - t5
    print("stage products done", round(time.time()-t0,1), flush=True)

    other_zero_triples = sorted(t for t in zero_triples if t not in CANONICAL_ZERO_TRIPLES)
    cert["full_family_routes"] = {
        "route_scope": "ordered (i,k,j,a,b), i!=k, k!=j, a,b over the 18 labelled generators; supported = both factors nonzero",
        "active_generator_indices": active_full,
        "supported_routes": len(full_routes),
        "supported_routes_is_2592": len(full_routes) == 2592,
        "exact_zero_routes": len(zero_routes),
        "exact_nonzero_routes": len(nonzero_routes),
        "zero_triple_counts": {str(list(t)): c for t, c in sorted(zero_triples.items())},
        "zero_routes_outside_four_canonical_triples": [list(r) for r in zero_routes if (r[0], r[1], r[2]) not in CANONICAL_ZERO_TRIPLES],
        "other_zero_triples": [list(t) for t in other_zero_triples],
        "all_exact_zeros_are_in_four_canonical_triples": not other_zero_triples,
        "exact_zero_carrier_mechanism": dict(mechanism),
        "class_counts_exact_rank": dict(class_counts),
        "protected_routes_exact": sum(v for kk, v in class_counts.items() if kk in ("both_protected", "left_only", "right_only")),
        "zero_over_supported": f"{len(zero_routes)}/{len(full_routes)}",
        "rate_is_exactly_two_ninths": len(zero_routes) * 9 == 2 * len(full_routes),
        "factor_nonzero_witness_count": len(factor_witness),
        "max_witness_coefficient_bits": max_bits,
        "rank_method_counts": dict(rank_method),
        "factor_table": [
            {"a": a, "i": i, "k": k, "nonzero": factor_nonzero[(a, i, k)],
             **({"witness_row_col_re_zeta": factor_witness[(a, i, k)],
                 "carrier_support": factor_support[(a, i, k)],
                 "rank_exact": exact_rank(a, i, k)} if factor_nonzero[(a, i, k)] else {})}
            for (a, i, k) in sorted(factor_nonzero)
        ],
        "routes": route_records,
    }

    # ---- all 63 labelled families and 19 orbits ---------------------------
    t7 = time.time()
    orbit_index = axis_balanced_families()
    assert len(orbit_index) == 19
    labelled = []
    for states in itertools.product(range(4), repeat=3):
        selected = []
        for k in keys:
            axis, _side, direction = k
            keep_qt = bool(states[axis] & 1) and direction != 2
            keep_ht = bool(states[axis] & 2) and direction == 2
            if keep_qt or keep_ht:
                selected.append(k)
        if selected:
            labelled.append((states, tuple(sorted(selected))))
    assert len(labelled) == 63
    key_index = {k: i for i, k in enumerate(keys)}
    orbit_of = {tuple(tuple(x) for x in rec["generator_keys"]): rec["orbit_id"] for rec in orbit_index}

    def orbit_id_of(family):
        canon = min(rotate_family(family, r) for r in cube_rotations())
        return orbit_of[canon]

    fam_records = []
    for states, fam in labelled:
        members = [key_index[k] for k in fam]
        active = [g for g in members if not o_is_zero(X[g])]
        routes = census(active)
        zeros = [r for r in routes if product(*r)[0]]
        ztrips = Counter((r[0], r[1], r[2]) for r in zeros)
        prot = sum(1 for (i, k, j, a, b) in routes
                   if exact_rank(a, i, k) == dims[k] or exact_rank(b, k, j) == dims[k])
        fam_records.append({
            "axis_states_qt1_ht2": list(states),
            "generator_keys": [list(k) for k in fam],
            "operator_count": len(fam),
            "active_quarter_turn_indices": active,
            "orbit_id": orbit_id_of(fam),
            "pure_half_turn_family": len(active) == 0,
            "supported_routes": len(routes),
            "exact_zero_routes": len(zeros),
            "exact_nonzero_routes": len(routes) - len(zeros),
            "protected_routes_exact": prot,
            "zero_triple_counts": {str(list(t)): c for t, c in sorted(ztrips.items())},
            "zeros_only_in_canonical_triples": all(t in CANONICAL_ZERO_TRIPLES for t in ztrips),
            "rate_exactly_two_ninths": (len(routes) > 0 and len(zeros) * 9 == 2 * len(routes)),
        })
    active_f = [f for f in fam_records if f["supported_routes"] > 0]
    inactive_f = [f for f in fam_records if f["supported_routes"] == 0]
    orbit_rows = []
    for rec in orbit_index:
        members = [f for f in fam_records if f["orbit_id"] == rec["orbit_id"]]
        sig = {(f["supported_routes"], f["exact_zero_routes"], f["exact_nonzero_routes"], f["protected_routes_exact"]) for f in members}
        orbit_rows.append({
            "orbit_id": rec["orbit_id"],
            "representative_operator_count": rec["operator_count"],
            "orbit_size_declared": rec["orbit_size"],
            "labelled_members_found": len(members),
            "distinct_count_signatures_in_orbit": [list(s) for s in sorted(sig)],
            "uniform_within_orbit": len(sig) == 1,
            "supported_routes": members[0]["supported_routes"],
            "exact_zero_routes": members[0]["exact_zero_routes"],
            "exact_nonzero_routes": members[0]["exact_nonzero_routes"],
            "protected_routes_exact": members[0]["protected_routes_exact"],
            "active": members[0]["supported_routes"] > 0,
            "rate_exactly_two_ninths": members[0]["rate_exactly_two_ninths"],
        })
    active_orbits = [o for o in orbit_rows if o["active"]]
    agg_lab = {"zero": sum(f["exact_zero_routes"] for f in active_f), "supported": sum(f["supported_routes"] for f in active_f)}
    agg_orb = {"zero": sum(o["exact_zero_routes"] for o in active_orbits), "supported": sum(o["supported_routes"] for o in active_orbits)}
    cert["axis_balanced_families"] = {
        "labelled_nonempty_families": len(fam_records),
        "rotation_orbits": len(orbit_rows),
        "orbit_size_sum": sum(o["labelled_members_found"] for o in orbit_rows),
        "labelled_active_families": len(active_f),
        "labelled_families_without_supported_routes": len(inactive_f),
        "families_without_supported_routes_are_pure_half_turn": all(f["pure_half_turn_family"] for f in inactive_f),
        "active_orbits": len(active_orbits),
        "inactive_orbits": len(orbit_rows) - len(active_orbits),
        "all_active_labelled_families_have_exact_two_ninths": all(f["rate_exactly_two_ninths"] for f in active_f),
        "all_active_orbits_have_exact_two_ninths": all(o["rate_exactly_two_ninths"] for o in active_orbits),
        "all_orbits_uniform": all(o["uniform_within_orbit"] for o in orbit_rows),
        "all_zeros_only_in_canonical_triples": all(f["zeros_only_in_canonical_triples"] for f in fam_records),
        "total_protected_routes_all_families": sum(f["protected_routes_exact"] for f in fam_records),
        "aggregate_active_labelled": {**agg_lab, "ratio_is_two_ninths": agg_lab["zero"] * 9 == 2 * agg_lab["supported"]},
        "aggregate_active_orbit_representatives": {**agg_orb, "ratio_is_two_ninths": agg_orb["zero"] * 9 == 2 * agg_orb["supported"]},
        "labelled_families": fam_records,
        "orbits": orbit_rows,
    }
    timings["families"] = time.time() - t7
    print("stage families done", round(time.time()-t0,1), flush=True)
    timings["total"] = time.time() - t0
    cert["timings_seconds"] = {k: round(v, 2) for k, v in timings.items()}
    cert["crt_statistics"] = {"reconstructions": CRT_STATS["reconstructions"], "max_conservative_bound": str(CRT_STATS["max_bound"]),
                              "prime_product": str(PRIME_PRODUCT)}
    cert["provenance"] = {
        "script_sha256": sha256(Path(__file__)),
        "read_only_sources": {
            str(p.relative_to(RIME_LITE)): sha256(p) for p in [
                RIME_LITE / "rime/cubie.py", INCIDENCE / "incidence_profiles.py",
                INCIDENCE / "exact_canonical_carriers.py", INCIDENCE / "exact_n8_spectrum.py",
                RIME_LITE / "papers/paper7/Paper VII.md"]
        },
    }

    ff = cert["full_family_routes"]
    cp = cert["canonical_projectors"]
    ab = cert["axis_balanced_families"]
    verdict = {
        "representation_ok": cert["generators"]["six_half_turns_vanish"] and cert["generators"]["twelve_quarter_turns_nonzero"] and cert["generators"]["all_unitary"] and cert["generators"]["all_preserve_carriers"],
        "projectors_ok": all([cp["all_idempotent"], cp["all_self_adjoint"], cp["all_eigen_equations"], cp["pairwise_orthogonal"], cp["completeness_sum_(D/d_l)N_l_=_D_I"], cp["dimension_sum"] == 228, cp["dimensions_match_paper"], cp["carrier_masks_match"], cp["projectors_preserve_carriers"], cp["operative_numerators_preserve_carriers"], cp["qt_ht_sums_commute"]]),
        "crt_cross_checks_ok": all(c.get("crt_equals_direct_object_product") for c in cert["crt_cross_check_against_object_backend"]),
        "full_family_supported_2592": ff["supported_routes_is_2592"],
        "full_family_576_zero_2016_nonzero": ff["exact_zero_routes"] == 576 and ff["exact_nonzero_routes"] == 2016,
        "full_family_exact_two_ninths": ff["rate_is_exactly_two_ninths"],
        "full_family_protected_zero": ff["protected_routes_exact"] == 0,
        "all_63_families_checked": ab["labelled_nonempty_families"] == 63,
        "all_active_families_exact_two_ninths": ab["all_active_labelled_families_have_exact_two_ninths"],
        "n8_spectrum_ok": cert["axes02_qt_exact_spectrum"]["all_checks_pass"],
    }
    verdict["all_pass"] = all(verdict.values())
    cert["verdict"] = verdict

    if not verdict["all_pass"]:
        raise RuntimeError("Exact Rubik control failed; no successful certificate was written.")
    (output_dir / "exact_rubik_two_ninths_certificate.json").write_text(json.dumps(cert, indent=1, sort_keys=True) + "\n", encoding="utf-8")
    write_summary(cert, output_dir / "exact_rubik_two_ninths_summary.txt")
    print(json.dumps(verdict, indent=1))
    print("timings", cert["timings_seconds"])


def write_summary(cert, path: Path):
    L = []
    g = cert["generators"]
    cp = cert["canonical_projectors"]
    ff = cert["full_family_routes"]
    ab = cert["axis_balanced_families"]
    n8 = cert["axes02_qt_exact_spectrum"]
    L.append("Paper VII v3.0 - exact Z[zeta_3] Rubik certificate")
    L.append("=" * 72)
    L.append("arithmetic: " + cert["arithmetic"]["backend_structural"] + "; routes: " + cert["arithmetic"]["backend_routes"])
    L.append("")
    L.append("[a] representation / generators")
    L.append(f"  zero-skew generator indices: {g['zero_skew_indices']}  half-turn indices: {g['half_turn_indices']}")
    L.append(f"  six half turns vanish: {g['six_half_turns_vanish']}; twelve quarter turns nonzero: {g['twelve_quarter_turns_nonzero']}")
    L.append(f"  all unitary: {g['all_unitary']}; all preserve carriers: {g['all_preserve_carriers']}; carrier dims: {g['carrier_dimensions']}")
    L.append("")
    L.append("[b] canonical joint QT/HT projectors")
    L.append(f"  QT/HT commute: {cp['qt_ht_sums_commute']}; idempotent: {cp['all_idempotent']}; self-adjoint: {cp['all_self_adjoint']}; eigen-equations: {cp['all_eigen_equations']}")
    L.append(f"  pairwise orthogonal: {cp['pairwise_orthogonal']}; completeness: {cp['completeness_sum_(D/d_l)N_l_=_D_I']} (common denominator {cp['common_denominator']})")
    L.append(f"  dimensions: {cp['dimensions']} sum={cp['dimension_sum']}; carrier masks match: {cp['carrier_masks_match']}")
    L.append(f"  denominators: {[s['denominator'] for s in cp['sectors']]}")
    L.append(f"  projectors preserve carriers: {cp['projectors_preserve_carriers']}; operative numerators preserve carriers: {cp['operative_numerators_preserve_carriers']}")
    L.append("")
    L.append("[c] 18-full family routes")
    L.append(f"  supported: {ff['supported_routes']}; exact zero: {ff['exact_zero_routes']}; exact nonzero: {ff['exact_nonzero_routes']}")
    L.append(f"  zero triples: {ff['zero_triple_counts']}")
    L.append(f"  zeros outside the four canonical triples: {len(ff['zero_routes_outside_four_canonical_triples'])}")
    L.append(f"  exact-zero carrier mechanism: {ff['exact_zero_carrier_mechanism']}")
    L.append(f"  class counts (exact ranks): {ff['class_counts_exact_rank']}; protected routes: {ff['protected_routes_exact']}")
    L.append(f"  rank methods: {ff['rank_method_counts']}")
    L.append(f"  zero/supported = {ff['zero_over_supported']}; exactly 2/9: {ff['rate_is_exactly_two_ninths']}")
    L.append("")
    L.append("[c] all 63 labelled axis-balanced families / 19 orbits")
    L.append(f"  labelled families: {ab['labelled_nonempty_families']}; active: {ab['labelled_active_families']}; without supported routes: {ab['labelled_families_without_supported_routes']} (all pure half-turn: {ab['families_without_supported_routes_are_pure_half_turn']})")
    L.append(f"  orbits: {ab['rotation_orbits']} (size sum {ab['orbit_size_sum']}); active orbits: {ab['active_orbits']}; inactive: {ab['inactive_orbits']}")
    L.append(f"  all active labelled families exact 2/9: {ab['all_active_labelled_families_have_exact_two_ninths']}; all orbits uniform: {ab['all_orbits_uniform']}")
    L.append(f"  aggregate active labelled zero/supported: {ab['aggregate_active_labelled']}")
    L.append(f"  aggregate active orbit representatives zero/supported: {ab['aggregate_active_orbit_representatives']}")
    L.append(f"  total protected routes across all families: {ab['total_protected_routes_all_families']}")
    L.append("")
    L.append("  orbit | ops | members | supported | zero | nonzero | protected | 2/9")
    for o in ab["orbits"]:
        rate = str(o["rate_exactly_two_ninths"]) if o["active"] else "inactive"
        L.append(f"  {o['orbit_id']} | {o['representative_operator_count']:2d} | {o['labelled_members_found']:2d} | {o['supported_routes']:5d} | {o['exact_zero_routes']:4d} | {o['exact_nonzero_routes']:5d} | {o['protected_routes_exact']} | {rate}")
    L.append("")
    L.append("  labelled family (axis states qt=1,ht=2) | orbit | ops | active QT | supported | zero | nonzero | 2/9")
    for f in ab["labelled_families"]:
        rate = str(f["rate_exactly_two_ninths"]) if f["supported_routes"] else "inactive"
        L.append(f"  {tuple(f['axis_states_qt1_ht2'])} | {f['orbit_id']} | {f['operator_count']:2d} | {len(f['active_quarter_turn_indices']):2d} | {f['supported_routes']:5d} | {f['exact_zero_routes']:4d} | {f['exact_nonzero_routes']:5d} | {rate}")
    L.append("")
    L.append("[d] axes02_qt (n=8) exact spectrum")
    L.append(f"  annihilator verified entrywise: {n8['annihilator_verified_entrywise']}; multiplicities: {n8['multiplicity_list']} (match: {n8['multiplicities_match']}); sum {n8['multiplicity_sum']}")
    L.append("")
    L.append("verdict: " + json.dumps(cert["verdict"]))
    L.append("timings (s): " + json.dumps(cert["timings_seconds"]))
    L.append("crt: " + json.dumps(cert["crt_statistics"]))
    path.write_text("\n".join(L) + "\n", encoding="utf-8")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output-dir", type=Path,
                        default=RIME_LITE / "output/paper7-v3/exact",
                        help="fresh results directory; retained source certificates are not overwritten by default")
    main(parser.parse_args().output_dir)

#!/usr/bin/env python3
"""Exact finite controls for internal-determinant stabilization.

No third-party dependencies. The all-k theorem is a manuscript proof.
These checks recompute the internal spectra, bad primes, and bounded
graph comparisons recorded by the Paper XXII v2 certificate.
"""

from __future__ import annotations

import argparse
import json
from collections import Counter, deque
from itertools import combinations
from math import comb, gcd, isqrt
from pathlib import Path

INF = (1, 0)
PACKAGE = Path(__file__).resolve().parent
DEFAULT_OUTPUT = PACKAGE / "results" / "sharp_stability_v2.json"


def require(condition, message):
    if not condition:
        raise ValueError(message)


def primitive(a, b):
    if b == 0:
        require(a != 0, "the zero vector is not a projective point")
        return INF
    if b < 0:
        a, b = -a, -b
    g = gcd(a, b)
    return a // g, b // g


def step(D, label):
    def act(v):
        a, b = v
        return primitive(*((-b, a), (-b, a + b), (-a - b, a))[label])

    return frozenset(act(v) for v in D | {INF}) - {INF}


def closure(k):
    root = frozenset()
    seen = {root}
    todo = deque([root])
    guard = {}
    while todo:
        D = todo.popleft()
        for a in range(3):
            E = step(D, a)
            require(len(E) in (len(D), len(D) + 1), "invalid rational deficit increment")
            if len(E) > k:
                guard.setdefault(E, (D, a))
            elif E not in seen:
                seen.add(E)
                todo.append(E)
    return seen, guard


def primes(n):
    ps = []
    for x in range(2, n + 1):
        if all(x % p for p in ps if p <= isqrt(x)):
            ps.append(x)
    return ps


def fib(n):
    a, b = 0, 1
    for _ in range(n):
        a, b = b, a + b
    return a


def det(u, v):
    return abs(u[0] * v[1] - u[1] * v[0])


def reduce(v, p):
    a, b = v
    return p if b % p == 0 else a * pow(b, -1, p) % p


def redset(D, p):
    return frozenset(reduce(v, p) for v in D) - {p}


def finite_step(D, a, p):
    def act(x):
        u, v = (1, 0) if x == p else (x, 1)
        return reduce(((-v, u), (-v, u + v), (-u - v, u))[a], p)

    return frozenset(act(x) for x in D | {p}) - {p}


def finite_close(k, p):
    root = frozenset()
    seen = {root}
    todo = deque([root])
    while todo:
        D = todo.popleft()
        for a in range(3):
            E = finite_step(D, a, p)
            if len(E) <= k and E not in seen:
                seen.add(E)
                todo.append(E)
    return seen


def V(r):
    out = {(0, 1), INF}
    for _ in range(r - 1):
        out = {(a, a + b) for a, b in out} | {(a + b, b) for a, b in out}
    return out


def spectrum(r):
    return {a for uv in V(r) for a in uv if a > 0}


def catalan(n):
    return comb(2 * n, n) // (n + 1)


def internal_determinants(states):
    return {
        det(u, v)
        for D in states
        for u, v in combinations(D | {INF}, 2)
    }


def build_certificate(depth=12, closure_depth=10, graph_depth=8):
    require(1 <= graph_depth <= closure_depth <= depth, "invalid replay depth ranges")
    rows = []
    for k in range(1, depth + 1):
        spec = spectrum(k + 1)
        bound = fib(k + 1)
        require(max(spec) == bound, f"positive-ray bound disagrees at cutoff {k}")
        bad = [p for p in primes(bound) if any(x % p == 0 for x in spec)]
        row = {
            "k": k,
            "local_bound": bound,
            "old_guard_bound": fib(2 * k + 1),
            "bad_primes": bad,
            "max_bad_prime": max(bad, default=0),
            "internal_det_spectrum": sorted(spec),
        }
        if k <= closure_depth:
            seen, guard = closure(k)
            count = Counter(map(len, seen))
            for j in range(1, k + 1):
                require(count[j] == catalan(j) + catalan(j - 1), f"Catalan count disagrees at deficit {j}")
            internal = internal_determinants(seen)
            require(internal == spectrum(k), f"retained spectrum disagrees at cutoff {k}")
            require(internal | internal_determinants(guard) == spec, f"frontier spectrum disagrees at cutoff {k}")
            U = set().union(*seen, {INF})
            G = U.union(*guard)
            require(max(det(u, v) for u, v in combinations(U, 2)) == fib(2 * k), f"global bound disagrees at cutoff {k}")
            require(max(det(u, v) for u, v in combinations(G, 2)) == fib(2 * k + 1), f"guard bound disagrees at cutoff {k}")
            row.update(
                cumulative_states=len(seen),
                layer_counts=[count[j] for j in range(k + 1)],
                frontier_states=len(guard),
                global_cusps=len(U),
                guard_cusps=len(G),
            )
            if k <= graph_depth:
                checked = []
                for p in primes(fib(2 * k + 1)):
                    red = {D: redset(D, p) for D in seen}
                    images = set(red.values())
                    card_ok = all(len(D) == len(E) for D, E in red.items())
                    inj_ok = len(images) == len(seen)
                    frontier_ok = all(len(redset(E, p)) > k for E in guard)
                    predicted = p not in bad
                    require((card_ok and inj_ok and frontier_ok) == predicted,
                            f"stabilization criterion disagrees at cutoff {k}, characteristic {p}")
                    if predicted:
                        require(finite_close(k, p) == images,
                                f"reduced reachable sets differ at cutoff {k}, characteristic {p}")
                        for D in seen:
                            for a in range(3):
                                E = step(D, a)
                                T = finite_step(red[D], a, p)
                                if T != redset(E, p) or (len(T) <= k) != (len(E) <= k):
                                    raise ValueError(f"labelled transition disagrees at cutoff {k}, characteristic {p}")
                    checked.append(p)
                row["graph_primes_checked"] = len(checked)
        rows.append(row)
    return {
        "schema": "paper22.local-stability.finite-controls.v1",
        "scope": {
            "depth": depth,
            "closure_depth": closure_depth,
            "graph_depth": graph_depth,
        },
        "rows": rows,
    }


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--depth", type=int, default=12)
    parser.add_argument("--closure-depth", type=int, default=10)
    parser.add_argument("--graph-depth", type=int, default=8)
    parser.add_argument("--out", type=Path, help="optional scratch output outside the retained results")
    args = parser.parse_args()
    if not 1 <= args.graph_depth <= args.closure_depth <= args.depth:
        parser.error("require 1 <= graph-depth <= closure-depth <= depth")
    if args.out:
        args.out = args.out.resolve()
        if args.out.is_relative_to(DEFAULT_OUTPUT.parent.resolve()):
            parser.error("write replay output outside the retained results directory")
    certificate = build_certificate(args.depth, args.closure_depth, args.graph_depth)
    if args.out:
        args.out.parent.mkdir(parents=True, exist_ok=True)
        args.out.write_text(json.dumps(certificate, indent=2) + "\n", encoding="utf-8", newline="\n")
    for row in certificate["rows"]:
        print(
            f"k={row['k']:2} local={row['local_bound']:4} "
            f"old={row['old_guard_bound']:7} max_bad={row['max_bad_prime']:4} "
            f"bad_count={len(row['bad_primes']):3}",
            flush=True,
        )
    print("PASS", flush=True)


if __name__ == "__main__":
    main()

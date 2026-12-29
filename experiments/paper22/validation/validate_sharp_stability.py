#!/usr/bin/env python3
"""Replay the Paper XXII v2 internal-determinant certificate."""

from __future__ import annotations

import json
import sys
from pathlib import Path

PACKAGE = Path(__file__).resolve().parents[1]
if str(PACKAGE) not in sys.path:
    sys.path.insert(0, str(PACKAGE))

from sharp_stability import (  # noqa: E402
    DEFAULT_OUTPUT,
    INF,
    build_certificate,
    closure,
    finite_close,
    redset,
)
from farey_catalan_structure import anchored_farey_candidates, same_level_component_sizes  # noqa: E402


def require(condition, message):
    if not condition:
        raise SystemExit(message)


def main():
    recorded = json.loads(DEFAULT_OUTPUT.read_text(encoding="utf-8"))
    require(recorded["scope"] == {"depth": 12, "closure_depth": 10, "graph_depth": 8},
            "sharp-stability certificate has the wrong replay scope")
    rebuilt = build_certificate()
    require(recorded == rebuilt, "sharp-stability certificate differs from replay")

    rows = {row["k"]: row for row in recorded["rows"]}
    require(37 not in rows[8]["bad_primes"], "k=8 should not list 37 as bad")
    require(23 in rows[8]["bad_primes"], "k=8 should list 23 as bad")
    require(53 not in rows[9]["bad_primes"], "k=9 should not list 53 as bad")
    require(rows[9]["local_bound"] == 55, "k=9 local bound should be F_10")

    retained, _ = closure(10)
    for k in range(11):
        types = anchored_farey_candidates(k)
        geometric = set().union(*types.values())
        require(len(geometric) == sum(map(len, types.values())), f"overlapping anchor types at deficit {k}")
        require({frozenset(D) for D in geometric} == {D for D in retained if len(D) == k},
                f"geometric and transition registries differ at deficit {k}")
        if k in (5, 6):
            expected = [8, 12, 12, 24] if k == 5 else [29] * 6
            require(same_level_component_sizes(geometric) == expected,
                    f"same-level component sizes differ at deficit {k}")

    seen, guard = closure(8)
    require(all(len(redset(D, 23)) == len(D) for D in seen), "k=8 retained state shrinks at 23")
    require(sum(len(redset(E, 23)) <= 8 for E in guard) == 16, "k=8 frontier fold count differs at 23")
    images = {redset(D, 37) for D in seen}
    require(len(images) == len(seen), "k=8 reduction at 37 is not injective")
    require(all(len(redset(E, 37)) > 8 for E in guard), "k=8 frontier folds at 37")
    require(finite_close(8, 37) == images, "k=8 finite-field graph differs at 37")
    registry = set().union(*seen, {INF})
    reduced = {37 if v[1] % 37 == 0 else (v[0] * pow(v[1], -1, 37)) % 37 for v in registry}
    require(len(registry) == 320, "k=8 cumulative registry size changed")
    require(len(reduced) == 38, "k=8 registry does not fill P^1(F_37)")

    seen9, guard9 = closure(9)
    images9 = {redset(D, 53) for D in seen9}
    require(len(images9) == len(seen9), "k=9 reduction at 53 is not injective")
    require(all(len(redset(E, 53)) > 9 for E in guard9), "k=9 frontier folds at 53")
    require(finite_close(9, 53) == images9, "k=9 finite-field graph differs at 53")
    print("PASS_LOCAL_PAPER22_SHARP_STABILITY")


if __name__ == "__main__":
    main()

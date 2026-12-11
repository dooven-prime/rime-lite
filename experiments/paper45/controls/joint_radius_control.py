"""Bounded raw-letter BFS for the XLV v2 joint-distance formulas."""

from __future__ import annotations

import argparse
from collections import Counter, deque
import json
from math import comb, factorial
from pathlib import Path


def require(condition, message):
    if not condition:
        raise ValueError(message)


def successor(state, letter):
    placed, log = state
    if letter == "p":
        return (placed[-1:] + placed[:-1], log)
    left, right = placed[:2]
    if not right:
        return state
    return ((left | right, 0, *placed[2:]), log + ((left, right, left | right),) if left else log)


def atom_successor(state, letter):
    placed, log = state
    n = len(placed)
    target = [0] * n
    for atom in range(n):
        sites = [site for site, packet in enumerate(placed) if packet & (1 << atom)]
        require(len(sites) == 1, "atoms must form a partition")
        site = sites[0]
        image = (site + 1) % n if letter == "p" else (0 if site == 1 else site)
        target[image] |= 1 << atom
    event = ((placed[0], placed[1], placed[0] | placed[1]),) if letter == "d" and all(placed[:2]) else ()
    return tuple(target), log + event


def packed_target(n, rank):
    seed = (tuple(1 << i for i in range(n)), ())
    if rank == n:
        target = seed
        for _ in range(n - 1):
            target = successor(target, "p")
        return target
    merges = n - rank
    carrier = 1 << 1
    log = []
    for i in range(merges):
        right = 1 << ((i + 2) % n)
        log.append((carrier, right, carrier | right))
        carrier |= right
    placed = [0] * n
    placed[merges] = carrier
    for atom in range(merges + 2, n + 1):
        placed[atom - 1] = 1 << (atom % n)
    return tuple(placed), tuple(log)


def profile(n):
    seed = (tuple(1 << i for i in range(n)), ())
    distance, ways, queue = {seed: 0}, {seed: 1}, deque([seed])
    while queue:
        state = queue.popleft()
        for letter in "pd":
            target = successor(state, letter)
            require(target == atom_successor(state, letter), "independent atom update differs")
            value = distance[state] + 1
            if target not in distance:
                distance[target], ways[target] = value, ways[state]
                queue.append(target)
            elif distance[target] == value:
                ways[target] += ways[state]
    radius = (3 * n - 4) * (n + 1) // 2
    expected_total = sum(factorial(n) // factorial(s) * s * comb(n, s) for s in range(1, n + 1))
    require(len(distance) == expected_total, "joint cardinality differs")
    require(max(distance.values()) == radius, "global radius differs")
    ranks = {}
    for rank in range(1, n + 1):
        states = {state: value for state, value in distance.items() if sum(bool(x) for x in state[0]) == rank}
        maximum = max(states.values())
        expected = n - 1 if rank == n else radius - rank * (rank + 1) // 2 + 1
        maximizers = [state for state, value in states.items() if value == maximum]
        require(maximum == expected and maximizers == [packed_target(n, rank)], "rank extremal classification differs")
        ranks[str(rank)] = {"objects": len(states), "radius": maximum, "maximizers": len(maximizers)}
        for deficit in range(radius + 1):
            cumulative = sum(value >= radius - deficit for value in states.values())
            if rank < n:
                require(cumulative * 2 ** (rank * (rank - 1)) <= 4 ** (deficit + 1), "weighted deficit bound fails")
    layers = Counter(radius - value for value in distance.values())
    require([layers[k] for k in range(3)] == [1, 2, 4], "first three layers differ")
    for deficit in range(radius + 1):
        cumulative = sum(value for k, value in layers.items() if k <= deficit)
        require(3 * cumulative + 4 <= 3 * (deficit + 1) + 4 ** (deficit + 2), "geometric deficit bound fails")
    endpoint = tuple([0] * (n - 1) + [(1 << n) - 1])
    endpoint_distance = min(value for state, value in distance.items() if state[0] == endpoint)
    endpoint_words = sum(ways[state] for state, value in distance.items()
                         if state[0] == endpoint and value == endpoint_distance)
    require(endpoint_distance == 3 * n - 4 and endpoint_words == 1, "endpoint minimum or uniqueness differs")
    require(ways[packed_target(n, 1)] == 1, "farthest object's shortest word is not unique")
    quotient = {}
    for state, value in distance.items():
        placed, log = state
        key = (None if sum(bool(x) for x in placed) == 1 else placed, log)
        quotient[key] = min(quotient.get(key, value), value)
    require(max(quotient.values()) == radius - 2, "minimum-log quotient radius differs")
    quotient_maximizers = sum(value == radius - 2 for value in quotient.values())
    require(quotient_maximizers == (2 if n == 3 else 1), "quotient extremal classification differs")
    return {"n": n, "joint_objects": len(distance), "checked_transitions": 2 * len(distance),
            "radius": radius, "ranks": ranks, "first_three_layers": [layers[k] for k in range(3)],
            "endpoint_distance": endpoint_distance, "endpoint_minimum_words": endpoint_words,
            "minimum_log_quotient_radius": radius - 2, "quotient_maximizers": quotient_maximizers}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--max-n", type=int, default=6)
    parser.add_argument("--output", type=Path)
    args = parser.parse_args()
    require(3 <= args.max_n <= 7, "bounded control supports 3 <= max-n <= 7")
    result = {"status": "PASS_BOUNDED_JOINT_RADIUS", "cases": [profile(n) for n in range(3, args.max_n + 1)],
              "scope": "raw p,d BFS; independent atom update; finite checks, not an all-parameter proof"}
    text = json.dumps(result, indent=2) + "\n"
    if args.output:
        args.output.parent.mkdir(parents=True, exist_ok=True)
        args.output.write_text(text, encoding="utf-8", newline="\n")
    print(text, end="")


if __name__ == "__main__":
    main()

"""Bounded raw replay of complete-log classes and distinguishing depth."""

from __future__ import annotations

import argparse
import json
from collections import deque
from math import comb, factorial
from typing import NamedTuple

Placement = tuple[int, ...]
Packet = tuple[int, ...]
Log = tuple[tuple[Packet, Packet], ...]


class State(NamedTuple):
    placement: Placement
    log: Log

    @property
    def rank(self) -> int:
        return len(set(self.placement))


def seed(n: int) -> State:
    return State(tuple(range(n)), ())


def step(state: State, letter: str) -> State:
    placement, log = state
    if letter == "p":
        return State(tuple((site + 1) % len(placement) for site in placement), log)
    if letter != "d":
        raise ValueError(f"unknown raw letter {letter!r}")
    left = tuple(atom for atom, site in enumerate(placement) if site == 0)
    right = tuple(atom for atom, site in enumerate(placement) if site == 1)
    moved = tuple(0 if site == 1 else site for site in placement)
    return State(moved, log + ((left, right),) if left and right else log)


def run(state: State, word: str) -> State:
    for letter in word:
        state = step(state, letter)
    return state


def isolate_site(n: int, site: int) -> str:
    """Send site to port 0 and its complement to port 1."""
    if n < 3 or not 0 <= site < n:
        raise ValueError("the probe requires n >= 3 and a site in the ring")
    return "p" * ((2 - site) % n) + "dp" * (n - 2)


def _generated(n: int) -> set[State]:
    start = seed(n)
    pending = deque([start])
    seen = {start}
    while pending:
        state = pending.popleft()
        for letter in ("p", "d"):
            target = step(state, letter)
            if target not in seen:
                pending.append(target)
                seen.add(target)
    return seen


def _log_key(state: State) -> tuple[Log, Placement | None]:
    return state.log, None if state.rank == 1 else state.placement


def transformation_count(n: int) -> int:
    return n * comb(2 * n, n) // 2 - n * (n - 1)


def _expected(n: int) -> dict[str, int]:
    joints = sum(factorial(n) // factorial(s) * s * comb(n, s) for s in range(1, n + 1))
    return {
        "sites": n,
        "joint_states": joints,
        "maps": transformation_count(n),
        "current_logs": sum(factorial(n) // factorial(s) for s in range(1, n + 1)),
        "log_probe_classes": joints - (n - 1) * factorial(n),
    }


def census(n: int) -> dict[str, int]:
    if not 3 <= n <= 5:
        raise ValueError("the finite census admits only n=3,4,5")
    states = _generated(n)
    probes = tuple(isolate_site(n, q) for q in range(n))
    words = tuple(word + end for word in probes for end in ("", "d"))
    signatures = {}
    keys = {}
    for state in states:
        key = _log_key(state)
        signature = (state.log, tuple(run(state, word).log for word in words))
        if (
            signatures.setdefault(signature, key) != key
            or keys.setdefault(key, signature) != signature
        ):
            raise RuntimeError("the raw probe partition disagrees with the log key")
    result = {
        "sites": n,
        "joint_states": len(states),
        "maps": len({state.placement for state in states}),
        "current_logs": len({state.log for state in states}),
        "log_probe_classes": len(signatures),
    }
    if result != _expected(n):
        raise RuntimeError(f"census disagrees with the rank formulas: {result}")
    return result


def distinguishing_depth(n: int) -> dict[str, int]:
    """Refine raw right-letter observations until the partition stabilizes."""
    if not 3 <= n <= 7:
        raise ValueError("the finite depth census admits only n=3,...,7")
    states = tuple(_generated(n))
    index = {state: i for i, state in enumerate(states)}
    successors = [(index[step(state, "p")], index[step(state, "d")]) for state in states]
    del index

    logs: dict[Log, int] = {}
    blocks = [logs.setdefault(state.log, len(logs)) for state in states]
    count = len(logs)
    depth = 0
    while True:
        signatures: dict[tuple[int, int, int], int] = {}
        refined = [
            signatures.setdefault((block, blocks[p], blocks[d]), len(signatures))
            for block, (p, d) in zip(blocks, successors, strict=True)
        ]
        if len(signatures) == count:
            break
        blocks, count = refined, len(signatures)
        depth += 1

    # The classification is checked only after the raw refinement stops.
    actual: dict[int, tuple[Log, Placement | None]] = {}
    expected: dict[tuple[Log, Placement | None], int] = {}
    for state, block in zip(states, blocks, strict=True):
        key = _log_key(state)
        if actual.setdefault(block, key) != key or expected.setdefault(key, block) != block:
            raise RuntimeError("the stable raw partition disagrees with the log key")
    return {
        "sites": n,
        "joint_states": len(states),
        "log_classes": count,
        "right_depth": depth,
    }


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--depth", action="store_true", help="refine right contexts for n=3,...,7")
    args = parser.parse_args()
    results = [distinguishing_depth(n) for n in range(3, 8)] if args.depth else [
        census(n) for n in (3, 4, 5)
    ]
    print(json.dumps(results, indent=2))

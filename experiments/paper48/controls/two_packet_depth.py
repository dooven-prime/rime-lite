"""Raw two-packet control for the exact complete-log distinguishing depth."""

from __future__ import annotations

import json
from collections import deque
from itertools import combinations, permutations


def first_fusion_cost(n: int, a: int, b: int) -> int:
    k = (a - b) % n
    return min((1 - a) % n + 2 * k - 1, (1 - b) % n + 2 * (n - k) - 1)


def _raw_machine(n: int) -> tuple[tuple[tuple[int, int], ...], list[tuple[int, int]]]:
    placements = tuple(permutations(range(n), 2))
    index = {placement: i for i, placement in enumerate(placements)}
    ab = len(placements)
    ba = ab + 1
    successors = []
    for a, b in placements:
        rotated = index[((a + 1) % n, (b + 1) % n)]
        if (a, b) == (0, 1):
            collapsed = ab
        elif (a, b) == (1, 0):
            collapsed = ba
        else:
            collapsed = index[(0 if a == 1 else a, 0 if b == 1 else b)]
        successors.append((rotated, collapsed))
    successors.extend(((ab, ab), (ba, ba)))
    return placements, successors


def _fusion_distances(successors: list[tuple[int, int]]) -> list[int]:
    reverse = [[] for _ in successors]
    for state, targets in enumerate(successors):
        for target in targets:
            reverse[target].append(state)
    terminal = (len(successors) - 2, len(successors) - 1)
    distances = [-1] * len(successors)
    for state in terminal:
        distances[state] = 0
    pending = deque(terminal)
    while pending:
        state = pending.popleft()
        for previous in reverse[state]:
            if distances[previous] == -1:
                distances[previous] = distances[state] + 1
                pending.append(previous)
    return distances[:-2]


def _refine(successors: list[tuple[int, int]]) -> list[list[int]]:
    partitions = [[0] * (len(successors) - 2) + [1, 2]]
    count = 3
    while count < len(successors):
        blocks = partitions[-1]
        signatures: dict[tuple[int, int, int], int] = {}
        refined = [
            signatures.setdefault((block, blocks[p], blocks[d]), len(signatures))
            for block, (p, d) in zip(blocks, successors, strict=True)
        ]
        if count == len(signatures):
            raise RuntimeError("distinct two-packet configurations remained indistinguishable")
        partitions.append(refined)
        count = len(signatures)
    return partitions


def census(n: int, *, check_pairs: bool = False) -> dict[str, int]:
    if not 3 <= n <= 30 or (check_pairs and n > 12):
        raise ValueError("the control admits n=3,...,30, with pair checks up to 12")
    placements, successors = _raw_machine(n)
    partitions = _refine(successors)
    distances = _fusion_distances(successors)
    if distances != [first_fusion_cost(n, a, b) for a, b in placements]:
        raise RuntimeError("raw first-hit distances disagree with the first-fusion formula")
    depth = len(partitions) - 1
    if depth != max(distances) or depth != 5 * n // 3 - 2:
        raise RuntimeError("raw depth disagrees with the maximum first-hit distance or closed form")
    checked = 0
    if check_pairs:
        for x, y in combinations(range(len(placements)), 2):
            length = min(distances[x], distances[y])
            if partitions[length - 1][x] != partitions[length - 1][y] or (
                partitions[length][x] == partitions[length][y]
            ):
                raise RuntimeError("a pair disagrees with the first-hit separation bound")
            checked += 1
    return {"sites": n, "placements": len(placements), "depth": depth, "checked_pairs": checked}


if __name__ == "__main__":
    print(json.dumps([census(n, check_pairs=n <= 12) for n in range(3, 31)], indent=2))

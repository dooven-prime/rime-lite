"""Local tables and continuous right updates for the small-gap realization."""

from dataclasses import dataclass
from itertools import combinations
from math import sqrt
from typing import NamedTuple, Sequence

Packet = tuple[int, ...]
Log = tuple[tuple[Packet, Packet], ...]


class LocalState(NamedTuple):
    placement: tuple[int, ...] | None
    log: Log


def edge_blocks(n: int) -> tuple[Packet, ...]:
    if n < 3:
        raise ValueError("requires at least three sites")
    if n <= 4:
        return (tuple(range(n)),)
    edges = [{i, (i + 1) % n} for i in range(n)]
    return tuple(tuple(sorted(a | b)) for a, b in combinations(edges, 2) if not a & b)


def restrict(placement: tuple[int, ...] | None, log: Log, atoms: Packet) -> LocalState:
    atom_set = set(atoms)
    events = []
    for left, right in log:
        a = tuple(x for x in left if x in atom_set)
        b = tuple(x for x in right if x in atom_set)
        if a and b:
            events.append((a, b))
    loc = None if placement is None else tuple(placement[i] for i in atoms)
    if loc is not None and len(set(loc)) == 1:
        loc = None
    return LocalState(loc, tuple(events))


def step(state: LocalState, atoms: Packet, n: int, letter: str) -> LocalState:
    if letter not in ("p", "d"):
        raise ValueError(f"unknown letter: {letter}")
    loc, log = state
    if loc is None:
        return state
    if letter == "p":
        return LocalState(tuple((s + 1) % n for s in loc), log)
    left = tuple(a for a, s in zip(atoms, loc) if s == 0)
    right = tuple(a for a, s in zip(atoms, loc) if s == 1)
    after = tuple(0 if s == 1 else s for s in loc)
    loc = None if len(set(after)) == 1 else after
    return LocalState(loc, log + ((left, right),) if left and right else log)


def max_push(values: Sequence[float], targets: Sequence[int], size: int) -> list[float]:
    result = [0.0] * size
    for target, value in zip(targets, values, strict=True):
        result[target] = max(result[target], value)
    return result


def permute(values: Sequence[float], targets: Sequence[int]) -> list[float]:
    result = [0.0] * len(targets)
    for target, value in zip(targets, values, strict=True):
        result[target] = value
    return result


@dataclass
class Block:
    atoms: Packet
    indices: dict[LocalState, int]
    p: tuple[int, ...]
    d: tuple[int, ...]
    logs: tuple[int, ...]
    log_count: int

    @classmethod
    def build(cls, atoms: Packet, n: int) -> "Block":
        states = [LocalState(atoms, ())]
        indices = {states[0]: 0}
        rotate, collapse, read = [], [], []
        log_indices: dict[Log, int] = {}
        head = 0
        while head < len(states):
            state = states[head]
            head += 1
            for letter, target in (("p", rotate), ("d", collapse)):
                child = step(state, atoms, n, letter)
                if child not in indices:
                    indices[child] = len(states)
                    states.append(child)
                target.append(indices[child])
            read.append(log_indices.setdefault(state.log, len(log_indices)))
        return cls(
            atoms, indices, tuple(rotate), tuple(collapse), tuple(read), len(log_indices)
        )


class LocalRealization:
    """A vector is represented as a tuple of contiguous Euclidean blocks."""

    def __init__(self, n: int):
        self.blocks = tuple(Block.build(atoms, n) for atoms in edge_blocks(n))
        self.scale = 1.0 / sqrt(len(self.blocks))

    def indices(self, placement: tuple[int, ...] | None, log: Log) -> tuple[int, ...]:
        return tuple(b.indices[restrict(placement, log, b.atoms)] for b in self.blocks)

    def encode(self, placement: tuple[int, ...] | None, log: Log) -> tuple[list[float], ...]:
        result = []
        for block, i in zip(self.blocks, self.indices(placement, log), strict=True):
            values = [0.0] * len(block.indices)
            values[i] = self.scale
            result.append(values)
        return tuple(result)

    def update(self, vector: Sequence[Sequence[float]], letter: str) -> tuple[list[float], ...]:
        if letter == "p":
            return tuple(permute(v, b.p) for b, v in zip(self.blocks, vector, strict=True))
        if letter == "d":
            return tuple(
                max_push(v, b.d, len(b.indices))
                for b, v in zip(self.blocks, vector, strict=True)
            )
        raise ValueError(f"unknown letter: {letter}")

    def read(self, vector: Sequence[Sequence[float]]) -> tuple[list[float], ...]:
        return tuple(
            max_push(v, b.logs, b.log_count)
            for b, v in zip(self.blocks, vector, strict=True)
        )

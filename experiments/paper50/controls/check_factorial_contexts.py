#!/usr/bin/env python3
"""Independent bounded executor control for the proposed factorial contexts.

The control implements the two raw letters p,d from their declared
placement and fusion semantics. It checks n=4,5,6 only, enumerates reachable
states, constructs one fixed rank-four history with variable placements,
and verifies that the candidate m! terminal logs have distinct context
signatures. It is independent of the frozen executor and is finite evidence,
not an all-parameter proof.
"""

from __future__ import annotations

import json
from collections import deque
from dataclasses import dataclass
from itertools import permutations


@dataclass(frozen=True)
class State:
    placement: tuple[int, ...]
    log: tuple[tuple[tuple[int, ...], tuple[int, ...]], ...]

    @property
    def rank(self) -> int:
        return len(set(self.placement))


def step(state: State, letter: str) -> State:
    n = len(state.placement)
    if letter == "p":
        return State(tuple((site + 1) % n for site in state.placement), state.log)
    if letter != "d":
        raise ValueError(f"unknown letter {letter!r}")

    left = tuple(atom for atom, site in enumerate(state.placement) if site == 0)
    right = tuple(atom for atom, site in enumerate(state.placement) if site == 1)
    moved = tuple(0 if site == 1 else site for site in state.placement)
    new_log = state.log + ((left, right),) if left and right else state.log
    return State(moved, new_log)


def run(state: State, word: str) -> State:
    for letter in word:
        state = step(state, letter)
    return state


def enumerate_states(n: int) -> tuple[set[State], dict[State, str]]:
    seed = State(tuple(range(n)), ())
    states = {seed}
    words = {seed: ""}
    queue = deque([seed])

    while queue:
        state = queue.popleft()
        for letter in ("p", "d"):
            target = step(state, letter)
            if target not in states:
                states.add(target)
                words[target] = words[state] + letter
                queue.append(target)

    return states, words


def packet_blocks(state: State) -> dict[int, frozenset[int]]:
    blocks: dict[int, set[int]] = {}
    for atom, site in enumerate(state.placement):
        blocks.setdefault(site, set()).add(atom)
    return {site: frozenset(atoms) for site, atoms in blocks.items()}


def terminal_deletion_order(log: tuple, n: int) -> tuple[int, ...] | None:
    """Recover each deleted source boundary from an ordered parent record."""
    blocks = [{atom} for atom in range(n)]
    deletions = []

    for left_raw, right_raw in log:
        left, right = set(left_raw), set(right_raw)
        candidates = [
            edge for edge in range(n)
            if edge in left and (edge + 1) % n in right
        ]
        if len(candidates) != 1:
            return None
        deletions.append(candidates[0])

        left_index = next((i for i, block in enumerate(blocks) if block == left), None)
        right_index = next((i for i, block in enumerate(blocks) if block == right), None)
        if left_index is None or right_index is None:
            return None
        blocks[left_index].update(blocks[right_index])
        blocks.pop(right_index)

    return tuple(deletions)


def interval_edges(start: int, end: int, n: int) -> tuple[int, ...]:
    """Return edges strictly clockwise between two edge labels."""
    edges = []
    edge = (start + 1) % n
    while edge != end:
        edges.append(edge)
        edge = (edge + 1) % n
    return tuple(edges)


def find_context(
    states: set[State],
    history: tuple,
    packets: tuple[frozenset[int], ...],
    n: int,
    edge_a: int,
    edge_b: int,
    survivor: int,
    sentinels: set[int],
) -> tuple[int, int, State] | None:
    for first, second in ((edge_a, edge_b), (edge_b, edge_a)):
        interval_2 = interval_edges(first, second, n)
        interval_4 = interval_edges(second, first, n)
        if survivor not in interval_4:
            continue
        if not sentinels.intersection(interval_2):
            continue

        target_sites = (
            first,
            (first + 1) % n,
            second,
            (second + 1) % n,
        )
        if len(set(target_sites)) != 4:
            continue
        target = {
            site: packet
            for site, packet in zip(target_sites, packets, strict=True)
        }
        context = next(
            (
                state for state in states
                if state.log == history and packet_blocks(state) == target
            ),
            None,
        )
        if context is not None:
            return first, second, context

    return None


def witness_control(n: int) -> dict[str, int | bool]:
    if n not in (4, 5, 6):
        raise ValueError("the bounded control admits only n = 4, 5, 6")

    states, words = enumerate_states(n)
    terminal_words = {}
    rank_four = {}

    for state in words:
        if state.rank == 1:
            terminal_words.setdefault(state.log, words[state])
        elif state.rank == 4:
            rank_four.setdefault(state.log, state)

    terminal_orders = {}
    for log in terminal_words:
        order = terminal_deletion_order(log, n)
        if order is None:
            raise RuntimeError("a terminal log did not decode to boundary deletions")
        if order in terminal_orders:
            raise RuntimeError("two terminal logs decoded to one deletion order")
        terminal_orders[order] = log

    m = n // 2
    variable_edges = tuple(range(0, 2 * m, 2))
    sentinel_edges = tuple(edge for edge in range(n) if edge not in variable_edges)
    survivor = sentinel_edges[-1]
    sentinels = set(sentinel_edges)
    fixed_sentinel_order = tuple(edge for edge in sentinel_edges if edge != survivor)
    witness_orders = [
        variable_order + fixed_sentinel_order
        for variable_order in permutations(variable_edges)
    ]

    if any(order not in terminal_orders for order in witness_orders):
        raise RuntimeError("a proposed terminal deletion order was not realized")

    history, reference = next(iter(rank_four.items()))
    reference_blocks = packet_blocks(reference)
    packets = tuple(reference_blocks[site] for site in sorted(reference_blocks))

    contexts = []
    for index, edge_a in enumerate(variable_edges):
        for edge_b in variable_edges[index + 1:]:
            context = find_context(
                states, history, packets, n, edge_a, edge_b, survivor, sentinels
            )
            if context is None:
                raise RuntimeError("could not realize a same-history rank-four context")
            contexts.append((edge_a, edge_b, *context))

    outputs_by_order = []
    for order in witness_orders:
        right_words = terminal_words[terminal_orders[order]]
        outputs = tuple(
            run(context, right_words).log
            for _, _, _, _, context in contexts
        )
        outputs_by_order.append(outputs)

    for i, signature in enumerate(outputs_by_order):
        for earlier in outputs_by_order[:i]:
            if signature == earlier:
                raise RuntimeError("two candidate histories were not separated")

    common_output_by_order = {}
    for context_index, (_, _, first, second, _) in enumerate(contexts):
        outputs_by_comparison = {}
        for order, outputs in zip(witness_orders, outputs_by_order, strict=True):
            comparison = order.index(first) < order.index(second)
            outputs_by_comparison.setdefault(comparison, outputs[context_index])
            if outputs_by_comparison[comparison] != outputs[context_index]:
                raise RuntimeError("a context output depended on unrelated order data")
        if len(outputs_by_comparison) != 2:
            raise RuntimeError("the context did not read both relative orders")
        for comparison, output in outputs_by_comparison.items():
            common_output_by_order.setdefault(comparison, output)
            if common_output_by_order[comparison] != output:
                raise RuntimeError("the two terminal outputs varied across contexts")

    return {
        "n": n,
        "reachable_joint_states": len(states),
        "terminal_logs": len(terminal_words),
        "rank_four_contexts": len(contexts),
        "witness_histories": len(witness_orders),
        "all_witness_histories_pairwise_separated": True,
    }


def main() -> None:
    print(json.dumps([witness_control(n) for n in (4, 5, 6)], indent=2))


if __name__ == "__main__":
    main()


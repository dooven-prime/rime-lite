"""Preimage substitution and word-free composition in the fixed three-site model."""

from __future__ import annotations

import json
from collections import deque
from dataclasses import dataclass
from itertools import product

import order_sensitivity as model

require = model.require


@dataclass(frozen=True)
class Summary:
    terminal_map: tuple[int, ...]
    fusion_log: tuple


UNIT = Summary(model.SITES, ())


def check_log(log):
    require(type(log) is tuple, "INVALID_LOG")
    for event in log:
        require(type(event) is tuple and len(event) == 2, "INVALID_EVENT")
        for side in event:
            require(
                type(side) is tuple
                and bool(side)
                and all(type(x) is int and x in model.SITES for x in side)
                and side == tuple(sorted(set(side))),
                "INVALID_EVENT_SIDE",
            )
        require(not set(event[0]) & set(event[1]), "OVERLAPPING_EVENT_SIDES")


def check_summary(summary):
    require(type(summary) is Summary, "INVALID_SUMMARY")
    model.check_map(summary.terminal_map)
    check_log(summary.fusion_log)


def phi(mapping, log):
    """Substitute preimages of packet labels, dropping events with an empty side."""
    model.check_map(mapping)
    check_log(log)
    result = []
    for left, right in log:
        lifted_left = tuple(x for x in model.SITES if mapping[x] in left)
        lifted_right = tuple(x for x in model.SITES if mapping[x] in right)
        if lifted_left and lifted_right:
            result.append((lifted_left, lifted_right))
    return tuple(result)


def star(left, right):
    """Compose independently prepared summaries; never inspect or replay words."""
    check_summary(left)
    check_summary(right)
    return Summary(
        model.compose(right.terminal_map, left.terminal_map),
        left.fusion_log + phi(left.terminal_map, right.fusion_log),
    )


def summarize(word):
    return Summary(**model.replay(word))


def formal_events():
    events = []
    for assignment in product(range(3), repeat=len(model.SITES)):
        if 1 in assignment and 2 in assignment:
            events.append(
                (
                    tuple(x for x in model.SITES if assignment[x] == 1),
                    tuple(x for x in model.SITES if assignment[x] == 2),
                )
            )
    return tuple(events)


def catalogue():
    """Reference enumeration from raw packet replay, not from the summary product."""
    representatives, pending = {UNIT: ""}, deque([UNIT])
    while pending:
        parent = pending.popleft()
        for letter in model.ACTIONS:
            word = representatives[parent] + letter
            child = summarize(word)
            if child not in representatives:
                require(len(representatives) < 128, "CATALOGUE_BUDGET")
                representatives[child] = word
                pending.append(child)
    return representatives


def run_control():
    maps = tuple(product(model.SITES, repeat=len(model.SITES)))
    events = formal_events()
    require(len(maps) == 27 and len(events) == 12, "FINITE_UNIVERSE_MISMATCH")
    substitutions = 0
    for mapping in maps:
        require(phi(mapping, ()) == (), "EMPTY_LOG_MISMATCH")
        for word in model.words(6):
            independent = summarize(word)
            contextual = model.replay(word, initial_map=mapping)
            require(
                phi(mapping, independent.fusion_log) == contextual["fusion_log"],
                "PREIMAGE_REPLAY_MISMATCH",
            )
            substitutions += 1
    for first in maps:
        for second in maps:
            for event in events:
                log = (event,)
                require(
                    phi(model.compose(second, first), log) == phi(first, phi(second, log)),
                    "CONTRAVARIANT_COMPOSITION_MISMATCH",
                )
    for mapping in maps:
        for left in events:
            for right in events:
                require(
                    phi(mapping, (left, right)) == phi(mapping, (left,)) + phi(mapping, (right,)),
                    "CONCATENATION_MISMATCH",
                )

    representatives = catalogue()
    states = tuple(representatives)
    require(len(states) == 39, "REACHABLE_SUMMARY_CATALOGUE_MISMATCH")
    indexes = {state: i for i, state in enumerate(states)}
    table = {}
    for i, left in enumerate(states):
        require(star(UNIT, left) == star(left, UNIT) == left, "UNIT_MISMATCH")
        for j, right in enumerate(states):
            actual = star(left, right)
            # The reference consumes the raw right representative; star has neither word.
            contextual = model.replay(representatives[right], initial_map=left.terminal_map)
            expected = Summary(
                contextual["terminal_map"], left.fusion_log + contextual["fusion_log"]
            )
            require(actual == expected, "SUMMARY_PRODUCT_REPLAY_MISMATCH")
            require(actual in indexes, "REACHABLE_SUMMARIES_NOT_CLOSED")
            table[i, j] = indexes[actual]
    for i, j, k in product(range(len(states)), repeat=3):
        require(table[table[i, j], k] == table[i, table[j, k]], "ASSOCIATIVITY_MISMATCH")

    require(star(summarize("b"), summarize("b")) == summarize("bb"), "EMPTY_SIDE_FILTER_MISMATCH")
    require(summarize("b") == summarize("bb"), "RAW_HISTORY_DISTINCTION_LOST")
    require(
        model.observe("", "site-of-atom-0") == model.observe("b", "site-of-atom-0") == 0,
        "POINT_SUMMARY_COLLISION_MISSING",
    )
    require(
        model.observe("a", "site-of-atom-0") != model.observe("ab", "site-of-atom-0"),
        "POINT_SUMMARY_LEFT_CONTEXT_DISTINCTION_MISSING",
    )
    return {
        "status": "PASS_FINITE_COMPOSABLE_SUMMARIES",
        "model_calls": 0,
        "preimage_replay_checks": substitutions,
        "maps": len(maps),
        "formal_event_types": len(events),
        "contravariant_event_checks": len(maps) ** 2 * len(events),
        "concatenation_event_checks": len(maps) * len(events) ** 2,
        "reachable_summaries": len(states),
        "reachable_terminal_maps": len({state.terminal_map for state in states}),
        "longest_raw_representative": max(map(len, representatives.values())),
        "closed_summary_products": len(table),
        "associativity_triples": len(states) ** 3,
        "composer_input": "TWO_TYPED_SUMMARIES_NO_RAW_WORDS",
        "point_summary_not_composable": {
            "right_words": ["", "b"],
            "common_site_of_atom_0": 0,
            "left_word": "a",
            "composed_sites": [
                model.observe("a", "site-of-atom-0"),
                model.observe("ab", "site-of-atom-0"),
            ],
        },
        "formal_log_validation": "STRUCTURAL_NOT_EXECUTION_ADMISSION",
        "partial_transport_composition": "NOT_TESTED",
        "general_conversation_summary_algebra": "NOT_ESTABLISHED",
        "qualification": "NOT_GRANTED",
        "current_use": "NOT_GRANTED",
        "execution_authorization": "NOT_GRANTED",
    }


if __name__ == "__main__":
    print(json.dumps(run_control(), indent=2, sort_keys=True))

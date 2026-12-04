"""Three-site rotation/collapse witnesses with fixed, explicitly different observers."""

from __future__ import annotations

import json
from itertools import product

SITES = (0, 1, 2)
ACTIONS = {"a": (1, 2, 0), "b": (0, 0, 2)}
OBSERVERS = ("site-of-atom-0", "terminal-map", "ordered-fusion-log", "terminal-and-log")


class Refusal(ValueError):
    pass


def require(condition, reason):
    if not condition:
        raise Refusal(reason)


def check_word(word):
    require(type(word) is str and len(word) <= 12, "INVALID_OR_OVERSIZED_WORD")
    require(all(letter in ACTIONS for letter in word), "UNKNOWN_ACTION")


def check_map(mapping):
    require(
        type(mapping) is tuple
        and len(mapping) == len(SITES)
        and all(type(x) is int and x in SITES for x in mapping),
        "INVALID_TOTAL_MAP",
    )


def compose(after, before):
    """Function composition after o before; chronological u,v gives T_v o T_u."""
    check_map(after)
    check_map(before)
    return tuple(after[before[x]] for x in SITES)


def induced(word):
    check_word(word)
    images = SITES
    for letter in word:
        images = tuple(ACTIONS[letter][site] for site in images)
    return images


def append_map(mapping, suffix):
    check_map(mapping)
    check_word(suffix)
    return compose(induced(suffix), mapping)


def replay(word, *, initial_map=SITES):
    """Replay labelled packets, retaining ordered effective mergers, not raw-word positions."""
    check_word(word)
    check_map(initial_map)
    packets, log = {}, []
    for atom, site in enumerate(initial_map):
        packets[site] = (*packets.get(site, ()), atom)
    for letter in word:
        if letter == "b" and 0 in packets and 1 in packets:
            log.append((packets[0], packets[1]))
        moved = {}
        for site, atoms in packets.items():
            target = ACTIONS[letter][site]
            moved[target] = tuple(sorted((*moved.get(target, ()), *atoms)))
        packets = moved
    images = tuple(next(site for site, atoms in packets.items() if atom in atoms) for atom in SITES)
    return {"terminal_map": images, "fusion_log": tuple(log)}


def event_bag(word):
    check_word(word)
    return tuple((letter, word.count(letter)) for letter in ACTIONS)


def observe(word, consumer):
    require(type(consumer) is str and consumer in OBSERVERS, "UNSUPPORTED_CONSUMER")
    result = replay(word)
    if consumer == "site-of-atom-0":
        return result["terminal_map"][0]
    if consumer == "terminal-map":
        return result["terminal_map"]
    if consumer == "ordered-fusion-log":
        return result["fusion_log"]
    return result["terminal_map"], result["fusion_log"]


def residual_site_trace(mapping, suffix, atom):
    check_map(mapping)
    check_word(suffix)
    require(type(atom) is int and atom in SITES, "INVALID_ATOM")
    position, trace = mapping[atom], []
    for letter in suffix:
        position = ACTIONS[letter][position]
        trace.append(position)
    return tuple(trace)


def words(bound):
    require(type(bound) is int and 0 <= bound <= 6, "INVALID_ENUMERATION_BOUND")
    return tuple(
        "".join(letters)
        for length in range(bound + 1)
        for letters in product(ACTIONS, repeat=length)
    )


def run_control():
    bag_left, bag_right = "ab", "ba"
    require(event_bag(bag_left) == event_bag(bag_right), "BAG_WITNESS_INVALID")
    require(induced(bag_left) == (0, 2, 0), "CHRONOLOGICAL_COMPOSITION")
    require(induced(bag_right) == (1, 1, 0), "CHRONOLOGICAL_COMPOSITION")
    require(induced(bag_left) != induced(bag_right), "NO_ORDER_DISTINCTION")

    map_left, map_right = "bab", "abab"
    left, right = replay(map_left), replay(map_right)
    require(left["terminal_map"] == right["terminal_map"] == (0, 0, 0), "MAP_WITNESS_INVALID")
    require(left["fusion_log"] != right["fusion_log"], "NO_LOG_DISTINCTION")
    require(
        observe("b", "ordered-fusion-log") == observe("ba", "ordered-fusion-log"),
        "LOG_WITNESS_INVALID",
    )
    require(induced("b") != induced("ba"), "NO_ENDPOINT_DISTINCTION")
    require(
        observe("", "site-of-atom-0") == observe("b", "site-of-atom-0") == 0,
        "POINT_WITNESS_INVALID",
    )
    require(induced("") != induced("b"), "NO_OTHER_ATOM_DISTINCTION")
    future_left = replay("b", initial_map=induced(""))["fusion_log"]
    future_right = replay("b", initial_map=induced("b"))["fusion_log"]
    require(future_left != future_right, "NO_RESIDUAL_FUSION_DISTINCTION")

    bounded = words(6)
    for word in bounded:
        result = replay(word)
        require(result["terminal_map"] == induced(word), "PACKET_MAP_MISMATCH")
        require(
            len(result["fusion_log"]) == len(SITES) - len(set(induced(word))),
            "FUSION_RANK_MISMATCH",
        )

    contexts = words(4)
    for prefix in contexts:
        parent = replay(prefix)
        for suffix in contexts:
            expected = replay(prefix + suffix)
            future = replay(suffix, initial_map=parent["terminal_map"])
            require(
                append_map(induced(prefix), suffix) == expected["terminal_map"],
                "APPEND_COMPOSITION_MISMATCH",
            )
            require(
                future["terminal_map"] == expected["terminal_map"]
                and parent["fusion_log"] + future["fusion_log"] == expected["fusion_log"],
                "JOINT_APPEND_MISMATCH",
            )
    for suffix in contexts:
        future_log = replay(suffix, initial_map=left["terminal_map"])["fusion_log"]
        require(
            replay(map_left + suffix)["fusion_log"][len(left["fusion_log"]) :]
            == replay(map_right + suffix)["fusion_log"][len(right["fusion_log"]) :]
            == future_log,
            "RESIDUAL_FUSION_LOG_MISMATCH",
        )
        for atom in SITES:
            require(
                residual_site_trace(induced(map_left), suffix, atom)
                == residual_site_trace(induced(map_right), suffix, atom),
                "RESIDUAL_STATE_TRACE_MISMATCH",
            )

    short = words(2)
    for prior in short:
        for first in short:
            for second in short:
                sequential = append_map(append_map(induced(prior), first), second)
                direct = append_map(induced(prior), first + second)
                require(
                    sequential == direct == replay(prior + first + second)["terminal_map"],
                    "TOTAL_MAP_UPDATE_COMPOSITION_MISMATCH",
                )

    require(replay("b") == replay("bb"), "INEFFECTIVE_COLLAPSE_WITNESS_INVALID")
    naive_log = replay("b")["fusion_log"] + replay("b")["fusion_log"]
    require(naive_log != replay("bb")["fusion_log"], "NAIVE_LOG_CONCATENATION_WITNESS_INVALID")
    return {
        "status": "PASS_FINITE_ORDER_WITNESSES",
        "model_calls": 0,
        "event_bag_counterexample": {
            "words": [bag_left, bag_right],
            "common_bag": event_bag(bag_left),
            "terminal_maps": [induced(bag_left), induced(bag_right)],
        },
        "transformation_counterexample": {
            "words": [map_left, map_right],
            "common_map": left["terminal_map"],
            "ordered_fusion_logs": [left["fusion_log"], right["fusion_log"]],
        },
        "log_only_counterexample": {
            "words": ["b", "ba"],
            "common_log": replay("b")["fusion_log"],
            "terminal_maps": [induced("b"), induced("ba")],
        },
        "single_atom_counterexample": {
            "words": ["", "b"],
            "common_site_of_atom_0": 0,
            "terminal_maps": [induced(""), induced("b")],
        },
        "single_atom_future_event_counterexample": {
            "words": ["", "b"],
            "common_site_of_atom_0": 0,
            "suffix": "b",
            "residual_fusion_logs": [future_left, future_right],
        },
        "raw_word_not_recoverable": {"words": ["b", "bb"], "common_state": replay("b")},
        "naive_log_concatenation_counterexample": {
            "prefix": "b",
            "suffix": "b",
            "independent_logs_concatenated": naive_log,
            "actual_joint_log": replay("bb")["fusion_log"],
        },
        "bounded_checks": {
            "packet_words_through_length": 6,
            "packet_words": len(bounded),
            "prefix_and_suffix_length_bound": 4,
            "append_pairs": len(contexts) ** 2,
            "joint_append_pairs": len(contexts) ** 2,
            "total_map_update_compositions": len(short) ** 3,
            "equal_map_residual_state_traces": len(contexts) * len(SITES),
            "equal_map_residual_fusion_logs": len(contexts),
        },
        "partial_transport_composition": "NOT_TESTED",
        "evidence_applicability": "NOT_MODELLED",
        "general_C": "NOT_ESTABLISHED",
        "qualification": "NOT_GRANTED",
        "current_use": "NOT_GRANTED",
        "execution_authorization": "NOT_GRANTED",
    }


if __name__ == "__main__":
    print(json.dumps(run_control(), indent=2, sort_keys=True))

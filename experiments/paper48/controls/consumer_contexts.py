"""Exact consumer quotients and separating contexts of the fixed 39-state monoid."""

from __future__ import annotations

import argparse
import json
from itertools import combinations

import order_sensitivity as model
import summary_composition as sc

REGIMES = ("current", "right", "two-sided")
EXPECTED = {
    "site-of-atom-0": (3, 3, 24),
    "terminal-map": (24, 24, 24),
    "ordered-fusion-log": (10, 27, 27),
    "terminal-and-log": (39, 39, 39),
}
require = model.require


def observation(summary, consumer):
    require(type(consumer) is str and consumer in model.OBSERVERS, "UNSUPPORTED_CONSUMER")
    if consumer == "site-of-atom-0":
        return summary.terminal_map[0]
    if consumer == "terminal-map":
        return summary.terminal_map
    if consumer == "ordered-fusion-log":
        return summary.fusion_log
    return summary.terminal_map, summary.fusion_log


def partition(signatures):
    indexes, groups, class_of = {}, [], []
    for state, signature in enumerate(signatures):
        if signature not in indexes:
            indexes[signature] = len(groups)
            groups.append([])
        group = indexes[signature]
        groups[group].append(state)
        class_of.append(group)
    return {
        "signatures": tuple(signatures),
        "class_of": tuple(class_of),
        "classes": tuple(tuple(group) for group in groups),
    }


def stable(part, table, side):
    require(side in {"left", "right"}, "UNSUPPORTED_CONTEXT_SIDE")
    for group in part["classes"]:
        for member in group:
            for context in range(len(table)):
                first = table[group[0]][context] if side == "right" else table[context][group[0]]
                second = table[member][context] if side == "right" else table[context][member]
                if part["class_of"][first] != part["class_of"][second]:
                    return False
    return True


def analyse():
    representatives = sc.catalogue()
    states = tuple(representatives)
    require(len(states) == 39, "CATALOGUE_MISMATCH")
    indexes = {state: i for i, state in enumerate(states)}
    table = tuple(tuple(indexes[sc.star(x, y)] for y in states) for x in states)
    partitions = {}
    for consumer in model.OBSERVERS:
        current = partition(tuple(observation(state, consumer) for state in states))
        labels = current["class_of"]
        right = partition(
            tuple(
                tuple(labels[table[x][v]] for v in range(len(states))) for x in range(len(states))
            )
        )
        both = partition(
            tuple(
                tuple(
                    labels[table[table[u][x]][v]]
                    for u in range(len(states))
                    for v in range(len(states))
                )
                for x in range(len(states))
            )
        )
        require(stable(right, table, "right"), "RIGHT_CONGRUENCE_MISMATCH")
        require(
            stable(both, table, "right") and stable(both, table, "left"),
            "TWO_SIDED_CONGRUENCE_MISMATCH",
        )
        for finer, coarser in ((right, current), (both, right)):
            require(
                all(
                    len({coarser["class_of"][x] for x in group}) == 1 for group in finer["classes"]
                ),
                "PARTITION_REFINEMENT_MISMATCH",
            )
        partitions[consumer] = dict(zip(REGIMES, (current, right, both), strict=True))
    return {
        "states": states,
        "words": tuple(representatives.values()),
        "table": table,
        "unit": indexes[sc.UNIT],
        "partitions": partitions,
    }


def wire(value):
    return json.loads(json.dumps(value, allow_nan=False))


def witness(experiment, consumer, regime, x, y):
    require(type(consumer) is str and consumer in model.OBSERVERS, "UNSUPPORTED_CONSUMER")
    require(type(regime) is str and regime in REGIMES, "UNSUPPORTED_OPERATION_REGIME")
    states, table, unit = experiment["states"], experiment["table"], experiment["unit"]
    require(all(type(i) is int and 0 <= i < len(states) for i in (x, y)), "INVALID_STATE_INDEX")
    signatures = experiment["partitions"][consumer][regime]["signatures"]
    if signatures[x] == signatures[y]:
        return None
    coordinate = (
        next(i for i, (a, b) in enumerate(zip(signatures[x], signatures[y], strict=True)) if a != b)
        if regime != "current"
        else 0
    )
    left, right = (
        (unit, unit)
        if regime == "current"
        else (unit, coordinate)
        if regime == "right"
        else divmod(coordinate, len(states))
    )
    first, second = states[table[table[left][x]][right]], states[table[table[left][y]][right]]
    words = experiment["words"]
    return {
        "consumer": consumer,
        "regime": regime,
        "x": x,
        "y": y,
        "left_context": left,
        "right_context": right,
        "x_word": words[x],
        "y_word": words[y],
        "left_word": words[left],
        "right_word": words[right],
        "x_observation": wire(observation(first, consumer)),
        "y_observation": wire(observation(second, consumer)),
    }


def replay_chunks(*words):
    current, log = model.SITES, ()
    for word in words:
        step = model.replay(word, initial_map=current)
        current, log = step["terminal_map"], log + step["fusion_log"]
    return sc.Summary(current, log)


def verify_witness(experiment, record):
    fields = {
        "consumer",
        "regime",
        "x",
        "y",
        "left_context",
        "right_context",
        "x_word",
        "y_word",
        "left_word",
        "right_word",
        "x_observation",
        "y_observation",
    }
    require(type(record) is dict and set(record) == fields, "INVALID_WITNESS_FIELDS")
    consumer, regime = record["consumer"], record["regime"]
    require(type(consumer) is str and consumer in model.OBSERVERS, "UNSUPPORTED_CONSUMER")
    require(type(regime) is str and regime in REGIMES, "UNSUPPORTED_OPERATION_REGIME")
    for index_key, word_key in (
        ("x", "x_word"),
        ("y", "y_word"),
        ("left_context", "left_word"),
        ("right_context", "right_word"),
    ):
        index = record[index_key]
        require(
            type(index) is int and 0 <= index < len(experiment["states"]), "INVALID_STATE_INDEX"
        )
        require(record[word_key] == experiment["words"][index], "WITNESS_WORD_BINDING")
    unit = experiment["unit"]
    if regime in {"current", "right"}:
        require(record["left_context"] == unit, "CONTEXT_OUTSIDE_OPERATION_REGIME")
    if regime == "current":
        require(record["right_context"] == unit, "CONTEXT_OUTSIDE_OPERATION_REGIME")
    outputs = []
    for key in ("x", "y"):
        actual = replay_chunks(record["left_word"], record[key + "_word"], record["right_word"])
        output = observation(actual, consumer)
        require(
            json.dumps(record[key + "_observation"], sort_keys=True, allow_nan=False)
            == json.dumps(output, sort_keys=True, allow_nan=False),
            "WITNESS_OUTPUT_MISMATCH",
        )
        outputs.append(output)
    require(outputs[0] != outputs[1], "CONTEXT_DOES_NOT_SEPARATE")
    return True


def run_control(*, include_witnesses=False):
    experiment, records, census = analyse(), [], {}
    for consumer in model.OBSERVERS:
        parts = experiment["partitions"][consumer]
        census[consumer] = {regime: len(parts[regime]["classes"]) for regime in REGIMES}
        require(tuple(census[consumer].values()) == EXPECTED[consumer], "CONSUMER_CENSUS_MISMATCH")
        for regime in REGIMES:
            for x, y in combinations(range(len(experiment["states"])), 2):
                record = witness(experiment, consumer, regime, x, y)
                if record is not None:
                    verify_witness(experiment, record)
                    records.append(record)
    logs = experiment["partitions"]["ordered-fusion-log"]
    require(logs["right"]["class_of"] == logs["two-sided"]["class_of"], "LOG_PARTITIONS_DIFFER")
    point = experiment["partitions"]["site-of-atom-0"]
    maps = experiment["partitions"]["terminal-map"]
    require(point["current"]["class_of"] == point["right"]["class_of"], "POINT_RIGHT_REFINEMENT")
    require(point["two-sided"]["class_of"] == maps["current"]["class_of"], "POINT_MAP_PARTITION")
    merged = [group for group in logs["two-sided"]["classes"] if len(group) > 1]
    require(len(merged) == 6 and all(len(group) == 3 for group in merged), "LOG_TRIPLES_MISMATCH")
    for group in merged:
        states = [experiment["states"][i] for i in group]
        require(len({state.fusion_log for state in states}) == 1, "MERGED_LOGS_DIFFER")
        require(
            {state.terminal_map for state in states} == {(x, x, x) for x in model.SITES},
            "MERGED_MAPS_NOT_ALL_CONSTANTS",
        )
    require(
        sum(len(group) == 1 for group in logs["two-sided"]["classes"]) == 21,
        "LOG_SINGLETONS_MISMATCH",
    )
    indexes = {state: i for i, state in enumerate(experiment["states"])}
    bab, abab, baba = (indexes[sc.summarize(word)] for word in ("bab", "abab", "baba"))
    require(
        maps["current"]["class_of"][bab] == maps["current"]["class_of"][abab]
        and logs["two-sided"]["class_of"][bab] != logs["two-sided"]["class_of"][abab],
        "MAP_QUOTIENT_LOST_LOG_DISTINCTION",
    )
    require(
        logs["two-sided"]["class_of"][bab] == logs["two-sided"]["class_of"][baba]
        and maps["current"]["class_of"][bab] != maps["current"]["class_of"][baba],
        "LOG_QUOTIENT_LOST_MAP_DISTINCTION",
    )
    result = {
        "status": "PASS_FINITE_CONSUMER_CONTEXT_QUOTIENTS",
        "model_calls": 0,
        "context_universe": "ALL_39_GENERATED_SUMMARIES_INCLUDING_UNIT",
        "census": census,
        "verified_distinguishing_context_records": len(records),
        "log_equivalent_constant_triples": [
            {"state_ids": list(group), "words": [experiment["words"][i] for i in group]}
            for group in merged
        ],
        "log_singleton_classes": 21,
        "log_right_equals_two_sided": True,
        "map_and_log_quotients_incomparable": True,
        "examples": [
            witness(
                experiment,
                "site-of-atom-0",
                "two-sided",
                indexes[sc.UNIT],
                indexes[sc.summarize("b")],
            ),
            witness(
                experiment,
                "ordered-fusion-log",
                "right",
                indexes[sc.summarize("b")],
                indexes[sc.summarize("ba")],
            ),
        ],
        "partial_transport_domains": "NOT_MODELLED",
        "cross_branch_admission": "NOT_MODELLED",
        "qualification": "NOT_GRANTED",
        "current_use": "NOT_GRANTED",
        "execution_authorization": "NOT_GRANTED",
    }
    if include_witnesses:
        result["distinguishing_contexts"] = records
    return result


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--witnesses", action="store_true", help="Emit every checked context to stdout"
    )
    options = parser.parse_args()
    print(json.dumps(run_control(include_witnesses=options.witnesses), indent=2, sort_keys=True))

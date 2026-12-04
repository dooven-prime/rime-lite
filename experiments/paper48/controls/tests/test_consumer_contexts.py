import json
import subprocess
import sys
from copy import deepcopy

import consumer_contexts as cc
import order_sensitivity as model
import pytest
import summary_composition as sc


@pytest.fixture(scope="module")
def analysis():
    return cc.analyse()


def index(analysis, word):
    return analysis["states"].index(sc.summarize(word))


def test_all_four_consumer_rows_match_their_actual_context_partitions(analysis):
    for consumer, expected in cc.EXPECTED.items():
        assert (
            tuple(len(analysis["partitions"][consumer][mode]["classes"]) for mode in cc.REGIMES)
            == expected
        )


def test_point_right_partition_is_not_a_two_sided_congruence(analysis):
    right = analysis["partitions"]["site-of-atom-0"]["right"]
    assert cc.stable(right, analysis["table"], "right")
    assert not cc.stable(right, analysis["table"], "left")
    assert (
        cc.witness(analysis, "site-of-atom-0", "right", index(analysis, ""), index(analysis, "b"))
        is None
    )
    record = cc.witness(
        analysis, "site-of-atom-0", "two-sided", index(analysis, ""), index(analysis, "b")
    )
    assert record["left_word"] == "a"
    assert record["right_word"] == ""
    assert cc.verify_witness(analysis, record)


def test_rotations_alone_probe_all_three_values_of_any_distinct_maps(analysis):
    for x in analysis["states"]:
        for y in analysis["states"]:
            if x.terminal_map != y.terminal_map:
                site = next(i for i in model.SITES if x.terminal_map[i] != y.terminal_map[i])
                assert model.induced("a" * site)[0] == site
                assert cc.observation(
                    sc.star(sc.summarize("a" * site), x), "site-of-atom-0"
                ) != cc.observation(sc.star(sc.summarize("a" * site), y), "site-of-atom-0")


def test_current_log_equality_does_not_support_right_continuation(analysis):
    static = analysis["partitions"]["ordered-fusion-log"]["current"]
    assert not cc.stable(static, analysis["table"], "right")
    x, y = index(analysis, "b"), index(analysis, "ba")
    assert cc.witness(analysis, "ordered-fusion-log", "current", x, y) is None
    record = cc.witness(analysis, "ordered-fusion-log", "right", x, y)
    assert record["left_word"] == ""
    assert record["right_word"] == "b"
    assert cc.verify_witness(analysis, record)


def test_log_right_and_two_sided_partitions_have_the_same_members_not_just_counts(analysis):
    parts = analysis["partitions"]["ordered-fusion-log"]
    assert parts["right"]["class_of"] == parts["two-sided"]["class_of"]
    groups = [g for g in parts["right"]["classes"] if len(g) > 1]
    assert [len(g) for g in groups] == [3] * 6
    for group in groups:
        states = [analysis["states"][i] for i in group]
        assert len({s.fusion_log for s in states}) == 1
        assert {s.terminal_map for s in states} == {(x, x, x) for x in model.SITES}


def test_two_sided_contexts_do_not_permit_arbitrary_reordering(analysis):
    both = analysis["partitions"]["site-of-atom-0"]["two-sided"]
    a, b = index(analysis, "a"), index(analysis, "b")
    assert both["class_of"][analysis["table"][a][b]] != both["class_of"][analysis["table"][b][a]]


def test_24_map_classes_and_27_log_classes_are_not_an_information_inclusion_chain(analysis):
    maps = analysis["partitions"]["terminal-map"]["current"]["class_of"]
    logs = analysis["partitions"]["ordered-fusion-log"]["two-sided"]["class_of"]
    bab, abab, baba = (index(analysis, word) for word in ("bab", "abab", "baba"))
    assert maps[bab] == maps[abab] and logs[bab] != logs[abab]
    assert logs[bab] == logs[baba] and maps[bab] != maps[baba]


def test_all_distinct_classes_have_replayable_contexts_in_the_full_finite_model():
    result = cc.run_control()
    assert result["status"] == "PASS_FINITE_CONSUMER_CONTEXT_QUOTIENTS"
    assert result["verified_distinguishing_context_records"] == 8142
    assert result["log_singleton_classes"] == 21
    assert result["log_right_equals_two_sided"] is True
    assert result["map_and_log_quotients_incomparable"] is True
    assert result["partial_transport_domains"] == "NOT_MODELLED"
    assert result["model_calls"] == 0


def test_witness_verifier_uses_raw_chunk_replay_not_claimed_partitions(analysis):
    record = cc.witness(
        analysis, "site-of-atom-0", "two-sided", index(analysis, ""), index(analysis, "b")
    )
    for field, value in (("x_word", "bb"), ("x_observation", 99), ("x", True), ("regime", "right")):
        changed = {**deepcopy(record), field: value}
        with pytest.raises(model.Refusal):
            cc.verify_witness(analysis, changed)
    equal = deepcopy(record)
    equal["x_observation"] = True
    with pytest.raises(model.Refusal, match="WITNESS_OUTPUT_MISMATCH"):
        cc.verify_witness(analysis, equal)


def test_machine_readable_witness_can_be_verified_after_a_json_round_trip(analysis):
    record = cc.witness(
        analysis, "ordered-fusion-log", "right", index(analysis, "b"), index(analysis, "ba")
    )
    assert cc.verify_witness(analysis, json.loads(json.dumps(record)))


def test_unknown_operation_regimes_and_consumers_are_not_given_implicit_meanings(analysis):
    with pytest.raises(model.Refusal, match="UNSUPPORTED_OPERATION_REGIME"):
        cc.witness(analysis, "terminal-map", "branch-import", 0, 1)
    with pytest.raises(model.Refusal, match="UNSUPPORTED_CONSUMER"):
        cc.witness(analysis, "currently-qualified", "current", 0, 1)


def test_optimized_enumeration_keeps_the_runtime_checks():
    completed = subprocess.run(
        [sys.executable, "-O", "-B", cc.__file__],
        check=True,
        capture_output=True,
        text=True,
        timeout=30,
    )
    result = json.loads(completed.stdout)
    assert result["status"] == "PASS_FINITE_CONSUMER_CONTEXT_QUOTIENTS"
    assert result["verified_distinguishing_context_records"] == 8142
    assert result["census"]["ordered-fusion-log"] == {"current": 10, "right": 27, "two-sided": 27}

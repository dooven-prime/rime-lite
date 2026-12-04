import json
import subprocess
import sys

import order_sensitivity as model
import pytest
import summary_composition as sc


def test_contextual_log_is_recovered_by_preimages_not_replaying_the_suffix():
    left, right = sc.summarize("ab"), sc.summarize("bab")
    assert (
        sc.phi(left.terminal_map, right.fusion_log)
        == model.replay("bab", initial_map=left.terminal_map)["fusion_log"]
    )
    assert sc.star(left, right) == sc.summarize("abbab")


def test_empty_sides_are_deleted_but_one_sided_packets_still_enter_later_events():
    mapping = (0, 2, 2)
    log = sc.summarize("bab").fusion_log
    assert log == (((0,), (1,)), ((2,), (0, 1)))
    assert sc.phi(mapping, log) == (((1, 2), (0,)),)
    assert sc.phi((0, 0, 0), log) == ()


def test_the_preimage_action_order_is_contravariant():
    first, second = model.ACTIONS["a"], model.ACTIONS["b"]
    log = (((0,), (2,)),)
    correct = sc.phi(model.compose(second, first), log)
    assert correct == sc.phi(first, sc.phi(second, log)) == (((0, 2), (1,)),)
    assert sc.phi(second, sc.phi(first, log)) == ()


def test_deleting_an_empty_intermediate_event_cannot_hide_a_later_nonempty_preimage():
    second = (0, 0, 0)
    log = (((1,), (2,)),)
    assert sc.phi(second, log) == ()
    for first in ((0, 0, 0), (1, 2, 0), (2, 1, 0), (0, 1, 2)):
        assert sc.phi(model.compose(second, first), log) == sc.phi(first, sc.phi(second, log)) == ()


def test_composer_consumes_only_prepared_summaries(monkeypatch):
    left, right, expected = sc.summarize("ab"), sc.summarize("bab"), sc.summarize("abbab")

    def forbidden(*args, **kwargs):
        raise RuntimeError("Composer tried to re-read or execute raw history")

    monkeypatch.setattr(model, "replay", forbidden)
    monkeypatch.setattr(model, "induced", forbidden)
    monkeypatch.setattr(model, "append_map", forbidden)
    monkeypatch.setattr(sc, "summarize", forbidden)
    assert sc.star(left, right) == expected


def test_joint_summary_composition_is_not_naive_log_concatenation():
    one = sc.summarize("b")
    product = sc.star(one, one)
    assert product == sc.summarize("bb") == one
    assert one.fusion_log + one.fusion_log != product.fusion_log


def test_updatable_current_point_is_not_a_composable_independent_history_summary():
    assert model.observe("", "site-of-atom-0") == model.observe("b", "site-of-atom-0") == 0
    assert model.observe("a", "site-of-atom-0") == 1
    assert model.observe("ab", "site-of-atom-0") == 0


def test_identity_and_associativity_with_distinct_history_and_transformation_consumers():
    left, middle, right = (sc.summarize(word) for word in ("ab", "ba", "bab"))
    assert sc.star(sc.UNIT, left) == sc.star(left, sc.UNIT) == left
    assert sc.star(sc.star(left, middle), right) == sc.star(left, sc.star(middle, right))
    assert sc.star(sc.star(left, middle), right) == sc.summarize("abbabab")
    assert sc.summarize("bab").terminal_map == sc.summarize("abab").terminal_map
    assert sc.summarize("bab") != sc.summarize("abab")


def test_formal_log_structure_does_not_claim_actual_execution_admission():
    event = ((0,), (1,))
    formal = sc.Summary(model.SITES, (event, event, event))
    sc.check_summary(formal)
    assert sc.star(formal, sc.UNIT) == formal
    assert formal not in sc.catalogue()


@pytest.mark.parametrize(
    "log",
    [
        [],
        (((), (1,)),),
        (((0,), ()),),
        (((True,), (1,)),),
        (((0, 0), (1,)),),
        (((1, 0), (2,)),),
        (((0, 3), (1,)),),
        (((0,), (0, 1)),),
        ((0, 1),),
    ],
)
def test_malformed_or_overlapping_event_sides_are_refused(log):
    with pytest.raises(model.Refusal):
        sc.phi(model.SITES, log)


def test_invalid_transformations_or_self_attested_summary_objects_are_not_accepted():
    with pytest.raises(model.Refusal, match="INVALID_TOTAL_MAP"):
        sc.phi((0, True, 2), ())
    with pytest.raises(model.Refusal, match="INVALID_SUMMARY"):
        sc.star({"valid": True}, sc.UNIT)


def test_full_finite_controls_cover_noninjective_maps_and_the_reachable_summary_monoid():
    result = sc.run_control()
    assert result["preimage_replay_checks"] == 3429
    assert result["contravariant_event_checks"] == 8748
    assert result["concatenation_event_checks"] == 3888
    assert result["reachable_summaries"] == 39
    assert result["reachable_terminal_maps"] == 24
    assert result["longest_raw_representative"] == 10
    assert result["closed_summary_products"] == 1521
    assert result["associativity_triples"] == 59319
    assert result["partial_transport_composition"] == "NOT_TESTED"
    assert result["model_calls"] == 0


def test_optimized_control_does_not_disable_required_checks():
    completed = subprocess.run(
        [sys.executable, "-O", "-B", sc.__file__],
        check=True,
        capture_output=True,
        text=True,
        timeout=30,
    )
    result = json.loads(completed.stdout)
    assert result["status"] == "PASS_FINITE_COMPOSABLE_SUMMARIES"
    assert result["associativity_triples"] == 59319
    assert result["general_conversation_summary_algebra"] == "NOT_ESTABLISHED"
    assert result["model_calls"] == 0

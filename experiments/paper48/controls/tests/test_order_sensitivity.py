import json
import subprocess
import sys

import order_sensitivity as osw
import pytest


def test_same_event_multiset_does_not_determine_the_terminal_map():
    assert osw.event_bag("ab") == osw.event_bag("ba")
    assert osw.induced("ab") == (0, 2, 0)
    assert osw.induced("ba") == (1, 1, 0)
    assert osw.observe("ab", "site-of-atom-0") != osw.observe("ba", "site-of-atom-0")


def test_chronological_order_and_function_composition_have_opposite_written_order():
    assert osw.induced("ab") == osw.compose(osw.ACTIONS["b"], osw.ACTIONS["a"])
    assert osw.induced("ba") == osw.compose(osw.ACTIONS["a"], osw.ACTIONS["b"])


def test_equal_induced_maps_can_have_different_complete_ordered_effective_fusion_logs():
    assert osw.induced("bab") == osw.induced("abab") == (0, 0, 0)
    assert osw.observe("bab", "ordered-fusion-log") == (((0,), (1,)), ((2,), (0, 1)))
    assert osw.observe("abab", "ordered-fusion-log") == (((2,), (0,)), ((1,), (0, 2)))
    assert osw.observe("bab", "terminal-and-log") != osw.observe("abab", "terminal-and-log")


def test_complete_fusion_log_does_not_determine_terminal_placement():
    assert osw.observe("b", "ordered-fusion-log") == osw.observe("ba", "ordered-fusion-log")
    assert osw.observe("b", "terminal-map") != osw.observe("ba", "terminal-map")


def test_current_site_of_one_atom_is_weaker_than_the_complete_placement():
    assert osw.observe("", "site-of-atom-0") == osw.observe("b", "site-of-atom-0") == 0
    assert osw.observe("", "terminal-map") != osw.observe("b", "terminal-map")
    assert osw.induced("")[1] == 1
    assert osw.induced("b")[1] == 0


def test_equal_current_site_does_not_determine_the_next_effective_merger():
    assert osw.observe("", "site-of-atom-0") == osw.observe("b", "site-of-atom-0")
    assert osw.replay("b", initial_map=osw.induced(""))["fusion_log"] == (((0,), (1,)),)
    assert osw.replay("b", initial_map=osw.induced("b"))["fusion_log"] == ()


def test_current_map_reconstructs_future_mergers_without_the_past_log():
    left, right = osw.replay("bab"), osw.replay("abab")
    assert left["fusion_log"] != right["fusion_log"]
    for suffix in osw.words(4):
        fresh = osw.replay(suffix, initial_map=left["terminal_map"])["fusion_log"]
        assert osw.replay("bab" + suffix)["fusion_log"][len(left["fusion_log"]) :] == fresh
        assert osw.replay("abab" + suffix)["fusion_log"][len(right["fusion_log"]) :] == fresh


def test_fixed_atom_current_site_alone_supports_its_state_only_future_trace_here():
    for suffix in osw.words(4):
        assert osw.residual_site_trace(osw.induced(""), suffix, 0) == osw.residual_site_trace(
            osw.induced("b"), suffix, 0
        )


def test_equal_maps_support_all_atoms_state_only_future_traces():
    for suffix in osw.words(4):
        for atom in osw.SITES:
            assert osw.residual_site_trace(
                osw.induced("bab"), suffix, atom
            ) == osw.residual_site_trace(osw.induced("abab"), suffix, atom)


def test_effective_log_does_not_include_ineffective_letters_or_timestamps():
    assert "b" != "bb"
    assert osw.replay("b") == osw.replay("bb")


def test_independent_log_concatenation_is_not_chronological_execution():
    independent = osw.replay("b")["fusion_log"] + osw.replay("b")["fusion_log"]
    assert len(independent) == 2
    assert len(osw.replay("bb")["fusion_log"]) == 1
    after_prefix = osw.replay("b", initial_map=osw.induced("b"))
    assert after_prefix["fusion_log"] == ()


def test_bounded_packet_and_composition_controls_do_not_claim_partial_transport_results():
    result = osw.run_control()
    assert result["status"] == "PASS_FINITE_ORDER_WITNESSES"
    assert result["bounded_checks"] == {
        "packet_words_through_length": 6,
        "packet_words": 127,
        "prefix_and_suffix_length_bound": 4,
        "append_pairs": 961,
        "joint_append_pairs": 961,
        "total_map_update_compositions": 343,
        "equal_map_residual_state_traces": 93,
        "equal_map_residual_fusion_logs": 31,
    }
    assert result["partial_transport_composition"] == "NOT_TESTED"
    assert result["evidence_applicability"] == "NOT_MODELLED"
    assert result["general_C"] == "NOT_ESTABLISHED"
    assert result["model_calls"] == 0


@pytest.mark.parametrize("word", [None, ["a"], "c", "a" * 13])
def test_bad_or_oversized_words_are_refused(word):
    with pytest.raises(osw.Refusal):
        osw.replay(word)
    with pytest.raises(osw.Refusal):
        osw.induced(word)


@pytest.mark.parametrize("mapping", [(0, 1), (0, 1, 3), (0, True, 2), [0, 1, 2]])
def test_only_total_typed_maps_on_the_declared_sites_are_admitted(mapping):
    with pytest.raises(osw.Refusal, match="INVALID_TOTAL_MAP"):
        osw.append_map(mapping, "a")


def test_unknown_consumer_or_atom_is_not_silently_mapped_to_a_supported_task():
    with pytest.raises(osw.Refusal, match="UNSUPPORTED_CONSUMER"):
        osw.observe("ab", "current-qualification")
    with pytest.raises(osw.Refusal, match="INVALID_ATOM"):
        osw.residual_site_trace(osw.SITES, "a", True)


def test_optimized_source_only_control_preserves_all_required_checks():
    completed = subprocess.run(
        [sys.executable, "-O", "-B", osw.__file__],
        check=True,
        capture_output=True,
        text=True,
        timeout=10,
    )
    result = json.loads(completed.stdout)
    assert result["status"] == "PASS_FINITE_ORDER_WITNESSES"
    assert result["event_bag_counterexample"]["terminal_maps"] == [[0, 2, 0], [1, 1, 0]]
    assert (
        result["transformation_counterexample"]["ordered_fusion_logs"][0]
        != result["transformation_counterexample"]["ordered_fusion_logs"][1]
    )
    assert result["model_calls"] == 0

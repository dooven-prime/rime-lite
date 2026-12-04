from math import comb

import pytest
from circular_log_quotients import (
    census,
    distinguishing_depth,
    isolate_site,
    run,
    seed,
    transformation_count,
)


@pytest.mark.parametrize("n", [3, 4, 5, 6, 8, 17])
def test_probe_isolates_one_site_and_d_reads_its_packet(n):
    for q in range(n):
        start = seed(n)
        word = isolate_site(n, q)
        assert len(word + "d") <= 3 * n - 4
        isolated = run(start, word)
        assert isolated.placement == tuple(0 if site == q else 1 for site in range(n))
        assert len(isolated.log) == n - 2
        merged = run(isolated, "d")
        assert merged.log[-1] == ((q,), tuple(site for site in range(n) if site != q))


def test_probe_bound_is_attained_by_this_family():
    for n in range(3, 18):
        assert len(isolate_site(n, 3 % n) + "d") == 3 * n - 4


def test_closed_transformation_count_agrees_with_the_rank_sum():
    for n in range(3, 26):
        assert transformation_count(n) == n + sum(
            s * comb(n, s) ** 2 for s in range(2, n + 1)
        )


@pytest.mark.parametrize("n,joints,classes", [(3, 39, 27), (4, 292, 220), (5, 2505, 2025)])
def test_all_generated_joints_have_the_claimed_log_probe_partition(n, joints, classes):
    result = census(n)
    assert (result["joint_states"], result["log_probe_classes"]) == (joints, classes)


@pytest.mark.parametrize("n", [2, 6])
def test_census_does_not_silently_extend_its_checked_domain(n):
    with pytest.raises(ValueError, match="only n=3,4,5"):
        census(n)


@pytest.mark.parametrize("n,classes,depth", [(3, 27, 3), (4, 220, 4), (5, 2025, 6)])
def test_raw_refinement_stabilizes_at_the_exact_right_depth(n, classes, depth):
    result = distinguishing_depth(n)
    assert (result["log_classes"], result["right_depth"]) == (classes, depth)


@pytest.mark.parametrize("n", [2, 8])
def test_depth_census_does_not_silently_extend_its_checked_domain(n):
    with pytest.raises(ValueError, match="only n=3,...,7"):
        distinguishing_depth(n)

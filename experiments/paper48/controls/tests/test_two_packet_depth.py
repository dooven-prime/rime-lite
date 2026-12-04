from math import comb

import pytest

from two_packet_depth import census


@pytest.mark.parametrize("n", range(3, 31))
def test_raw_depth_and_first_fusion_agree_with_the_formulas(n):
    result = census(n, check_pairs=n <= 12)
    assert result["depth"] == 5 * n // 3 - 2
    assert result["checked_pairs"] == (comb(n * (n - 1), 2) if n <= 12 else 0)

"""Finite exact checks of the symmetry-reduced observation contract."""

from collections import Counter
from math import comb


def power_sums(values, degree):
    return tuple(sum(x ** k for x in values) for k in range(degree + 1))


def sufficient_order(weights, *, fixed_weights=False):
    if not weights or any(w <= 0 for w in weights):
        raise ValueError("nonempty classes must have positive sizes")
    r = len(weights)
    if fixed_weights and sorted(weights) == [2, 2, 8]:
        return 4
    return r if len(set(weights)) == 1 else min(sum(weights), 2 * r - 1)


def recover_weighted_histogram(weights, moments, *, fixed_weights=False):
    """Bounded control: enumerate nonnegative assignments with the given mass."""
    if (len(moments) <= sufficient_order(weights, fixed_weights=fixed_weights)
            or moments[0] != sum(weights)):
        raise ValueError("incorrect mass or insufficient observation order")

    def assignments(ws, first):
        weight, *rest = ws
        if not rest:
            x, rem = divmod(first, weight)
            if rem == 0:
                yield (x,)
            return
        for x in range(first // weight + 1):
            for tail in assignments(rest, first - x * weight):
                yield (x, *tail)

    answer = None
    for xs in assignments(weights, moments[1]):
        if any(sum(w * x ** k for w, x in zip(weights, xs)) != moments[k]
               for k in range(2, len(moments))):
            continue
        histogram = Counter()
        for w, x in zip(weights, xs):
            histogram[x] += w
        if answer is not None and histogram != answer:
            raise ArithmeticError("moments did not determine the histogram")
        answer = histogram
    if answer is None:
        raise ValueError("no compatible nonnegative histogram")
    return answer


def mixed_moment(pairs, u, v):
    return sum(current ** u * previous ** v for current, previous in pairs)


def packed_moment(pairs, base, k):
    return sum(comb(k, t) * base ** t * mixed_moment(pairs, k - t, t)
               for t in range(k + 1))

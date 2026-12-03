"""Exact controls for the even-return kernel certificate, without eigensolvers."""

from collections import Counter
from dataclasses import dataclass

from arithmetic import UnitCayley


def marked_endpoint_counts(graph: UnitCayley, steps: int) -> Counter[int]:
    if type(steps) is not int or steps < 0:
        raise ValueError("steps must be a nonnegative integer")
    counts = Counter({1: 1})
    multiplicity = Counter(letter.residue for letter in graph.letters)
    for _ in range(steps):
        reached: Counter[int] = Counter()
        for x, count in counts.items():
            for s, copies in multiplicity.items():
                reached[x * s % graph.modulus] += count * copies
        counts = reached
    return counts


@dataclass(frozen=True)
class EvenReturnCertificate:
    # These numerators have the common denominator degree ** steps.
    source_scaled_return: int
    quotient_scaled_return: int

    @property
    def new_mode_trace_numerator(self) -> int:
        return self.source_scaled_return - self.quotient_scaled_return

    @property
    def certifies_kernel_ball(self) -> bool:
        return self.new_mode_trace_numerator < self.quotient_scaled_return


def even_return_certificate(
    graph: UnitCayley, divisor: int, steps: int,
) -> EvenReturnCertificate:
    if type(steps) is not int or steps <= 0 or steps % 2:
        raise ValueError("certificate requires a positive even step count")
    if not graph.degree:
        raise ValueError("the normalized walk requires a nonempty marked alphabet")
    quotient = graph.pushforward(divisor)
    source_counts = marked_endpoint_counts(graph, steps)
    quotient_counts = marked_endpoint_counts(quotient, steps)
    return EvenReturnCertificate(len(graph.units) * source_counts[1],
                                 len(quotient.units) * quotient_counts[1])

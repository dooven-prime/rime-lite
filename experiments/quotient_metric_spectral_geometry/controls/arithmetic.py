"""Bounded arithmetic Cayley controls; no analytic GRH estimate is assumed.

Every admissible prime contributes two *letters*, even when their residues
coincide with other letters or with the identity. Exact graph distances and
floating point lazy-walk spectra are reported separately.
"""

from __future__ import annotations

import argparse
from collections import Counter, deque
from dataclasses import dataclass
from fractions import Fraction
import hashlib
import json
import math
from pathlib import Path
from typing import Dict, List, Optional, Sequence, Tuple

import numpy as np


def primes_through(limit: int) -> Tuple[int, ...]:
    """An elementary finite sieve, inclusive at the integer threshold."""
    if limit < 2:
        return ()
    sieve = bytearray(b"\x01") * (limit + 1)
    sieve[:2] = b"\x00\x00"
    for p in range(2, math.isqrt(limit) + 1):
        if sieve[p]:
            sieve[p * p : limit + 1 : p] = b"\x00" * (
                (limit - p * p) // p + 1
            )
    return tuple(p for p in range(2, limit + 1) if sieve[p])


@dataclass(frozen=True)
class PrimeLetter:
    prime: int
    direction: int
    residue: int


@dataclass(frozen=True)
class UnitCayley:
    """Units modulo q, marked by an inverse-closed prime alphabet.

    ``letters`` is a tuple, never a set. This is essential for the operator
    contract. A reduction reuses the source tuple in its original order.
    """

    modulus: int
    letters: Tuple[PrimeLetter, ...]

    def __post_init__(self) -> None:
        if self.modulus < 2:
            raise ValueError("the modulus must be at least 2")
        counts = Counter(letter.residue for letter in self.letters)
        for letter in self.letters:
            if letter.direction not in (-1, 1):
                raise ValueError("letter directions must be +1 or -1")
            if not 0 <= letter.residue < self.modulus:
                raise ValueError("letter residues must use canonical representatives")
            if math.gcd(letter.residue, self.modulus) != 1:
                raise ValueError("every letter must be a unit")
            if counts[letter.residue] != counts[pow(letter.residue, -1, self.modulus)]:
                raise ValueError("the marked alphabet must be inverse-closed")

    @property
    def units(self) -> Tuple[int, ...]:
        return tuple(a for a in range(1, self.modulus) if math.gcd(a, self.modulus) == 1)

    @property
    def degree(self) -> int:
        return len(self.letters)

    def distances(self) -> Dict[int, int]:
        """Exact BFS distances from identity; absent vertices are unreachable."""
        distances = {1: 0}
        queue = deque([1])
        while queue:
            vertex = queue.popleft()
            for letter in self.letters:
                neighbor = vertex * letter.residue % self.modulus
                if neighbor not in distances:
                    distances[neighbor] = distances[vertex] + 1
                    queue.append(neighbor)
        return distances

    def diameter(self) -> Optional[int]:
        distances = self.distances()
        if len(distances) != len(self.units):
            return None
        return max(distances.values())

    def adjacency(self) -> np.ndarray:
        """Unnormalized marked adjacency A, including all loops/multiplicity."""
        units = self.units
        index = {unit: i for i, unit in enumerate(units)}
        adjacency = np.zeros((len(units), len(units)), dtype=np.int64)
        for i, unit in enumerate(units):
            for letter in self.letters:
                adjacency[i, index[unit * letter.residue % self.modulus]] += 1
        return adjacency

    def lazy_spectrum(self) -> Optional[np.ndarray]:
        """Numerical eigenvalues of (I + A/degree)/2, increasing.

        An empty alphabet has no normalized walk in this contract. On a
        one-vertex group a nonempty walk has gap 1 by the zero-dimensional
        nonconstant-subspace convention.
        """
        if not self.degree:
            return None
        size = len(self.units)
        transition = (np.eye(size) + self.adjacency() / self.degree) / 2
        return np.linalg.eigvalsh(transition)

    def lazy_gap(self) -> Optional[float]:
        spectrum = self.lazy_spectrum()
        if spectrum is None:
            return None
        if len(spectrum) == 1:
            return 1.0
        return float(max(0.0, min(1.0, 1.0 - spectrum[-2])))

    def pushforward(self, target_modulus: int) -> "UnitCayley":
        """Push the identical source alphabet through a divisor reduction."""
        if target_modulus < 2 or self.modulus % target_modulus:
            raise ValueError("the target modulus must be a divisor at least 2")
        return UnitCayley(
            target_modulus,
            tuple(
                PrimeLetter(letter.prime, letter.direction, letter.residue % target_modulus)
                for letter in self.letters
            ),
        )


def prime_cayley(modulus: int, threshold: int) -> UnitCayley:
    if modulus < 2 or threshold < 0:
        raise ValueError("require modulus >= 2 and integer threshold >= 0")
    letters: List[PrimeLetter] = []
    for prime in primes_through(threshold):
        if modulus % prime:
            residue = prime % modulus
            letters.extend(
                (PrimeLetter(prime, 1, residue), PrimeLetter(prime, -1, pow(residue, -1, modulus)))
            )
    return UnitCayley(modulus, tuple(letters))


def _prime_primitive_root(prime: int) -> int:
    if prime not in primes_through(prime):
        raise ValueError("character enumeration currently supports prime moduli only")
    if prime == 2:
        return 1
    factors = [p for p in primes_through(prime - 1) if (prime - 1) % p == 0]
    for candidate in range(2, prime):
        if all(pow(candidate, (prime - 1) // p, prime) != 1 for p in factors):
            return candidate
    raise AssertionError("a prime-field primitive root must exist")


def prime_character_spectrum(graph: UnitCayley) -> np.ndarray:
    """Numerical character sums for every character at a prime modulus.

    This supports *any* inverse-closed prime-labelled tuple, including one
    obtained by pushforward. It uses the actual marked letters. Composite
    moduli are intentionally outside the character enumerator's scope.
    """
    prime = graph.modulus
    generator = _prime_primitive_root(prime)
    order = prime - 1
    logs = {pow(generator, exponent, prime): exponent for exponent in range(order)}
    return np.asarray(
        [
            sum(
                np.exp(2j * np.pi * frequency * logs[letter.residue] / order)
                for letter in graph.letters
            )
            for frequency in range(order)
        ],
        dtype=np.complex128,
    )


def _rounded(value: Optional[float]) -> Optional[float]:
    return None if value is None else round(value, 12)


def graph_report(modulus: int, threshold: int) -> dict:
    graph = prime_cayley(modulus, threshold)
    distances = graph.distances()
    units = graph.units
    report = {
        "modulus": modulus,
        "threshold": threshold,
        "unit_count": len(units),
        "marked_degree": graph.degree,
        "letter_residues": [letter.residue for letter in graph.letters],
        "identity_letters": sum(letter.residue == 1 for letter in graph.letters),
        "reachable_from_identity": len(distances),
        "connected": len(distances) == len(units),
        "component_count": len(units) // len(distances),
        "diameter": graph.diameter(),
        "reachable_distance_histogram": dict(sorted(Counter(distances.values()).items())),
        "lazy_gap_numerical": _rounded(graph.lazy_gap()),
        "character_scope": "prime modulus only",
    }
    if modulus in primes_through(modulus):
        characters = prime_character_spectrum(graph)
        matrix_spectrum = np.linalg.eigvalsh(graph.adjacency())
        residual = max(
            float(np.max(np.abs(np.sort(characters.real) - matrix_spectrum))),
            float(np.max(np.abs(characters.imag))),
        )
        report["character_matrix_max_residual"] = _rounded(residual)
    return report


def threshold_scan(modulus: int, limit: int, epsilon: float, diameter_bound: int) -> dict:
    """First satisfying integer thresholds in [0, limit], not tail guarantees.

    Spectral decisions use a floating eigensolver without a tolerance added
    to epsilon. Exact boundary certification would require a separate proof.
    All changes occur at primes, so scanning 0 and prime jumps is complete
    for this finite integer range.
    """
    if limit < 0 or not 0 < epsilon <= 1 or diameter_bound < 0:
        raise ValueError("require limit >= 0, 0 < epsilon <= 1, diameter_bound >= 0")
    generation = gap = diameter = None
    trace = []
    for threshold in (0,) + primes_through(limit):
        graph = prime_cayley(modulus, threshold)
        distances = graph.distances()
        connected = len(distances) == len(graph.units)
        current_diameter = max(distances.values()) if connected else None
        current_gap = graph.lazy_gap()
        if generation is None and connected:
            generation = threshold
        if gap is None and current_gap is not None and current_gap >= epsilon:
            gap = threshold
        if diameter is None and current_diameter is not None and current_diameter <= diameter_bound:
            diameter = threshold
        trace.append(
            {
                "X": threshold,
                "degree": graph.degree,
                "connected": connected,
                "diameter": current_diameter,
                "lazy_gap_numerical": _rounded(current_gap),
            }
        )
    return {
        "modulus": modulus,
        "searched_integer_thresholds": [0, limit],
        "gap_epsilon": epsilon,
        "diameter_bound": diameter_bound,
        "X_gen_exact_in_range": generation,
        "X_gap_numerical_in_range": gap,
        "X_diam_exact_in_range": diameter,
        "null_means": "not met in searched range; does not assert nonexistence",
        "prime_jump_trace": trace,
    }


def reduction_report(source_modulus: int, target_modulus: int, threshold: int) -> dict:
    source = prime_cayley(source_modulus, threshold)
    target = source.pushforward(target_modulus)
    source_units, target_units = source.units, target.units
    target_index = {unit: i for i, unit in enumerate(target_units)}
    pullback = np.zeros((len(source_units), len(target_units)), dtype=np.int64)
    for i, unit in enumerate(source_units):
        pullback[i, target_index[unit % target_modulus]] = 1
    difference = source.adjacency() @ pullback - pullback @ target.adjacency()
    if np.any(difference):
        raise AssertionError("the fixed marked alphabet must intertwine exactly")
    source_distances, target_distances = source.distances(), target.distances()
    report = {
        "source_modulus": source_modulus,
        "target_modulus": target_modulus,
        "threshold": threshold,
        "marked_degree_both_levels": source.degree,
        "source_and_target_connected": (
            len(source_distances) == len(source_units)
            and len(target_distances) == len(target_units)
        ),
        "target_is_pushforward_not_rebuilt": True,
        "integer_adjacency_intertwining_residual": int(np.max(np.abs(difference))),
        "independently_rebuilt_target_degree": prime_cayley(target_modulus, threshold).degree,
    }
    if report["source_and_target_connected"]:
        premiums = {
            unit: source_distances[unit] - target_distances[unit % target_modulus]
            for unit in source_units
        }
        kernel_radius = max(source_distances[unit] for unit in source_units if unit % target_modulus == 1)
        if min(premiums.values()) < 0 or max(premiums.values()) != kernel_radius:
            raise AssertionError("quotient metric/kernel-radius calibration failed")
        report.update(
            kernel_size=sum(unit % target_modulus == 1 for unit in source_units),
            kernel_environment_radius=kernel_radius,
            max_lifting_premium=max(premiums.values()),
            per_fibre_max_premium={
                str(unit): max(premiums[value] for value in source_units if value % target_modulus == unit)
                for unit in target_units
            },
        )
    return report


DEFAULT_MODULI = (2, 3, 4, 5, 7, 8, 9, 12, 15, 16, 25, 27, 32, 49)


def build_report(
    moduli: Sequence[int] = DEFAULT_MODULI,
    max_prime: int = 31,
    epsilon: float = 0.2,
    diameter_bound: int = 4,
) -> dict:
    return {
        "schema": "qmsg.arithmetic-calibration.v1",
        "research_status": "Computational Observation",
        "scope": "bounded exact graph distances and numerical lazy spectra; no GRH input",
        "generator_source_sha256": hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
        "numpy_version": np.__version__,
        "numerical_policy": {
            "eigensolver": "numpy.linalg.eigvalsh, float64",
            "report_decimal_places": 12,
            "character_matrix_test_absolute_tolerance": 1e-9,
            "gap_threshold_comparison": "unrounded float >= epsilon, no added tolerance",
            "certified_spectral_intervals": False,
        },
        "alphabet_contract": "two unit-cost letters per admissible prime, with multiplicity and loops",
        "moduli": list(moduli),
        "max_prime_threshold": max_prime,
        "gap_threshold_status": "floating point first-hit observations, not certified spectral inequalities",
        "graphs_at_final_threshold": [graph_report(q, max_prime) for q in moduli],
        "threshold_scans": [threshold_scan(q, max_prime, epsilon, diameter_bound) for q in moduli],
        "fixed_alphabet_reductions": [
            reduction_report(high, low, max_prime)
            for high, low in ((9, 3), (25, 5), (27, 9), (15, 5))
        ],
        "fixed_sparse_prime_power_tower": {
            "prime_threshold": 2,
            "scope": "same two prime-2 letters at every level, independent of main scan limit",
            "reductions": [
                reduction_report(high, low, 2)
                for high, low in ((9, 3), (27, 9), (81, 27))
            ],
        },
        "nonmonotone_gap_control": {
            "scope": "fixed two-state regression at X=2 and X=7, independent of main scan limit",
            "modulus": 3,
            "first_threshold": 2,
            "first_gap": _rounded(prime_cayley(3, 2).lazy_gap()),
            "later_threshold": 7,
            "later_gap": _rounded(prime_cayley(3, 7).lazy_gap()),
            "marked_adjacency_at_2": prime_cayley(3, 2).adjacency().tolist(),
            "marked_adjacency_at_7": prime_cayley(3, 7).adjacency().tolist(),
            "two_state_gap_exact": [
                str(Fraction(int(prime_cayley(3, x).adjacency()[0, 1]), prime_cayley(3, x).degree))
                for x in (2, 7)
            ],
            "explanation": "prime 7 adds identity letters and decreases the normalized gap",
        },
    }


def main(argv: Optional[Sequence[str]] = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--moduli", nargs="+", type=int, default=DEFAULT_MODULI)
    parser.add_argument("--max-prime", type=int, default=31)
    parser.add_argument("--epsilon", type=float, default=0.2)
    parser.add_argument("--diameter", type=int, default=4)
    parser.add_argument("--output", type=Path, help="new output file; an existing file is not replaced")
    args = parser.parse_args(argv)
    report = build_report(args.moduli, args.max_prime, args.epsilon, args.diameter)
    serialized = json.dumps(report, indent=2, sort_keys=True, allow_nan=False) + "\n"
    if args.output is None:
        print(serialized, end="")
    else:
        args.output.parent.mkdir(parents=True, exist_ok=True)
        with args.output.open("x", encoding="utf-8") as stream:
            stream.write(serialized)
        print(str(args.output))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())

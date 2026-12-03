"""Actual marked-word counts and their central-character matrix coefficients.

Word counts use Python integers. Character blocks and Fourier inversion use
complex128 and are numerical checks, never proof certificates. Exact shortest
word multiplicities are taken from integer counts, not rounded Fourier output.
"""

from __future__ import annotations

import argparse
from collections import defaultdict
import hashlib
import json
from pathlib import Path
from typing import Dict, Optional, Sequence, Tuple

import numpy as np


def exact_word_counts(modulus: int, maximum_length: int):
    if modulus < 2 or maximum_length < 0:
        raise ValueError("require modulus >= 2 and maximum length >= 0")
    current: Dict[Tuple[int, int, int], int] = {(0, 0, 0): 1}
    layers = [dict(current)]
    # Deliberately enumerate four occurrences even at modulus 2.
    for _ in range(maximum_length):
        following = defaultdict(int)
        for (x, y, z), count in current.items():
            following[((x + 1) % modulus, y, z)] += count
            following[((x - 1) % modulus, y, z)] += count
            following[(x, (y + 1) % modulus, (z + x) % modulus)] += count
            following[(x, (y - 1) % modulus, (z - x) % modulus)] += count
        current = dict(following)
        if sum(current.values()) != 4 ** (len(layers)):
            raise AssertionError("marked word count lost multiplicity")
        layers.append(current)
    return layers


def central_character_blocks(modulus: int):
    """m blocks on m^2 horizontal endpoints; prime modulus is unnecessary.

    Vectors are column distributions. A Y-step born at horizontal x has
    the factor exp(2*pi*i*t*x/m); X-steps have factor one. These blocks are
    indexed by central characters, not asserted irreducible at composite m.
    """
    if modulus < 2:
        raise ValueError("modulus must be at least 2")
    blocks = []
    for frequency in range(modulus):
        matrix = np.zeros((modulus**2, modulus**2), dtype=np.complex128)
        for x in range(modulus):
            phase = np.exp(2j * np.pi * frequency * x / modulus)
            for y in range(modulus):
                origin = x * modulus + y
                matrix[((x + 1) % modulus) * modulus + y, origin] += 1
                matrix[((x - 1) % modulus) * modulus + y, origin] += 1
                matrix[x * modulus + (y + 1) % modulus, origin] += phase
                matrix[x * modulus + (y - 1) % modulus, origin] += phase.conjugate()
        blocks.append(matrix)
    return blocks


def count_control(modulus: int, maximum_length: int = 10, tolerance: float = 1e-7) -> dict:
    if maximum_length > 20 or modulus > 7:
        raise ValueError("dense numerical controls are limited to m<=7 and L<=20")
    if not np.isfinite(tolerance) or tolerance <= 0:
        raise ValueError("tolerance must be finite and positive")
    counts = exact_word_counts(modulus, maximum_length)
    blocks = central_character_blocks(modulus)
    block_vectors = np.zeros((modulus, modulus**2), dtype=np.complex128)
    block_vectors[:, 0] = 1
    transform = np.exp(2j * np.pi * np.outer(np.arange(modulus), np.arange(modulus)) / modulus)
    first_hits = {}
    max_block_residual = max_inverse_residual = 0.0
    zero_block_exact = True
    for length, layer in enumerate(counts):
        tensor = np.zeros((modulus**2, modulus), dtype=object)
        for (x, y, z), count in layer.items():
            tensor[x * modulus + y, z] = count
            first_hits.setdefault((x, y, z), (length, count))
        numeric_tensor = np.asarray(tensor, dtype=np.float64)
        actual_hat = transform @ numeric_tensor.T
        max_block_residual = max(max_block_residual, float(np.max(np.abs(actual_hat - block_vectors))))
        reconstructed = (transform.conjugate().T @ block_vectors / modulus).T
        max_inverse_residual = max(max_inverse_residual, float(np.max(np.abs(reconstructed - numeric_tensor))))
        # t=0 is checked exactly against an independent quotient count step.
        quotient_count = {divmod(index, modulus): sum(row) for index, row in enumerate(tensor)}
        if length == 0:
            previous = {(0, 0): 1}
        else:
            updated = defaultdict(int)
            for (x, y), count in previous.items():
                for target in (((x + 1) % modulus, y), ((x - 1) % modulus, y),
                               (x, (y + 1) % modulus), (x, (y - 1) % modulus)):
                    updated[target] += count
            previous = dict(updated)
        zero_block_exact &= all(count == previous.get(v, 0) for v, count in quotient_count.items())
        if length < maximum_length:
            block_vectors = np.asarray([block @ vector for block, vector in zip(blocks, block_vectors)])
    if not zero_block_exact or max_block_residual > tolerance or max_inverse_residual > tolerance:
        raise AssertionError("central Fourier count control failed")
    return {
        "modulus": modulus,
        "lengths_inclusive": [0, maximum_length],
        "integer_count_scope": "four marked letters, Python arbitrary-precision integers",
        "zero_character_quotient_counts_exact": zero_block_exact,
        "block_matrix_coefficient_max_residual": max_block_residual,
        "inverse_transform_max_residual": max_inverse_residual,
        "tolerance": tolerance,
        "numerical_status": "complex128 comparison, not a Lean or interval certificate",
        "first_hits_in_checked_range": [
            {"element": list(v), "distance": value[0], "shortest_word_count": value[1]}
            for v, value in sorted(first_hits.items())
        ],
    }


def main(argv: Optional[Sequence[str]] = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--moduli", type=int, nargs="+", default=[2, 3, 5])
    parser.add_argument("--max-length", type=int, default=10)
    parser.add_argument("--output", type=Path)
    args = parser.parse_args(argv)
    report = {
        "schema": "qmsg.marked-fourier-counts.v1",
        "research_status": "Computational Observation",
        "source_sha256": hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
        "numpy_version": np.__version__,
        "controls": [count_control(m, args.max_length) for m in args.moduli],
        "nonclaim": "first hits are exact integer computations; Fourier comparisons are floating, not exact reconstruction certificates",
    }
    serialized = json.dumps(report, sort_keys=True, indent=2, allow_nan=False) + "\n"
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

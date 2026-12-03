"""Exact finite marked-group word metrics for QMSG calibration.

An alphabet is a tuple, not a set: repeated letters and identity projections
remain distinct steps of the associated adjacency operator. Unit-cost BFS is
unaffected by repeated steps but the spectrum generally is affected.
"""

from collections import Counter, deque
from dataclasses import dataclass
from math import isqrt
from typing import Callable, Dict, Generic, Hashable, List, Optional, Tuple, TypeVar


E = TypeVar("E", bound=Hashable)
Q = TypeVar("Q", bound=Hashable)


@dataclass(frozen=True)
class MarkedGroup(Generic[E]):
    elements: Tuple[E, ...]
    identity: E
    multiply: Callable[[E, E], E]
    letters: Tuple[Tuple[str, E], ...]
    inverse_indices: Tuple[int, ...]
    name: str

    def __post_init__(self) -> None:
        carrier = set(self.elements)
        if not carrier or len(carrier) != len(self.elements):
            raise ValueError("carrier must be nonempty and duplicate-free")
        if self.identity not in carrier or len(self.letters) != len(self.inverse_indices):
            raise ValueError("identity and inverse alphabet must be declared")
        if len({name for name, _ in self.letters}) != len(self.letters):
            raise ValueError("letter names must be distinct even if their values coincide")
        for i, (_, value) in enumerate(self.letters):
            j = self.inverse_indices[i]
            if value not in carrier or not 0 <= j < len(self.letters):
                raise ValueError("letter outside carrier or invalid inverse index")
            inverse = self.letters[j][1]
            if self.inverse_indices[j] != i or self.multiply(value, inverse) != self.identity:
                raise ValueError("inverse marking must be an involution")

    def evaluate(self, word: List[str]) -> E:
        lookup = dict(self.letters)
        value = self.identity
        for name in word:
            value = self.multiply(value, lookup[name])
        return value

    def inverse_word(self, word: List[str]) -> List[str]:
        inverse = {
            name: self.letters[self.inverse_indices[i]][0]
            for i, (name, _) in enumerate(self.letters)
        }
        return [inverse[name] for name in reversed(word)]


@dataclass
class BFSResult(Generic[E]):
    group: MarkedGroup[E]
    distance: Dict[E, int]
    parent: Dict[E, Optional[Tuple[E, int]]]

    def word(self, target: E) -> List[str]:
        result = []
        current = target
        while self.parent[current] is not None:
            previous, index = self.parent[current]  # type: ignore[misc]
            result.append(self.group.letters[index][0])
            current = previous
        result.reverse()
        return result


def bfs(group: MarkedGroup[E]) -> BFSResult[E]:
    """Return exact distances and one shortest raw alphabet word per element."""
    carrier = set(group.elements)
    distance = {group.identity: 0}
    parent = {group.identity: None}  # type: Dict[E, Optional[Tuple[E, int]]]
    pending = deque([group.identity])
    while pending:
        current = pending.popleft()
        for i, (_, step) in enumerate(group.letters):
            nxt = group.multiply(current, step)
            if nxt not in carrier:
                raise ValueError("marked step left the declared carrier")
            if nxt not in distance:
                distance[nxt] = distance[current] + 1
                parent[nxt] = (current, i)
                pending.append(nxt)
    if len(distance) != len(group.elements):
        raise ValueError("alphabet does not generate the declared carrier")
    return BFSResult(group, distance, parent)


def cyclic_group(modulus: int) -> MarkedGroup[int]:
    if modulus < 1:
        raise ValueError("modulus must be positive")
    return MarkedGroup(
        tuple(range(modulus)), 0, lambda a, b: (a + b) % modulus,
        (("+", 1 % modulus), ("-", -1 % modulus)), (1, 0),
        "C_{}".format(modulus),
    )


def dihedral_group(modulus: int) -> MarkedGroup[Tuple[int, int]]:
    """D_(2m) as (rotation, reflection), with alphabet r, r^-1, s."""
    if modulus < 2:
        raise ValueError("dihedral modulus must be at least two")

    def multiply(g: Tuple[int, int], h: Tuple[int, int]) -> Tuple[int, int]:
        a, b = g
        c, d = h
        return ((a + (-1 if b else 1) * c) % modulus, (b + d) % 2)

    return MarkedGroup(
        tuple((a, b) for a in range(modulus) for b in range(2)),
        (0, 0), multiply,
        (("r", (1, 0)), ("r-", ((-1) % modulus, 0)), ("s", (0, 1))),
        (1, 0, 2), "D_{}".format(2 * modulus),
    )


def dihedral_reflection_quotient() -> MarkedGroup[int]:
    return MarkedGroup(
        (0, 1), 0, lambda a, b: (a + b) % 2,
        (("r", 0), ("r-", 0), ("s", 1)), (1, 0, 2),
        "C_2_with_two_marked_loops",
    )


def heisenberg_group(modulus: int) -> MarkedGroup[Tuple[int, int, int]]:
    if modulus < 2:
        raise ValueError("Heisenberg modulus must be at least two")

    def multiply(g: Tuple[int, int, int], h: Tuple[int, int, int]) -> Tuple[int, int, int]:
        x, y, z = g
        a, b, c = h
        return ((x + a) % modulus, (y + b) % modulus, (z + c + x * b) % modulus)

    return MarkedGroup(
        tuple((x, y, z) for x in range(modulus) for y in range(modulus)
              for z in range(modulus)),
        (0, 0, 0), multiply,
        (("X", (1, 0, 0)), ("X-", ((-1) % modulus, 0, 0)),
         ("Y", (0, 1, 0)), ("Y-", (0, (-1) % modulus, 0))),
        (1, 0, 3, 2), "UT3_Zmod_{}".format(modulus),
    )


def heisenberg_quotient(modulus: int) -> MarkedGroup[Tuple[int, int]]:
    if modulus < 2:
        raise ValueError("Heisenberg quotient modulus must be at least two")
    return MarkedGroup(
        tuple((x, y) for x in range(modulus) for y in range(modulus)),
        (0, 0), lambda g, h: ((g[0] + h[0]) % modulus, (g[1] + h[1]) % modulus),
        (("X", (1, 0)), ("X-", ((-1) % modulus, 0)),
         ("Y", (0, 1)), ("Y-", (0, (-1) % modulus))),
        (1, 0, 3, 2), "C_{}xC_{}".format(modulus, modulus),
    )


def central_length_calibration(modulus: int, z: int) -> int:
    """Classical short-lift target 2 ceil(2 sqrt(min(z,m-z))), m >= 12.

    Integer arithmetic avoids floating roundoff at square thresholds. This is
    a calibration formula, not a proof of its all-modulus validity.
    """
    if modulus < 12 or not 0 <= z < modulus:
        raise ValueError("calibration formula declared only for m >= 12 and 0 <= z < m")
    target = 4 * min(z, modulus - z)
    root = isqrt(target)
    return 2 * (root if root * root == target else root + 1)


def quotient_fibre_report(
    source: MarkedGroup[E], quotient: MarkedGroup[Q], projection: Callable[[E], Q]
) -> dict:
    """Check projected letters and report exact costs in every quotient fibre."""
    if projection(source.identity) != quotient.identity:
        raise ValueError("projection must preserve identity")
    if len(source.letters) != len(quotient.letters):
        raise ValueError("quotient must preserve the entire marked alphabet")
    for (name, value), (qname, qvalue) in zip(source.letters, quotient.letters):
        if name != qname or projection(value) != qvalue:
            raise ValueError("quotient letters must be projected with multiplicity")
    for g in source.elements:
        for (_, s), (_, qs) in zip(source.letters, quotient.letters):
            if projection(source.multiply(g, s)) != quotient.multiply(projection(g), qs):
                raise ValueError("projection does not intertwine marked edges")
    exact = bfs(source)
    qexact = bfs(quotient)
    fibres = {y: [] for y in quotient.elements}
    for g in source.elements:
        fibres[projection(g)].append(g)
    rows = []
    for y in quotient.elements:
        values = fibres[y]
        if not values:
            raise ValueError("quotient map must be surjective")
        costs = [exact.distance[g] for g in values]
        qcost = qexact.distance[y]
        if min(costs) != qcost:
            raise AssertionError("quotient distance differs from fibre minimum")
        histogram = Counter(c - qcost for c in costs)
        if min(histogram) < 0:
            raise AssertionError("negative quotient premium")
        rows.append({
            "image": y,
            "size": len(values),
            "minimum_distance": min(costs),
            "quotient_distance": qcost,
            "maximum_distance": max(costs),
            "amplitude": max(costs) - qcost,
            "premium_histogram": {str(k): histogram[k] for k in sorted(histogram)},
            "maximum_count": histogram[max(histogram)],
        })
    kernel_radius = max(exact.distance[g] for g in fibres[quotient.identity])
    max_premium = max(row["amplitude"] for row in rows)
    if kernel_radius != max_premium:
        raise AssertionError("maximum premium differs from environmental kernel radius")
    extremal = [g for g in source.elements
                if exact.distance[g] - qexact.distance[projection(g)] == max_premium]
    witness = extremal[0]
    witness_word = exact.word(witness)
    if source.evaluate(witness_word) != witness or len(witness_word) != exact.distance[witness]:
        raise AssertionError("shortest-word witness failed replay")
    source_diameter = max(exact.distance.values())
    quotient_diameter = max(qexact.distance.values())
    return {
        "group": source.name,
        "quotient": quotient.name,
        "group_order": len(source.elements),
        "quotient_order": len(quotient.elements),
        "alphabet": [name for name, _ in source.letters],
        "source_diameter": source_diameter,
        "quotient_diameter": quotient_diameter,
        "diameters_equal": source_diameter == quotient_diameter,
        "kernel_radius": kernel_radius,
        "maximum_premium": max_premium,
        "maximum_premium_count": len(extremal),
        "maximum_premium_witness": {"element": witness, "word": witness_word,
                                    "distance": exact.distance[witness]},
        "fibres": rows,
    }


def marked_adjacency(group: MarkedGroup[E]):
    """Dense unnormalised right adjacency; small numerical controls only."""
    import numpy as np

    index = {g: i for i, g in enumerate(group.elements)}
    matrix = np.zeros((len(index), len(index)), dtype=np.int64)
    for g, i in index.items():
        for _, s in group.letters:
            matrix[i, index[group.multiply(g, s)]] += 1
    return matrix


def quotient_spectral_control(
    source: MarkedGroup[E], quotient: MarkedGroup[Q], projection: Callable[[E], Q]
) -> dict:
    """Exact integer intertwining and floating isometric compression checks."""
    import numpy as np

    a = marked_adjacency(source)
    b = marked_adjacency(quotient)
    qindex = {g: i for i, g in enumerate(quotient.elements)}
    pullback = np.zeros((len(source.elements), len(quotient.elements)), dtype=np.int64)
    for i, g in enumerate(source.elements):
        pullback[i, qindex[projection(g)]] = 1
    intertwining = a @ pullback - pullback @ b
    if np.any(intertwining):
        raise AssertionError("marked quotient adjacency does not intertwine")
    sizes = pullback.sum(axis=0)
    if not np.all(sizes == sizes[0]):
        raise ValueError("group quotient fibres must have equal cardinality")
    isometry = pullback / np.sqrt(float(sizes[0]))
    residual = float(np.max(np.abs(isometry.T @ a @ isometry - b)))
    if residual > 1e-10:
        raise AssertionError("numerical quotient compression mismatch")
    return {
        "scope": "exact_integer_intertwining_and_floating_compression",
        "intertwining_maximum_integer_error": int(np.max(np.abs(intertwining))),
        "isometric_compression_maximum_absolute_error": residual,
        "quotient_row_weight": int(b[0].sum()),
        "identity_loop_weight_at_quotient_identity": int(b[0, 0]),
    }


def heisenberg_prime_fourier_control(prime: int) -> dict:
    """Compare the full adjacency with classical prime Heisenberg irrep blocks.

    There are p^2 one-dimensional quotient characters, and p-1 clock/shift
    blocks of dimension p, each repeated p times in the regular representation.
    Eigenvalue comparison is floating numerical evidence, not a certificate.
    """
    import numpy as np

    if prime < 2 or any(prime % d == 0 for d in range(2, isqrt(prime) + 1)):
        raise ValueError("irreducible-block control requires a prime")
    if prime > 7:
        raise ValueError("dense control is deliberately restricted to p <= 7")
    group = heisenberg_group(prime)
    adjacency = marked_adjacency(group)
    full = np.linalg.eigvalsh(adjacency.astype(float))
    one_dimensional = [2 * np.cos(2 * np.pi * a / prime) +
                       2 * np.cos(2 * np.pi * b / prime)
                       for a in range(prime) for b in range(prime)]
    block_eigenvalues = list(one_dimensional)
    shift = np.zeros((prime, prime), dtype=complex)
    for j in range(prime):
        shift[j, (j + 1) % prime] = 1
    for r in range(1, prime):
        clock = np.diag(np.exp(2j * np.pi * r * np.arange(prime) / prime))
        block = shift + shift.conj().T + clock + clock.conj().T
        eigenvalues = np.linalg.eigvalsh(block)
        block_eigenvalues.extend(np.repeat(eigenvalues, prime).tolist())
    residual = float(np.max(np.abs(np.sort(full) - np.sort(block_eigenvalues))))
    if residual > 1e-9:
        raise AssertionError("classical Fourier block spectrum differs from full adjacency")
    return {
        "prime": prime,
        "scope": "floating_numerical_comparison_not_Lean_certified",
        "quotient_character_count": prime * prime,
        "nontrivial_center_block_count": prime - 1,
        "nontrivial_center_block_dimension": prime,
        "regular_multiplicity_per_block": prime,
        "eigenvalue_count": len(block_eigenvalues),
        "maximum_sorted_eigenvalue_error": residual,
        "tolerance": 1e-9,
    }

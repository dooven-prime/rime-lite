"""Exact rational EP-algebra check, separate from the historical floating-point census."""

from __future__ import annotations

import argparse
import ast
import hashlib
from itertools import combinations
import json
from pathlib import Path

import sympy as sp


ROOT = Path(__file__).resolve().parents[3]
LEAN = ROOT / "experiments/paper2/lean"
AXES = ((0, 1, 3, 4), (6, 7, 9, 10), (12, 13, 15, 16))


def require(condition, message):
    if not condition:
        raise ValueError(message)


def core_generators():
    text = (LEAN / "RubikSpectralCert/RepoData.lean").read_text(encoding="utf-8")
    declaration = text.split("def ep :", 1)[1].split("def eo :", 1)[0]
    rows = ast.literal_eval(declaration.split(":=", 1)[1].strip().replace("!", ""))
    require(len(rows) == 18 and all(sorted(row) == list(range(12)) for row in rows),
            "expected 18 literal permutations of 12 edge positions")
    matrices = [sp.Matrix(12, 12, lambda i, j: int(row[j] == i)) for row in rows]
    return [sum((matrices[g] for g in axis), sp.zeros(12)) / 4 for axis in AXES]


def independent(matrix, echelon):
    row = list(matrix)
    for pivot, previous in sorted(echelon.items()):
        if row[pivot]:
            coefficient = row[pivot]
            row = [a - coefficient * b for a, b in zip(row, previous)]
    pivot = next((i for i, entry in enumerate(row) if entry), None)
    if pivot is None:
        return False
    coefficient = row[pivot]
    echelon[pivot] = [entry / coefficient for entry in row]
    return True


def algebra_basis(generators):
    basis, words, echelon = [], [], {}
    require(independent(sp.eye(12), echelon), "identity is zero")
    basis.append(sp.eye(12))
    words.append([])
    cursor = 0
    while cursor < len(basis):
        for axis, generator in enumerate(generators):
            product = basis[cursor] * generator
            if independent(product, echelon):
                basis.append(product)
                words.append(words[cursor] + [axis])
        cursor += 1
    return basis, words


def span_rank(matrices):
    return sp.Matrix.hstack(*(matrix.reshape(144, 1) for matrix in matrices)).rank()


def encode(matrix):
    return [[str(entry) for entry in row] for row in matrix.tolist()]


def check():
    sources = [Path(__file__), LEAN / "RubikSpectralCert/RepoData.lean",
               LEAN / "RubikSpectralCert/Blocks.lean", LEAN / "Paper2/CommutatorSupport.lean"]
    before = {path.relative_to(ROOT).as_posix(): hashlib.sha256(path.read_bytes()).hexdigest()
              for path in sources}
    generators = core_generators()
    require(all(g.T == g for g in generators), "axis averages must be symmetric")
    basis, words = algebra_basis(generators)
    require(len(basis) == 20, "EP algebra dimension differs")
    constraints = sp.Matrix.hstack(*(sp.Matrix.vstack(*(
        (b * g - g * b).reshape(144, 1) for g in generators)) for b in basis))
    coefficients = constraints.nullspace()
    require(len(coefficients) == 8, "EP center dimension differs")
    center = [sum((coefficient[i] * b for i, b in enumerate(basis)), sp.zeros(12))
              for coefficient in coefficients]
    require(all(z.T == z for z in center), "expected a real symmetric center basis")
    for base in range(2, 12):
        separator = sum((base ** i * z for i, z in enumerate(center)), sp.zeros(12))
        eigenvalues = separator.eigenvals()
        if len(eigenvalues) == 8 and all(value.is_Rational for value in eigenvalues):
            break
    else:
        raise ValueError("no rational separating center element found")
    projectors, components = [], []
    pairs = list(combinations(range(3), 2))
    for value in sorted(eigenvalues):
        projector = sp.eye(12)
        for other in eigenvalues:
            if other != value:
                projector = projector * (separator - other * sp.eye(12)) / (value - other)
        require(projector == projector.T and projector ** 2 == projector,
                "central spectral projector identity failed")
        require(all(projector * g == g * projector for g in generators),
                "central spectral projector does not commute with a generator")
        rank = projector.rank()
        dimension = span_rank([projector * b for b in basis])
        require(rank in (1, 2) and dimension == rank ** 2,
                "restricted algebra is not the full matrix algebra on its core component")
        norms = {}
        for a, c in pairs:
            commutator = projector * (generators[a] * generators[c] - generators[c] * generators[a])
            # The actual EP representation tensors the 12-dimensional core with I_12.
            norms[f"{a},{c}"] = str(12 * sum(entry ** 2 for entry in commutator))
        require((any(sp.Rational(value) > 0 for value in norms.values())) == (rank == 2),
                "component-wide commutativity is inconsistent with its simple algebra")
        components.append({
            "center_eigenvalue": str(value), "core_rank": rank,
            "ep_dimension": 12 * rank, "simple_matrix_size": rank,
            "restricted_algebra_dimension": dimension, "representation_multiplicity": 12,
            "ep_commutator_frobenius_squared": norms, "core_projector": encode(projector),
        })
        projectors.append(projector)
    require(sum(projectors, sp.zeros(12)) == sp.eye(12), "central projectors do not sum to identity")
    require(all(left * right == sp.zeros(12) for left, right in combinations(projectors, 2)),
            "central projectors are not orthogonal")
    require(sorted(row["core_rank"] for row in components) == [1] * 4 + [2] * 4,
            "simple-component census differs")
    require(before == {path.relative_to(ROOT).as_posix(): hashlib.sha256(path.read_bytes()).hexdigest()
                       for path in sources}, "EP check sources changed during execution")
    return {
        "status": "PASS_EXACT_RATIONAL_EP_ALGEBRA_CHECK", "inputs": before,
        "arithmetic": "SymPy rational arithmetic; not a Lean kernel declaration",
        "sympy_version": sp.__version__, "axis_quarter_moves": AXES,
        "algebra_dimension": 20, "center_dimension": 8, "basis_words": words,
        "center_coefficients_in_word_basis": [encode(c) for c in coefficients],
        "separator_base": base, "components": components,
        "decomposition": "M_2(C)^4 + C^4", "all_m2_components_family_noncommutative": True,
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path, default=ROOT / "output/paper2-v3/ep-algebra.run.json")
    args = parser.parse_args()
    destination = args.output.resolve()
    require(destination.is_relative_to(ROOT / "output"), "runtime results must remain under root output/")
    destination.parent.mkdir(parents=True, exist_ok=True)
    destination.unlink(missing_ok=True)
    result = check()
    destination.write_text(json.dumps(result, indent=2) + "\n", encoding="utf-8", newline="\n")
    print(result["status"], flush=True)
    for row in result["components"]:
        print(row["ep_dimension"], row["simple_matrix_size"], row["ep_commutator_frobenius_squared"])
    print(f"Exact rational check, not Lean: {destination}")


if __name__ == "__main__":
    main()

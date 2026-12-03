"""Bounded exact BFS calibrations and small numerical Fourier controls."""

import argparse
import hashlib
import json
from pathlib import Path
import platform

import numpy as np

if __package__:
    from .finite import (bfs, central_length_calibration, cyclic_group,
                         dihedral_group, dihedral_reflection_quotient,
                         heisenberg_group, heisenberg_prime_fourier_control,
                         heisenberg_quotient, quotient_fibre_report,
                         quotient_spectral_control)
else:
    from finite import (bfs, central_length_calibration, cyclic_group,
                        dihedral_group, dihedral_reflection_quotient,
                        heisenberg_group, heisenberg_prime_fourier_control,
                        heisenberg_quotient, quotient_fibre_report,
                        quotient_spectral_control)


def calibration(minimum: int = 2, maximum: int = 20) -> dict:
    if not 2 <= minimum <= maximum:
        raise ValueError("require 2 <= minimum <= maximum")
    rows = []
    for modulus in range(minimum, maximum + 1):
        group = heisenberg_group(modulus)
        quotient = heisenberg_quotient(modulus)
        row = quotient_fibre_report(group, quotient, lambda g: g[:2])
        row["modulus"] = modulus
        if modulus >= 12:
            exact = bfs(group)
            actual = [exact.distance[(0, 0, z)] for z in range(modulus)]
            predicted = [central_length_calibration(modulus, z) for z in range(modulus)]
            if actual != predicted:
                raise AssertionError("central short-lift calibration failed")
            if row["kernel_radius"] != central_length_calibration(modulus, modulus // 2):
                raise AssertionError("central kernel-radius calibration failed")
            row["central_formula_control"] = {
                "status": "PASS", "scope": "finite_modulus_only",
                "bfs_lengths": actual, "formula_lengths": predicted,
            }
        else:
            row["central_formula_control"] = {"status": "OUTSIDE_DECLARED_M_GE_12_SCOPE"}
        if modulus in (3, 5):
            row["quotient_operator_control"] = quotient_spectral_control(
                group, quotient, lambda g: g[:2])
            row["prime_fourier_control"] = heisenberg_prime_fourier_control(modulus)
        rows.append(row)

    cyclic = []
    dihedral = []
    for modulus in range(2, 13):
        group = cyclic_group(modulus)
        exact = bfs(group)
        if any(exact.distance[a] != min(a, modulus - a) for a in group.elements):
            raise AssertionError("cyclic word-length calibration failed")
        cyclic.append({"modulus": modulus, "order": modulus,
                       "diameter": max(exact.distance.values()),
                       "word_length_formula_checked": True})
        reflection = dihedral_group(modulus)
        rexact = bfs(reflection)
        if any(rexact.distance[(a, b)] != min(a, modulus - a) + b
               for a, b in reflection.elements):
            raise AssertionError("dihedral word-length calibration failed")
        row = quotient_fibre_report(reflection, dihedral_reflection_quotient(), lambda g: g[1])
        row["modulus"] = modulus
        row["word_length_formula_checked"] = True
        if modulus == 5:
            row["quotient_operator_control"] = quotient_spectral_control(
                reflection, dihedral_reflection_quotient(), lambda g: g[1])
        dihedral.append(row)

    return {
        "schema": "qmsg.calibration.v1",
        "research_status": "Computational Observation",
        "claim_boundary": "Exact bounded BFS and floating numerical controls; not an all-parameter theorem or Lean computation certificate.",
        "source_sha256": {
            name: hashlib.sha256(Path(__file__).with_name(name).read_bytes()).hexdigest()
            for name in ("finite.py", "calibrate.py")
        },
        "python_version": platform.python_version(),
        "numpy_version": np.__version__,
        "parameters": {"heisenberg_moduli": [minimum, maximum],
                       "cyclic_dihedral_moduli": [2, 12],
                       "prime_fourier_controls": [p for p in (3, 5) if minimum <= p <= maximum]},
        "cost_contract": "unit marked-letter cost; right multiplication; quotient preserves every alphabet occurrence and identity loop",
        "classical_calibration": "Heisenberg central word-length formula is classical calibration, not a novelty claim.",
        "heisenberg": rows,
        "cyclic": cyclic,
        "dihedral_reflection_quotient": dihedral,
        "equal_diameter_positive_premium_moduli": [row["modulus"] for row in rows
            if row["diameters_equal"] and row["maximum_premium"] > 0],
    }


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--min-modulus", type=int, default=2)
    parser.add_argument("--max-modulus", type=int, default=20)
    parser.add_argument("--output", type=Path, help="new result file; existing files are preserved")
    args = parser.parse_args()
    result = calibration(args.min_modulus, args.max_modulus)
    text = json.dumps(result, indent=2, sort_keys=True, allow_nan=False) + "\n"
    if args.output is None:
        print(text, end="")
    else:
        args.output.parent.mkdir(parents=True, exist_ok=True)
        with args.output.open("x", encoding="utf-8") as handle:
            handle.write(text)
        print(json.dumps({"status": "PASS", "output": str(args.output),
                          "heisenberg_moduli": result["parameters"]["heisenberg_moduli"],
                          "equal_diameter_positive_premium_moduli":
                          result["equal_diameter_positive_premium_moduli"]}))


if __name__ == "__main__":
    main()

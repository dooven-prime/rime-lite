"""Check the Lean axiom audit for the 38 Paper XXI v2 declarations."""

import argparse
from pathlib import Path
import re


AUDIT_SOURCE = Path(__file__).resolve().parents[1] / "lean/Paper21AxiomAudit.lean"
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
RECORD = re.compile(
    r"'(Paper21\.\S+)' (?:depends on axioms:\s*\[([^\]]*)\]"
    r"|does not depend on any axioms)"
)


def validate(output, source):
    expected = re.findall(r"^#print axioms (Paper21\.\S+)$", source, re.M)
    if len(expected) != 38 or len(set(expected)) != 38:
        raise ValueError("expected 38 distinct Paper21 audit targets")
    actual = []
    for line in output.splitlines():
        if not line.strip():
            continue
        match = RECORD.fullmatch(line.strip())
        if not match:
            raise ValueError(f"unexpected Lean output: {line}")
        name, values = match.groups()
        axioms = {item.strip() for item in (values or "").split(",") if item.strip()}
        if not axioms <= ALLOWED:
            raise ValueError(f"{name} depends on unexpected axioms: {sorted(axioms - ALLOWED)}")
        actual.append(name)
    if actual != expected:
        raise ValueError("audit output does not match the declared target sequence")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("log", type=Path)
    args = parser.parse_args()
    try:
        validate(args.log.read_text(encoding="utf-8-sig"), AUDIT_SOURCE.read_text(encoding="utf-8"))
    except (OSError, ValueError) as error:
        parser.exit(1, f"FAIL Paper XXI v2 axiom audit: {error}\n")
    print("PASS Paper XXI v2 axiom audit (38 declarations, standard axioms only)")


if __name__ == "__main__":
    main()

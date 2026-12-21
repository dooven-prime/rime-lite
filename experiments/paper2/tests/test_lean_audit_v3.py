"""Protect the audit inventory and axiom boundary without requiring Lean in these unit tests."""

import json
from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "validation"))
from replay_v3_lean import audit_records
from validate_sources_v3 import MANIFEST, ROOT


class LeanAuditChecks(unittest.TestCase):
    def setUp(self):
        self.targets = json.loads((ROOT / MANIFEST).read_bytes())["lean"]["audit_targets"]
        self.lines = [f"'{name}' depends on axioms: [propext, Classical.choice, Quot.sound]"
                      for name in self.targets]

    def test_exact_declared_inventory_is_parsed(self):
        self.lines[0] = f"'{self.targets[0]}' does not depend on any axioms"
        records = audit_records("\n".join(self.lines), self.targets)
        self.assertEqual(len(records), 81)
        self.assertEqual(records[0]["axioms"], [])

    def test_unaccepted_axiom_is_rejected(self):
        self.lines[0] = f"'{self.targets[0]}' depends on axioms: [sorryAx]"
        with self.assertRaisesRegex(ValueError, "unexpected axiom"):
            audit_records("\n".join(self.lines), self.targets)

    def test_missing_or_duplicated_targets_are_rejected(self):
        for lines in (self.lines[:-1], self.lines + self.lines[:1]):
            with self.assertRaisesRegex(ValueError, "81 declared targets"):
                audit_records("\n".join(lines), self.targets)


if __name__ == "__main__":
    unittest.main()

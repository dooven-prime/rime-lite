"""Independent axiom audits must use resolved names and reject incomplete output."""

import json
from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "validation"))
from replay_lean import audit_requests, checked_audits
from validate_sources import MANIFEST, ROOT


class AuditChecks(unittest.TestCase):
    def test_source_local_short_names_resolve_to_namespaced_declarations(self):
        record = json.loads((ROOT / MANIFEST).read_bytes())
        imports, names = audit_requests(record)
        self.assertEqual(len(imports), 50)
        self.assertEqual(len(names), 120)
        self.assertTrue(all("." in name for name in names))
        self.assertIn("ComposableWitnessGeometry.ActualSurvivorCut.exists_terminal_survivor", names)
        self.assertIn("ComposableWitnessGeometry.FactorialLeftFactor."
                      "injective_on_witnesses_of_context_separation", names)

    def test_only_requested_standard_axioms_are_accepted(self):
        output = "'Example.result' depends on axioms: [propext, Classical.choice, Quot.sound]"
        self.assertEqual(checked_audits(output, ["Example.result"])[0]["declaration"], "Example.result")
        with self.assertRaisesRegex(ValueError, "missing, duplicated or unknown"):
            checked_audits(output, ["Example.other"])
        with self.assertRaisesRegex(ValueError, "missing, duplicated or unknown"):
            checked_audits(output + "\n" + output, ["Example.result"])
        with self.assertRaisesRegex(ValueError, "unexpected axioms"):
            checked_audits("'Example.result' depends on axioms: [sorryAx]", ["Example.result"])


if __name__ == "__main__":
    unittest.main()

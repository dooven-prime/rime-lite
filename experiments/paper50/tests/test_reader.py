"""Check that the editorial build preserves mathematical display and proof structure."""

import json
from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "validation"))
from build_reader import PACKAGE, ROOT, check_manuscript


class ReaderChecks(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.text = (ROOT / "papers/paper50/Paper L.md").read_text(encoding="utf-8")
        cls.config = json.loads((PACKAGE / "reader-profile.v1.json").read_bytes())

    def test_current_reader_preserves_math_inventory(self):
        self.assertEqual(check_manuscript(self.text, self.config), 8)

    def test_changed_formula_rejected(self):
        changed = self.text.replace(r"\beta=3s^2/8", r"\beta=3s^2/7", 1)
        with self.assertRaisesRegex(ValueError, "displayed mathematics differs"):
            check_manuscript(changed, self.config)

    def test_missing_proof_end_rejected(self):
        with self.assertRaisesRegex(ValueError, "explicit proof needs one end"):
            check_manuscript(self.text.replace(r"$\square$", "", 1), self.config)

    def test_statement_number_drift_rejected(self):
        with self.assertRaisesRegex(ValueError, "statement inventory differs"):
            check_manuscript(self.text.replace("**Theorem 2.1", "**Theorem 2.2", 1), self.config)


if __name__ == "__main__":
    unittest.main()

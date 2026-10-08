"""Regression tests for explicit relator maps, including the false 8_11 claim."""
import json
from pathlib import Path
import sys
import unittest

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "lean/gen"))
from trefoil_quotients import encoded_relator, reduction
from wirtinger_quotients import encoded, records


class TrefoilQuotientTests(unittest.TestCase):
    def test_schubert_examples_and_false_811_claim(self):
        for p, q in [(9, 1), (27, 5), (45, 19)]:
            with self.subTest(p=p, q=q):
                self.assertEqual(reduction(encoded_relator(p, q))[1], "")
        # The producer does not accept the old 8_11 assignment. Its actual
        # obstruction is proved separately in NoTrefoil811.lean.
        self.assertNotEqual(reduction(encoded_relator(27, 17))[1], "")

    def test_wirtinger_snapshot_and_every_relator(self):
        saved = json.loads((ROOT / "aj/data/trefoil_quotients.json").read_text())
        self.assertEqual(records(), saved)
        self.assertEqual([r["knot"] for r in saved["knots"]], ["8_5", "8_10", "8_19", "8_20"])
        for row in saved["knots"]:
            self.assertIn(0, row["assignment"])
            self.assertIn(1, row["assignment"])
            for relator in row["relators"]:
                with self.subTest(knot=row["knot"], relator=relator):
                    self.assertEqual(reduction(encoded(relator, row["assignment"]))[1], "")


if __name__ == "__main__":
    unittest.main()

"""Regression tests for the mathematical repairs in PLAN.md; run under Sage."""
import json
from pathlib import Path
import unittest

from sage.all import QQ, PolynomialRing

from riley import census, odd_representative, polynomial_record, riley_polynomial


class RileyTests(unittest.TestCase):
    def test_small_known_presentations(self):
        R = PolynomialRing(QQ, "u")
        u = R.gen()
        self.assertEqual(R(riley_polynomial(3, 1)), 1 - u)
        self.assertEqual(R(riley_polynomial(5, 3)), 1 + u + u**2)
        self.assertEqual(R(riley_polynomial(7, 1)), 1 - 6*u + 5*u**2 - u**3)

    def test_schubert_validation(self):
        for p, q in [(1, 1), (4, 1), (9, 3), (5, 0), (5, 5), (5, -1), (5.5, 1), (5, 1.5)]:
            with self.subTest(p=p, q=q), self.assertRaises(ValueError):
                odd_representative(p, q)
        self.assertEqual(odd_representative(27, 10), (27, 17))
        row = polynomial_record(27, 10)
        self.assertEqual(row["schubert_input"], [27, 10])
        self.assertEqual(row["schubert_odd"], [27, 17])

    def test_actual_811_polynomial_and_no_trefoil_root(self):
        f = riley_polynomial(27, 17)
        self.assertEqual(list(f), [1, 1, -3, -8, -2, 10, 12, -12, -47, -63, -49, -24, -7, -1])
        self.assertEqual(f(1), -192)
        row = polynomial_record(27, 17)
        self.assertFalse(row["trefoil_parameter_is_root"])
        self.assertEqual([x["degree"] for x in row["rational_factors"]], [3, 10])

    def test_repaired_factor_degree_claims(self):
        for p, q, degrees in [(15, 11, [3, 4]), (21, 13, [4, 6]),
                              (25, 9, [12]), (25, 7, [12]),
                              (33, 23, [6, 10]), (39, 25, [7, 12]),
                              (45, 19, [1, 5, 16]), (55, 21, [7, 20])]:
            with self.subTest(p=p, q=q):
                row = polynomial_record(p, q)
                self.assertEqual([x["degree"] for x in row["rational_factors"]], degrees)
        self.assertEqual(riley_polynomial(27, 5)(1), 0)
        self.assertEqual(riley_polynomial(45, 19)(1), 0)

    def test_original_four_polynomials_were_reducible(self):
        R = PolynomialRing(QQ, "u")
        u = R.gen()
        examples = [u**4 - 3*u**3 + 4*u**2 - 3*u + 1,
                    u**4 - 5*u**3 + 8*u**2 - 5*u + 1,
                    u**5 - 5*u**4 + 11*u**3 - 13*u**2 + 7*u - 1,
                    u**5 - 7*u**4 + 17*u**3 - 19*u**2 + 9*u - 1]
        for f in examples:
            self.assertEqual(f(1), 0)
            self.assertFalse(f.is_irreducible())

    def test_census_reproduces_snapshot_and_homology(self):
        snapshot = json.loads((Path(__file__).parent / "data/riley_census.json").read_text())
        actual = census()
        self.assertEqual(actual, snapshot)
        self.assertEqual(len(actual["two_bridge"]), 43)
        self.assertEqual(len(actual["three_bridge"]), 9)
        self.assertEqual({c: sum(r["crossings"] == c for r in actual["two_bridge"])
                          for c in [7, 8, 9]}, {7: 7, 8: 12, 9: 24})
        for row in actual["three_bridge"]:
            expected = [3, 15] if row["knot"] == "8_18" else [row["determinant"]]
            self.assertEqual(row["branched_cover_h1_invariant_factors"], expected)


if __name__ == "__main__":
    unittest.main()

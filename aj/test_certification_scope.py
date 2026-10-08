"""Prevent computational checks from being promoted to stronger theorems."""
import unittest
from unittest.mock import patch

import check_aj
import jdb
import mincert
import mincert_check as checker
import qholo


class IndependentCertificateScopeTests(unittest.TestCase):
    def check_fixture(self, selected=None):
        legacy = dict(format="mincert/1", kind="A", knot="fixture", g=2,
                      status="MINIMAL (certified at q=2)", open_orders=[], orders={})
        with patch.object(checker, "load_inputs", return_value=({}, {}, [])), \
                patch.object(checker, "check_common", return_value=({"admissible": [0, 1]}, [])), \
                patch.object(checker, "check_order", return_value="exact factor check"):
            return checker.check_certificate(legacy, verbose=False, orders_only=selected)

    def test_legacy_minimal_label_is_not_an_annihilation_proof(self):
        result = self.check_fixture()
        self.assertTrue(result["ok"])
        self.assertTrue(result["claims_minimal"])
        self.assertTrue(result["order_exclusions_complete"])
        self.assertFalse(result["annihilation_proved"])
        self.assertFalse(result["certified_minimal"])
        self.assertIn("annihilation unproved", result["status"])

    def test_partial_success_does_not_claim_complete_exclusions(self):
        result = self.check_fixture([0])
        self.assertTrue(result["ok"])
        self.assertFalse(result["order_exclusions_complete"])
        self.assertIn("incomplete", result["status"])

    def test_empty_selection_cannot_pass_vacuously(self):
        result = self.check_fixture([99])
        self.assertFalse(result["ok"])
        self.assertFalse(result["order_exclusions_complete"])

    def test_common_failure_retains_false_proof_flags(self):
        result = checker.check_certificate({"format": "bad"}, verbose=False)
        self.assertFalse(result["ok"])
        self.assertFalse(result["annihilation_proved"])
        self.assertFalse(result["certified_minimal"])


class GeneratorScopeTests(unittest.TestCase):
    def generate_fixture(self, kills):
        common = dict(seconds=0, lc_nonzero=True, tc_nonzero=True,
                      Ahat_g_kills_J_g=kills, order0={"excluded": True})
        with patch.object(jdb, "JDB") as database, \
                patch.object(qholo, "load_J", return_value=([{}], {})), \
                patch.object(mincert, "common_part", return_value=(common, [], None, [])), \
                patch.object(mincert, "log"):
            database.return_value.op.return_value = ({(1, 0, 0): 1}, {"valid": True})
            doc, _ = mincert.certify("fixture", 2, set(), eps={"horizontal": True, "admissible_orders": [0]})
            return doc

    def test_generator_reports_complete_exclusions_conditionally(self):
        result = self.generate_fixture(True)
        self.assertTrue(result["order_exclusions_complete"])
        self.assertFalse(result["annihilation_proved"])
        self.assertFalse(result["certified_minimal"])
        self.assertIn("annihilation unproved", result["status"])

    def test_failed_window_cannot_complete_exclusions(self):
        result = self.generate_fixture(False)
        self.assertFalse(result["order_exclusions_complete"])
        self.assertEqual(result["open_orders"], [0])


class PolynomialComparisonScopeTests(unittest.TestCase):
    def test_polynomial_identity_is_reported_as_a_comparison(self):
        text, form = check_aj.describe("fixture", (1, 1), check_aj.Lv - 1)
        self.assertEqual(form, "squarefree")
        self.assertIn("Polynomial comparison", text)
        self.assertNotIn("AJ holds", text)

    def test_additional_factor_remains_visible(self):
        L = check_aj.Lv
        with patch.object(check_aj, "apoly", return_value=L + 1):
            text, form = check_aj.describe("fixture", (1, 1), (L - 1) * (L + 2))
        self.assertEqual(form, "other")
        self.assertIn("NOT a factor", text)
        self.assertNotIn("AJ holds", text)


if __name__ == "__main__":
    unittest.main()

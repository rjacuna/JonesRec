"""Prevent finite-window validation from being reported as an all-index proof."""
import unittest

from minimality_status import verdict


class MinimalityStatusTests(unittest.TestCase):
    def test_complete_exclusions_still_require_annihilation(self):
        result = verdict([], [], True)
        self.assertTrue(result["order_exclusions_complete"])
        self.assertFalse(result["certified_minimal"])
        self.assertFalse(result["annihilation_proved"])
        self.assertEqual(result["status"], "CONDITIONAL (annihilation unproved)")

    def test_issues_override_complete_search(self):
        result = verdict([], ["operator fails an honest value"], True)
        self.assertEqual(result["status"], "CHECK")
        self.assertFalse(result["order_exclusions_complete"])

    def test_open_orders_remain_visible(self):
        result = verdict([3, 7], [], True)
        self.assertEqual(result["status"], "open orders {3, 7}")
        self.assertFalse(result["certified_minimal"])

    def test_disabled_factor_search_is_not_a_vacuous_certificate(self):
        result = verdict([], [], False)
        self.assertEqual(result["status"], "not tested")
        self.assertFalse(result["order_exclusions_complete"])


if __name__ == "__main__":
    unittest.main()

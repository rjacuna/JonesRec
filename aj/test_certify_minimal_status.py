"""Exercise the command's verdict path with a producer-validated candidate."""
import unittest
from unittest.mock import patch

import certify_minimal as cm


class MinimalityCommandTests(unittest.TestCase):
    def test_store_valid_flag_does_not_prove_annihilation(self):
        # Stub the mathematical search outputs; exercise the real command's
        # result assembly rather than only the pure status helper.
        metadata = {"valid": True, "info": {"certificates": {"annihilates_windows": 200}}}
        with patch.object(cm, "JDB") as database, patch.object(cm, "load_J", return_value=([{}], {})), \
                patch.object(cm, "eps_step", return_value={"admissible_orders": []}):
            database.return_value.op.return_value = ({(1, 0, 0): 1}, metadata)
            result = cm.certify("fixture", [], 1, probe=False)
        self.assertTrue(result["order_exclusions_complete"])
        self.assertFalse(result["certified_minimal"])
        self.assertFalse(result["annihilation_proved"])
        self.assertIn("annihilation unproved", result["status"])

    def test_disabling_search_does_not_certify(self):
        with patch.object(cm, "JDB") as database, patch.object(cm, "load_J", return_value=([{}], {})):
            database.return_value.op.return_value = ({(1, 0, 0): 1}, {"valid": True})
            result = cm.certify("fixture", [], 1, probe=False, factor=False, use_eps=False)
        self.assertEqual(result["status"], "not tested")
        self.assertFalse(result["certified_minimal"])
        self.assertEqual(result["open_orders"], [0])


if __name__ == "__main__":
    unittest.main()

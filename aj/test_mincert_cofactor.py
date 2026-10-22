"""Cofactor discovery no longer imports the retired minimality command."""
import sys
import tempfile
import unittest
from pathlib import Path
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
sys.path.insert(0, str(Path(__file__).resolve().parent))
import mincert
from sage.all import QQ


class CofactorTests(unittest.TestCase):
    def test_exact_discovery_and_cache(self):
        # P=(E-2)(E-3), f(n)=2^n+3^n: either simple cofactor
        # has a nonzero residual and can witness the cofactor route.
        operator = list(map(mincert.Zx, [6, -5, 1]))
        values = [QQ(2)**n + QQ(3)**n for n in range(12)]
        with tempfile.TemporaryDirectory() as directory, patch.object(mincert, 'CACHE', directory):
            cofactor, source = mincert.get_R('fixture', 2, {}, operator, values)
            self.assertIsNotNone(cofactor)
            self.assertIn('minimality.numeric', source)
            self.assertIsNotNone(mincert.left_factor(operator, cofactor, 2))
            self.assertTrue(any(mincert.seq_apply(cofactor, values, 2)))
            cached, origin = mincert.get_R('fixture', 2, {}, operator, values)
            self.assertEqual(cached, cofactor)
            self.assertTrue(origin.startswith('cache'))


if __name__ == '__main__':
    unittest.main()

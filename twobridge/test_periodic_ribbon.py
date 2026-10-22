"""Admission regressions; universal soundness is PeriodicRibbon.lean."""
import unittest
from fractions import Fraction as F
from slide_admission import periodic_input


class PeriodicRibbonTests(unittest.TestCase):
    def test_small_disk(self):
        c = periodic_input([(0,0),(1,0),(1,1),(0,1)])
        self.assertEqual((c['lower'],c['upper'],c['count']),('0','1',2))
        self.assertTrue(c['checked'])

    def test_wrapped_embedded_disk(self):
        # Height > one period is allowed when the whole translates separate.
        c = periodic_input([(0,0),(F(1,4),0),(F(5,4),7),(1,7)])
        self.assertEqual(c['count'],3)

    def test_overlapping_translate(self):
        with self.assertRaisesRegex(ValueError,'periodic boundary contact'):
            periodic_input([(0,0),(1,0),(1,7),(0,7)])

    def test_tangent_translate(self):
        with self.assertRaisesRegex(ValueError,'periodic boundary contact'):
            periodic_input([(0,0),(1,0),(1,6),(0,6)])


if __name__ == '__main__':
    unittest.main()

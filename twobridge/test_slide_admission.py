"""Admission predicate regressions; the universal argument is in Lean."""
import unittest
from fractions import Fraction as F
from slide_admission import chain_check, neighborhood_input


class AdmissionTest(unittest.TestCase):
    def setUp(self):
        self.core = [(F(1), F(0)), (F(2), F(0))]
        self.boundary = [(F(0), F(-1)), (F(3), F(-1)),
                         (F(3), F(1)), (F(0), F(1))]

    def test_valid_and_reversed_boundary(self):
        for boundary in (self.boundary, self.boundary[::-1]):
            self.assertTrue(neighborhood_input(self.core, boundary, [(F(4), F(0))])['checked'])

    def test_overlapping_adjacent_edges(self):
        self.assertFalse(chain_check([(0,0), (2,0), (1,0)], False))

    def test_crossing_boundary(self):
        self.assertFalse(chain_check([(0,0), (2,2), (0,2), (2,0)], True))

    def test_core_crossing_boundary(self):
        with self.assertRaisesRegex(ValueError, 'admission'):
            neighborhood_input([(1,0), (4,0)], self.boundary)

    def test_exterior_core(self):
        with self.assertRaisesRegex(ValueError, 'admission'):
            neighborhood_input([(4,0), (5,0)], self.boundary)

    def test_interior_protected_point(self):
        with self.assertRaisesRegex(ValueError, 'protected'):
            neighborhood_input(self.core, self.boundary, [(F(1), F(1,2))])


if __name__ == '__main__':
    unittest.main()

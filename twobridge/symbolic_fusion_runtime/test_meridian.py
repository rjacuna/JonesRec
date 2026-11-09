"""Full-twist insertion agrees with the original two-crossing evaluator."""
import unittest
from unittest.mock import patch
import generic as G
from meridian import full_twist


class MeridianTests(unittest.TestCase):
    def frontier(self, events):
        colors=(G.aa,G.aa);states={(G.bb+G.bb,):G.F(1)}
        for e in events:colors,states=G.serial_step(colors,states,e)
        return colors,states

    def test_all_positions_and_both_signs_match_crossing_composition(self):
        for events,positions in [([['cup',1]],(1,2,3)),([['cup',1],['cup',2]],(2,3,4))]:
            colors,states=self.frontier(events)
            for position in positions:
                for sign in (-1,1):
                    with self.subTest(position=position,sign=sign,colors=colors):
                        c,v=G.serial_step(colors,states,['crossing',position,sign])
                        expected=G.serial_step(c,v,['crossing',position,sign])
                        with patch.object(G,'serial_step',side_effect=AssertionError('replayed crossing')):
                            actual=full_twist(colors,states,position,sign)
                        self.assertEqual(actual,expected)

    def test_inverse_and_wrong_sign_control(self):
        colors,states=self.frontier([['cup',1]])
        plus=full_twist(colors,states,3,1)
        minus=full_twist(colors,states,3,-1)
        self.assertNotEqual(plus,minus)
        self.assertEqual(full_twist(*plus,3,-1),(colors,states))

    def test_invalid_crossing_data_rejected(self):
        colors,states=self.frontier([['cup',1]])
        for position,sign in ((0,1),(4,1),(2,0),(True,1)):
            with self.assertRaises(ValueError):full_twist(colors,states,position,sign)


if __name__=='__main__':unittest.main()

"""Small topology checks; no knot evaluation or baseline rerun."""
import unittest
from action import InsertionAction,close

ONE={(0,0,0,0):1}

class GluingTests(unittest.TestCase):
    def test_identity_annulus(self):
        # Two straight radial strands, with an arbitrary inner pairing.
        annulus={((-16,-8,0,0),(-12,-4,0,0)):ONE}
        action=InsertionAction(annulus,2)
        state=((-8,-4,1,0),)
        self.assertEqual(action.apply({state:ONE}),{state:ONE})
        self.assertEqual(action.apply({state:ONE}),{state:ONE})
        self.assertEqual(action.transitions,1)

    def test_essential_loop_closure(self):
        inner={((-8,-4,1,0),):ONE}
        outer={((-8,-4,0,0),):ONE}
        self.assertEqual(close(inner,outer,2),{(0,1,0,0):1})

    def test_contractible_loop_closure(self):
        inner={((-8,-4,0,0),):ONE}
        self.assertEqual(close(inner,inner,2),{(2,0,0,0):-1,(-2,0,0,0):-1})

if __name__=='__main__':unittest.main()

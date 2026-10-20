"""Cross-check cap-first insertion against the earlier expanded operator."""
import unittest
from capped_action import A,C,CappedAction

class CappedTests(unittest.TestCase):
    def test_four_outer_basis_states(self):
        parts,n,proof=A.split(0)
        capped=CappedAction(parts['annulus'],n)
        expanded=C.ObservableAction(C.read('U_annulus.json'),n)
        for state in C.read('U_outer.json'):
            self.assertEqual(capped.image(state),expanded.image(state))

if __name__=='__main__':unittest.main()

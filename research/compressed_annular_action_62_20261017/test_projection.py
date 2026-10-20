"""Small streamed-Gram equivalence check, not a baseline knot benchmark."""
import json,sys,unittest
from pathlib import Path
HERE=Path(__file__).resolve().parent;ROOT=HERE.parent
sys.path.insert(0,str(ROOT/'compressed_annular_action_61_20261017'))
from projection import projection
from capped_action import C

class ProjectionTests(unittest.TestCase):
    def test_streamed_matches_materialized(self):
        data=json.loads((ROOT/'compressed_annular_action_52_20261017/observable_basis.json').read_text())
        basis=[dict(list(C.decode(row).items())[:3]) for row in data[:3]]
        inners={side:dict(list(C.read(side+'_inner.json').items())[:4]) for side in ('U','V')}
        got,_=projection(basis,inners,8);expected,_=C.projection(basis,inners)
        self.assertEqual(got,expected)

if __name__=='__main__':unittest.main()

import unittest
from packed_projection import A,C,pack,PackedAction,GroupedProjection,K,ROOT
import json
class ExactTests(unittest.TestCase):
 def test_projection(self):
  outer=dict(list(C.read('U_outer.json').items())[:12]);inners={s:dict(list(C.read(s+'_inner.json').items())[:4]) for s in ('U','V')}
  got=GroupedProjection(inners,8).apply({k:pack(p) for k,p in outer.items()})
  expected,_=C.projection([outer],inners)
  self.assertEqual(got,{s:rows[0] for s,rows in expected.items()})
 def test_action(self):
  data=json.loads((ROOT/'research/symbolic_annular_action_52_20261017/measured/U_geometry.json').read_text())
  edges={(v,h):((u,j),(a,b)) for v,h,u,j,a,b in data['parts']['annulus']}
  outer=C.read('U_outer.json');got=PackedAction(edges,8).apply({k:pack(p) for k,p in outer.items()})
  expected=C.ObservableAction(C.read('U_annulus.json'),8).apply(outer)
  self.assertEqual({k:K.unpack(p) for k,p in got.items()},expected)
if __name__=='__main__':unittest.main()

"""Regress multi-batch source completeness and exact parallel checkpoint restore."""
import os,tempfile,unittest
from unittest.mock import patch
import generic as G
from generic import F,P,L,aa,bb
import checkpoints as C
from kernels import EventPool

class BoundedTests(unittest.TestCase):
 def setUp(self):C.STOP=False;C.REQUEST=False
 def test_many_source_batches_preserve_all_input_rows(self):
  pool=EventPool(2,1,'ordinary',1,'source',None,'native','all')
  colors=(aa,aa);states={(bb+bb,):F(1)}
  try:
   with patch.dict(os.environ,{'FUSION_SOURCE_BATCH_ROWS':'1'}):
    for event in [['cup',1],['cup',2],['cup',3],['crossing',2,1],['crossing',4,-1]]:
     expected=G.serial_step(colors,states,event)
     colors,states=pool.step(colors,states,event)
     self.assertEqual((colors,states),expected)
  finally:pool.close()
 def test_parallel_restore_preserves_exact_polynomial_pairs(self):
  with tempfile.TemporaryDirectory() as tmp:
   store=C.Store(tmp,{},chunk_rows=2);a,u,v=map(F,P.gens());q=(a+u)/(v+a)
   states={(L(0,0,i),):q if i%2 else q+1 for i in range(12)}
   try:
    store.save('half',{'states':states,'index':3,'complete':False})
    with patch.dict(os.environ,{'FUSION_RESTORE_WORKERS':'2'}):self.assertEqual(store.load('half')['states'],states)
   finally:store.close()
if __name__=='__main__':unittest.main()

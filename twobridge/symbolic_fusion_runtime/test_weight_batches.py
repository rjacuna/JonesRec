import unittest
from unittest.mock import patch
from types import SimpleNamespace
import weight_batches as W
import checkpoints as CP
from generic import F,L
from fusion_admission import GIB

class Tests(unittest.TestCase):
 def setUp(self):CP.STOP=False;CP.REQUEST=False
 def test_singleton_block_uses_leaf_color(self):
  colors=(L(0,0,1),L(0,0,2),L(0,0,1))
  state=(L(0,0,1),L(0,0,0))
  payload=(tuple(tuple(c) for c in colors),1,1,[(tuple(tuple(c) for c in state),F(2),F(3))])
  with patch('run.fused_norm',return_value=F(1)):
   self.assertEqual(W.task(payload),{tuple(colors[1]):F(6)})
 def fake(self,fail_at=None):
  class Executor:
   def submit(self,fn,payload):return payload
  count=[0]
  def work(payload):return {L():sum(a*b for s,a,b in payload[3])}
  def wait(payload):
   count[0]+=1
   if fail_at==count[0]:raise RuntimeError('injected worker failure')
   return work(payload)
  return SimpleNamespace(workers=2,reserve=2*GIB,pool=Executor(),wait_future=wait),work
 def run_case(self,start=0,weights=None,fail_at=None,available=12*GIB):
  pool,work=self.fake(fail_at);items=[((L(0,0,i),),F(i+1)) for i in range(100)]
  right={s:F(2) for s,v in items if s[0][2]%3};saved=[]
  def checkpoint(index,values,force=False):saved.append((index,dict(values),force))
  with patch.object(W,'memory_snapshot',return_value={'available_bytes':available}),patch.object(W,'task',side_effect=work):
   try:out=W.accumulate(pool,items,right,(),1,2,start,{} if weights is None else weights,checkpoint,lambda **kw:None)
   except RuntimeError:return saved,items,right
  expected=sum(v*right[s] for s,v in items if s in right)
  self.assertEqual(out[L()],expected);self.assertEqual(saved[-1][0],100)
  return saved,items,right
 def test_parallel_exact(self):self.run_case()
 def test_serial_headroom_fallback(self):self.run_case(available=3*GIB)
 def test_failed_batch_recovery(self):
  saved,_,_=self.run_case(fail_at=2)
  self.assertEqual(saved[-1][0],32);self.assertTrue(saved[-1][2])
  self.run_case(start=saved[-1][0],weights=saved[-1][1])
 def test_byte_bound(self):
  items=[((L(0,0,i),),F(i+1)) for i in range(100)]
  with patch.object(W,'MAX_PAYLOAD',200):
   batches=list(W.payloads(items,dict(items),(),1,2,0))
  self.assertEqual(batches[0][0],0);self.assertEqual(batches[-1][1],100)
  self.assertTrue(all(size<=200 or hi-lo==1 for lo,hi,payload,size in batches))

if __name__=='__main__':unittest.main()

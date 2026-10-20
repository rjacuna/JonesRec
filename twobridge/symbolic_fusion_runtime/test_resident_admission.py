import unittest,pickle,tempfile
from pathlib import Path
from resident_admission import ResidentAdmission,GIB

class ResidentAdmissionTests(unittest.TestCase):
 def test_reclaimable_shuffle_cache_is_not_actor_heap(self):
  from resources import cgroup_headroom
  self.assertEqual(cgroup_headroom(232*GIB,230*GIB,50*GIB),52*GIB)
  self.assertEqual(cgroup_headroom(232*GIB,230*GIB),2*GIB)
  self.assertEqual(cgroup_headroom(232*GIB,220*GIB,-10*GIB),12*GIB)
 def test_initial_fills_safe_core_capacity(self):
  p=ResidentAdmission(32,8*GIB).update(200*GIB,232*GIB,1)
  self.assertEqual(p.limit,32)
 def test_backoff_growth_requires_new_completion_and_cooldown(self):
  original=ResidentAdmission(8,2*GIB,estimate=GIB)
  p=original.update(200*GIB,232*GIB,1).update(35*GIB,232*GIB,2)
  self.assertEqual(p.limit,4);self.assertEqual(original.limit,0)
  self.assertEqual(p.update(200*GIB,232*GIB,100).limit,4)
  self.assertEqual(p.finished(None).update(200*GIB,232*GIB,100).limit,4)
  p=p.finished('completed-task')
  self.assertEqual(p.update(200*GIB,232*GIB,3).limit,4)
  p=p.update(200*GIB,232*GIB,20);self.assertEqual(p.limit,5)
  self.assertEqual(p.finished('completed-task').update(200*GIB,232*GIB,100).limit,5)
 def test_forecast_backs_off_before_soft_limit(self):
  p=ResidentAdmission(8,2*GIB).update(72*GIB,232*GIB,1)
  self.assertEqual(p.limit,8)
  p=p.update(60*GIB,232*GIB,2);self.assertEqual(p.limit,4)
 def test_solo_keeps_room_above_multiworker_threshold(self):
  p=ResidentAdmission(8,2*GIB,limit=1).update(12*GIB,232*GIB,1)
  self.assertEqual(p.limit,1);self.assertTrue(p.may_dispatch(12*GIB,0))
 def test_budget_bounds_and_no_idle_retry_loop(self):
  p=ResidentAdmission(8,2*GIB,estimate=GIB).update(4*GIB,24*GIB,1)
  self.assertFalse(p.may_dispatch(2*GIB,0))
  self.assertFalse(p.may_dispatch(100*GIB,p.limit))
 def test_streamed_peer_frames_and_truncation(self):
  from resident import read_peers
  from generic import F,L
  with tempfile.TemporaryDirectory() as tmp:
   path=Path(tmp)/'0-0.bin'
   with path.open('wb') as stream:
    pickle.dump([(((0,0,1),),F(2))],stream);pickle.dump([(((0,0,1),),F(3))],stream)
   self.assertEqual(read_peers(Path(tmp),0,1)[0],{(L(0,0,1),):F(5)})
   path.write_bytes(path.read_bytes()[:-3])
   with self.assertRaises((EOFError,pickle.UnpicklingError)):read_peers(Path(tmp),0,1)
if __name__=='__main__':unittest.main()

import unittest
from unittest.mock import patch
from types import SimpleNamespace
from fusion_admission import FusionAdmission,GIB

class AdmissionTests(unittest.TestCase):
    def test_two_at_four_gib_and_hysteresis(self):
        p=FusionAdmission(4,2*GIB)
        self.assertEqual(p.update(4*GIB),2)
        self.assertEqual(p.update(int(3.2*GIB)),2)
        self.assertEqual(p.update(int(2.1*GIB)),1)
        self.assertEqual(p.update(3*GIB),1)
        self.assertEqual(p.update(4*GIB),2)
        self.assertEqual(p.update(6*GIB),4)
    def test_emergency_reserve_stops_before_dispatch(self):
        import native_transport as N
        import checkpoints as CP
        CP.STOP=False;CP.REQUEST=False
        pool=SimpleNamespace(workers=2,reserve=2*GIB)
        try:
            with patch.object(N,'memory_snapshot',return_value={'available_bytes':GIB}),patch.object(N,'recouple_task',side_effect=AssertionError('must not dispatch')):
                with self.assertRaises(SystemExit):list(N.adaptive_groups(pool,[0]))
            self.assertTrue(CP.STOP);self.assertTrue(CP.REQUEST)
        finally:CP.STOP=False;CP.REQUEST=False

    def test_bounds(self):
        p=FusionAdmission(2,2*GIB)
        self.assertEqual(p.update(0),1)
        self.assertEqual(p.update(100*GIB),2)
        with self.assertRaises(ValueError):FusionAdmission(0,0)
    def test_bounded_ordered_dispatch_and_drain(self):
        import native_transport as N
        class Executor:
            active=0;peak=0
            def submit(self,fn,job):
                self.active+=1;self.peak=max(self.peak,self.active)
                return fn(job)
        executor=Executor();samples=iter([4,2.1,6,6,6,6,6,6,6,6])
        def wait(future):executor.active-=1;return future
        pool=SimpleNamespace(workers=4,reserve=2*GIB,pool=executor,wait_future=wait)
        with patch.object(N,'memory_snapshot',side_effect=lambda:{'available_bytes':int(next(samples,6)*GIB)}),patch.object(N,'recouple_task',side_effect=lambda job:(job,[],0)):
            result=list(N.adaptive_groups(pool,range(9)))
        self.assertEqual([r[0] for r in result],list(range(9)))
        self.assertEqual(executor.active,0);self.assertLessEqual(executor.peak,4)

if __name__=='__main__':unittest.main()

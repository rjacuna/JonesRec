import unittest
from column_policy import ColumnAdmission,memory_thresholds

class ColumnPolicyTests(unittest.TestCase):
    def test_initial_fills_available_cores_across_both_slopes(self):
        jobs=[f'{s}:{i}' for s in ('U','V') for i in range(14)]
        self.assertEqual(ColumnAdmission().initial(jobs,32),tuple(jobs))
        self.assertEqual(len(ColumnAdmission().initial(jobs,4)),4)

    def test_pressure_stop_waits_for_distinct_completion(self):
        original=ColumnAdmission().column_completed('U:0')
        state=original.pressure_stopped('V:0')
        self.assertTrue(original.may_start('V:0'))
        self.assertFalse(state.may_start('V:0'))
        self.assertFalse(state.column_completed('U:0').may_start('V:0'))
        self.assertTrue(state.column_completed('U:1').may_start('V:0'))
        self.assertTrue(state.may_start('U:2'))

    def test_second_pressure_stop_needs_another_completion(self):
        state=ColumnAdmission().pressure_stopped('V:0').column_completed('U:0')
        state=state.pressure_stopped('V:0')
        self.assertFalse(state.may_start('V:0'))
        self.assertTrue(state.column_completed('U:1').may_start('V:0'))
        self.assertEqual(ColumnAdmission.from_dict(state.as_dict()),state)

    def test_last_worker_uses_container_capacity_with_reserve(self):
        g=2**30
        self.assertEqual(memory_thresholds(1),(224*g,228*g))
        self.assertEqual(memory_thresholds(28),(190*g,214*g))
        soft,hard=memory_thresholds(1,24*g)
        self.assertTrue(0<soft<hard<24*g)

    def test_large_machine_thresholds_scale(self):
        g=2**30
        soft,hard=memory_thresholds(2,700*g)
        self.assertGreater(soft,500*g)
        self.assertGreater(hard,600*g)
        self.assertLess(soft,hard)
        self.assertLess(hard,700*g)

if __name__=='__main__':unittest.main()

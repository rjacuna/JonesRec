import unittest
from supervise import must_stop

class PressurePolicy(unittest.TestCase):
    def test_warning_is_allowed(self):
        self.assertFalse(must_stop({'macos_pressure':'warning','pressured':True},8*1024**3))
    def test_critical_stops(self):
        self.assertTrue(must_stop({'macos_pressure':'critical','pressured':True},8*1024**3))
    def test_normal_is_allowed(self):
        self.assertFalse(must_stop({'macos_pressure':'normal','pressured':False},8*1024**3))
    def test_disk_stop_is_independent(self):
        self.assertTrue(must_stop({'macos_pressure':'normal'},3*1024**3))
        self.assertFalse(must_stop({'macos_pressure':'normal'},4*1024**3))

if __name__=='__main__':unittest.main()

"""Public dispatch regression tests; no diagram calculations on import."""
import unittest
from unittest.mock import patch
import enhanced_certification as E
import fusion_certification as F

class Defaults(unittest.TestCase):
 def test_fusion_default(self):
  with patch.object(F,'run',return_value='fusion') as call:
   self.assertEqual(E.run('5_2','unused'),'fusion')
   call.assert_called_once_with('5_2','unused','A',False,2)
 def test_packed_option_preserved(self):
  with patch.object(E,'run_packed',return_value='packed') as call:
   self.assertEqual(E.run('5_2','unused',backend='packed'),'packed')
   call.assert_called_once_with('5_2','unused','A',False)
 def test_central_fusion_option_preserved(self):
  with patch.object(F,'run',return_value='central') as call:
   self.assertEqual(E.run('5_2','unused',backend='fusion-central'),'central')
   call.assert_called_once_with('5_2','unused','A',False,2,uv_backend='central')
 def test_unknown_rejected(self):
  with self.assertRaises(ValueError):E.run('5_2','unused',backend='missing')

if __name__=='__main__':unittest.main()

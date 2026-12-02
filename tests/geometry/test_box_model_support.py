"""Named-knot box views report unsupported knot types before construction."""
from pathlib import Path
import tempfile
import unittest
from unittest.mock import patch

from jonesrec import Knot
from jonesrec.peripheral_diagram import PeripheralDiagram


class BoxModelSupportTests(unittest.TestCase):
    def test_non_two_bridge_views_stop_before_geometry_construction(self):
        with tempfile.TemporaryDirectory() as directory:
            database=Path(directory)/'operators.sqlite'
            k=Knot('8_19',operator_db=database)
            with patch('jonesrec._backend.call',return_value={'two_bridge':False}) as worker:
                operations=[k.plot3D,k.box_net,k.plot_diagrams,k.plot_diagram,k.box_nets,
                            PeripheralDiagram(k,'U',0).plot3D,
                            PeripheralDiagram(k,'V',0).box_net]
                for operation in operations:
                    with self.assertRaises(NotImplementedError) as error:
                        operation()
                    self.assertEqual(str(error.exception),
                        f'8_19 is not a two-bridge knot. {operation.__name__}() is not implemented for this knot.')
                self.assertEqual(worker.call_count,1)
                self.assertEqual(worker.call_args.args[0],'two_bridge_status')
            with patch('jonesrec._backend.call',side_effect=AssertionError('use saved recognition')):
                self.assertFalse(Knot('8_19',operator_db=database).is_two_bridge())

    def test_explicit_two_bridge_needs_no_recognizer(self):
        with patch('jonesrec._backend.call',side_effect=AssertionError('already explicit')):
            self.assertTrue(Knot.two_bridge(5,3).is_two_bridge())

    def test_real_named_knot_recognition_including_torus_fallback(self):
        with tempfile.TemporaryDirectory() as directory:
            database=Path(directory)/'operators.sqlite'
            self.assertTrue(Knot('4_1',operator_db=database).is_two_bridge())
            self.assertTrue(Knot('3_1',operator_db=database).is_two_bridge())
            self.assertFalse(Knot('8_19',operator_db=database).is_two_bridge())


if __name__=='__main__':unittest.main()

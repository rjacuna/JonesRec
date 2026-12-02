"""Exact end-to-end checks of the public §2.4 option; run with sage -python."""
import json
from pathlib import Path
import tempfile
import unittest

from jonesrec import Knot
from jonesrec._algebra import matrix
from jonesrec._receipts import DEFAULTS


class Section24PipelineTests(unittest.TestCase):
    def check_knot(self,name):
        with tempfile.TemporaryDirectory() as directory:
            workspace = Path(directory)
            knot = Knot(name,workspace=workspace,database=workspace/'absent.sqlite',operator_db=workspace/'operators.sqlite')
            opts = dict(construction='section24',workers=1)
            reference = json.loads((Path(__file__).resolve().parents[1]/DEFAULTS[name]).read_text())
            for side in ('U','V'):
                self.assertEqual(getattr(knot,side)(**opts),
                                 matrix(reference['matrix_source'][side]).transpose())
            self.assertEqual(knot.peripheral_matrix(**opts),matrix(reference['forward_action'],peripheral=True))
            actual = knot.peripheral_operator().coefficients()
            self.assertEqual(knot.peripheral_matrix(), knot.peripheral_matrix(**opts))
            expected = knot.peripheral_operator(construction='legacy').coefficients()
            self.assertEqual([x/actual[-1] for x in actual],[x/expected[-1] for x in expected])
            result, = workspace.glob('fusion/runs/*/results/result.json')
            receipt = json.loads(result.read_text())
            self.assertEqual(receipt['execution']['insertion_method'],'separate')
            self.assertEqual(receipt['slide_evaluation']['method'],'base-closure-channel-weights')
            design = json.loads((result.parents[1]/'design.json').read_text())
            for side, key in [('left','left'),('right','right'),('U','longitude')]:
                source = design['designs'][side]['diagram']['source_diagram']
                self.assertTrue(source['block_loop_certificate']['certified'])
                self.assertEqual(len(source['instructions'])-1,design['projection_search'][key]['initial_letters'])

    def test_trefoil(self): self.check_knot('3_1')
    def test_figure_eight(self): self.check_knot('4_1')
    def test_cinquefoil(self): self.check_knot('5_1')
    def test_five_two(self): self.check_knot('5_2')

"""Per-render colors are consistent across views and do not alter geometry."""
import json
import tempfile
import unittest
from pathlib import Path
from unittest.mock import patch
from jonesrec.visualization._colors import resolve_colors
from jonesrec.visualization.box._box_interactive import BoxModel
from jonesrec.visualization.box._box_diagrams import BoxDiagrams
from jonesrec.visualization.box._box_net import PaperNet
from jonesrec import ConnectivityDiagram

class DiagramColorTests(unittest.TestCase):
    def test_palette_validation_and_isolation(self):
        a=resolve_colors({'longitude':'red','gamma':'#CC79A7','puncture':'black'})
        self.assertEqual(a['U'],'#ff0000');self.assertEqual(a['basis'],'#cc79a7')
        self.assertEqual(resolve_colors()['U'],'#0072b2')
        self.assertEqual(resolve_colors()['V'],'#009e73')
        self.assertEqual(resolve_colors()['puncture'],'#000000')
        with self.assertRaises(ValueError):resolve_colors({'misspelled':'red'})
        with self.assertRaises(ValueError):resolve_colors({'gamma':(1,0,0,.2)})

    def test_empty_planar_and_named_color_do_not_change_source(self):
        source={'edges':[],'order':[],'loops':[[1,0]],'loop_roles':['U'],'factor':[]}
        d=ConnectivityDiagram(source)
        fig=d.plot(colors={'longitude':'darkorange'})
        self.assertTrue(fig.jonesrec_rendering['passed'])
        self.assertEqual(fig.jonesrec_rendering['colors']['U'],'#ff8c00')
        self.assertEqual(source,d.spec)

    def test_derived_views_keep_colors(self):
        data={'curves':{},'basis':[],'knot':'example'}
        colors={'longitude':'red','gamma':'purple'}
        d=BoxDiagrams(data,colors=colors)
        self.assertEqual(d.panel('U').colors,d.colors)
        self.assertEqual(d.interactive('U').colors,d.colors)
        self.assertEqual(d.data,data)

    def test_planar_crossings_have_pixel_checks(self):
        from tests.geometry.test_connectivity_diagrams import trefoil_spec
        diagram=ConnectivityDiagram(trefoil_spec())
        original=diagram.spec
        fig=diagram.plot(figsize=(2,2),dpi=150,min_clearance=3,colors={'knot':'#333333'})
        report=fig.jonesrec_rendering
        self.assertEqual(report['crossings_checked'],3)
        self.assertTrue(report['passed'])
        self.assertGreaterEqual(report['grid_spacing_px'],3)
        self.assertEqual(diagram.spec,original)
        for row in report['crossings']:
            self.assertEqual(row['underpass_white'],[255,255])

    def test_invalid_render_resolution_is_rejected(self):
        diagram=ConnectivityDiagram({'edges':[],'order':[],'loops':[]})
        with self.assertRaises(ValueError):diagram.plot(dpi=0)
        with self.assertRaises(ValueError):diagram.plot(min_clearance=-1)

    def test_linewidth_control_and_reference_multiplier(self):
        from tests.geometry.test_connectivity_diagrams import trefoil_spec
        source=trefoil_spec()
        source['component_roles']=[[v,h,'U'] for v,h,*_ in source['edges']]
        colored=ConnectivityDiagram(source).plot(linewidth=1.3,reference_width=2)
        self.assertAlmostEqual(colored.axes[0].collections[0].get_linewidths()[0],1.3)
        source['component_roles']=[[v,h,'plat'] for v,h,*_ in source['edges']]
        reference=ConnectivityDiagram(source).plot(linewidth=1.3,reference_width=2)
        self.assertAlmostEqual(reference.axes[0].collections[0].get_linewidths()[0],2.6)
        self.assertTrue(colored.jonesrec_rendering['passed'])
        self.assertTrue(reference.jonesrec_rendering['passed'])
        for value in (0,-1,float('nan')):
            with self.assertRaises(ValueError):ConnectivityDiagram(source).plot(linewidth=value)

    def test_html_replacement_does_not_cascade(self):
        # A custom color can equal another former default. It must survive.
        data={'knot':'example'}
        model=BoxModel(data,colors={'longitude':'#7440ac','longitude_plus_meridian':'#c75b12'})
        with tempfile.TemporaryDirectory() as folder:
            library=Path(folder)/'three.js';library.write_text('// library')
            with patch('sage.features.threejs.Threejs') as cls,patch.object(model,'_geometry',return_value={}):
                cls.return_value.absolute_filename.return_value=str(library)
                html=model.html()
        self.assertIn('source.display.U,0x7440ac',html)
        self.assertIn('source.display.V,0xc75b12',html)
        self.assertNotIn('__JR_',html)

if __name__=='__main__':unittest.main()

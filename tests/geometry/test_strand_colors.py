"""Source strand markings survive projection, layout, overpasses and export."""
from copy import deepcopy
from fractions import Fraction
from pathlib import Path
import tempfile
import unittest

from jonesrec import Knot, ConnectivityDiagram
from jonesrec._worker import setup, peripheral_connectivity


class StrandColorTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        setup()
        cls.knot=Knot.two_bridge(5,1)
        cls.data=cls.knot.plot_diagrams(style='production').data
        cls.spec=peripheral_connectivity({'geometry':cls.data,'side':'V'})

    def test_source_is_one_positive_meridian_on_common_longitude(self):
        from le_geometry import linking
        data=self.data
        core=[tuple(map(Fraction,p)) for p in data['curves']['plat']]
        for side,slope in [('U',0),('V',1)]:
            points=[tuple(map(Fraction,p)) for p in data['curves'][side]]
            self.assertEqual(linking(core,points),slope)
        u,v=(data['curves'][s] for s in ('U','V'))
        self.assertEqual(v[:len(u)],u)
        self.assertEqual(data['segment_roles']['V'].count('meridian'),4)
        self.assertEqual(data['segment_roles']['U'],['U']*len(u))

    def test_colors_do_not_change_the_compiled_mathematical_graph(self):
        plain=deepcopy(self.data);plain.pop('segment_roles')
        uncolored=peripheral_connectivity({'geometry':plain,'side':'V'})
        for field in ('edges','loops','factor','order','component_roles'):
            self.assertEqual(self.spec[field],uncolored[field])
        for v,h,runs in self.spec['strand_coloring']['arcs']:
            # The over/under ports came from a single 3D segment at each crossing.
            opposite=next(r for a,b,r in self.spec['strand_coloring']['arcs'] if a==v and b==(h+2)%4)
            self.assertEqual(runs[0][1],opposite[0][1])

    def test_3d_box_uses_the_same_source_segments(self):
        from jonesrec.visualization.box._box_interactive import BoxModel
        model=BoxModel(self.data,colors={'longitude':'blue','meridian':'magenta'})
        geometry=model._geometry()
        self.assertEqual(geometry['display']['V'][:-1],geometry['curves']['V'])
        self.assertEqual(geometry['displayColors']['V'].count(0xff00ff),4)
        self.assertEqual(len(geometry['displayColors']['V']),len(self.data['curves']['V']))

    def test_native_renderer_uses_over_strand_color_and_roundtrips(self):
        from matplotlib.colors import to_hex
        diagram=ConnectivityDiagram(self.spec)
        fig=diagram.plot(figsize=(7,7),dpi=400,linewidth=.8,min_clearance=2,
                         colors={'longitude':'blue','meridian':'magenta'})
        self.assertTrue(fig.jonesrec_rendering['passed'])
        layout=diagram.layout()
        expected=[{'U':'#0000ff','meridian':'#ff00ff'}[layout['crossing_roles'][label]['over']]
                  for under,over,virtual,label in layout['crossings']]
        self.assertEqual([to_hex(c) for c in fig.axes[0].collections[-1].get_colors()],expected)
        self.assertIn('#ff00ff',expected)
        self.assertTrue(any(r['under']!=r['over'] for r in layout['crossing_roles'].values()))
        with tempfile.TemporaryDirectory() as folder:
            path=diagram.export(Path(folder)/'colored.json')
            self.assertEqual(ConnectivityDiagram.from_file(path).spec,self.spec)
        fig.clear()

    def test_tangle_simplification_retains_marked_arcs(self):
        diagram=ConnectivityDiagram(self.spec)
        reduced=diagram.enhance(method='tangle',max_states=1,max_extra_crossings=0,pickup=False,timeout=60)
        self.assertLess(len(reduced.spec['order']),len(self.spec['order']))
        self.assertIn('meridian',{r for v,h,runs in reduced.spec['strand_coloring']['arcs'] for w,r in runs})
        self.assertTrue(reduced.layout()['colored_segments'])
        fixed=reduced.enhancement_details['strand_coloring']['fixed_crossings']
        self.assertTrue(fixed)
        self.assertTrue(set(fixed)<=set(reduced.spec['order']))

    def test_old_comparison_option_is_retired(self):
        with self.assertRaisesRegex(NotImplementedError,'retired'):
            self.knot.longitude_plus_meridian(0).plot(highlight_meridian=True)


if __name__=='__main__':unittest.main()

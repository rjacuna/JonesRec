"""Production-coordinate binding, crossing depth and notebook rendering."""
import copy
from fractions import Fraction as F
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest
from unittest.mock import patch
from xml.etree import ElementTree

from jonesrec import Knot
from jonesrec import _backend
from jonesrec.visualization.planar._diagrams import PLDiagrams,projection
from jonesrec.visualization.box._box_diagrams import BoxDiagrams,face


class PLDiagramTests(unittest.TestCase):
    def test_four_one_patch_shows_the_extra_turn_without_changing_geometry(self):
        gallery=Knot('4_1').plot_diagrams(style="production")
        original=gallery.data
        counts={}
        for side in ('U','V'):
            patch=original['patches'][side]
            curves=gallery._patch_curves(side)
            radius=F(patch['radius']);bottom=F(patch['points'][0][2]);top=F(patch['points'][-1][2])
            # This inverse is an exact, orientation-preserving affine map.
            restored=[(1+radius*x,1-radius*depth,bottom+(top-bottom)*height)
                      for x,height,depth in curves[0]['points']]
            self.assertEqual(restored,[tuple(map(F,p)) for p in patch['points']])
            edges,crossings,_=projection(curves,camera=(F(2,5),F(1,10)))
            counts[side]=len(crossings)
            if side=='V':
                # One full turn passes both in front of and behind the strand.
                self.assertEqual({edges[c[-1]]['curve'] for c in crossings},{0,1})
            self.assertIn('meridional closing segment',gallery.panel(side,view='patch').svg())
        self.assertEqual(counts,{'U':0,'V':2})
        self.assertEqual(gallery.data,original)
        comparison=gallery.patches().svg()
        self.assertIn('U · meridional closing segment A',comparison)
        self.assertIn('V · meridional closing segment A',comparison)

    def test_crossing_gap_is_on_the_lower_edge(self):
        curves=[{'points':[(F(-5),F(-5),F(1)),(F(5),F(5),F(1))],
                 'closed':False,'color':'red'},
                {'points':[(F(-5),F(5),F(0)),(F(5),F(-5),F(0))],
                 'closed':False,'color':'blue'}]
        original=copy.deepcopy(curves)
        edges,crossings,_=projection(curves)
        self.assertEqual(curves,original)
        self.assertEqual(len(crossings),1)
        self.assertEqual(edges[crossings[0][-1]]['color'],'blue')
        curves[0]['points'].reverse()
        edges,crossings,_=projection(curves)
        self.assertEqual(edges[crossings[0][-1]]['color'],'blue')

    def test_coordinates_are_the_shared_production_constructor(self):
        data=_backend.call('diagram_geometry',Knot('3_1')._payload(basis=2))
        # Keep script-local imports in the worker's environment, just as the
        # production engine does; no internal packages enter the notebook.
        program='''
import json
from jonesrec._worker import setup
setup()
from production_geometry import ProductionGeometry,freeze
from basis_geometry import basis_polygon
g=ProductionGeometry.construct(3,1)
data=json.loads(input())
assert freeze(data['curves']['plat'])==g.core
assert freeze(data['curves']['U'])==g.u
assert freeze(data['curves']['V'])==g.v
assert freeze(data['basis'][0])==freeze(basis_polygon(0))
assert freeze(data['basis'][1])==freeze(basis_polygon(1))
'''
        result=subprocess.run([sys.executable,'-c',program],input=json.dumps(data),
                              cwd=_backend.root(),text=True,capture_output=True,timeout=60)
        self.assertEqual(result.returncode,0,result.stderr)
        gallery=PLDiagrams(data)
        root=ElementTree.fromstring(gallery.svg())
        self.assertTrue(root.tag.endswith('svg'))
        self.assertIn('Basis links: 2',gallery.svg())
        self.assertIn('longitude + meridian',gallery.svg())
        isolated=gallery.data;isolated['curves']['U'][0][0]='999'
        self.assertNotEqual(gallery.data['curves']['U'][0][0],'999')

    def test_sage_outside_checkout_and_geometry_cache(self):
        with tempfile.TemporaryDirectory() as directory:
            env=dict(os.environ);env.pop('PYTHONPATH',None)
            program='''
from pathlib import Path
from unittest.mock import patch
from jonesrec import Knot
K=Knot('4_1')
gallery=K.plot_diagrams(style="production")
gallery.save('diagrams.svg')
assert Path('diagrams.svg').is_file()
with patch('jonesrec._backend.call',side_effect=AssertionError('recomputed geometry')):
    assert K.plot_diagram('U',style='production').data==gallery.data
    assert K.plot_diagram('V',view='3d') is not None
assert K._matrices is None
'''
            result=subprocess.run([sys.executable,'-c',program],cwd=directory,env=env,
                                  text=True,capture_output=True,timeout=60)
            self.assertEqual(result.returncode,0,result.stderr)

    def test_bad_options(self):
        with self.assertRaises(ValueError):Knot('4_1').plot_diagrams(basis=-1)
        data={'knot':'test','presentation':[3,1],'curves':{},'basis':[]}
        with self.assertRaises(ValueError):PLDiagrams(data).panel('unknown')
        with self.assertRaises(ValueError):PLDiagrams(data).panel('U',view='unknown')

    def test_distinct_presentations_and_stored_jones_pairings(self):
        from sage.plot.graphics import Graphics
        knot=Knot('4_1')
        self.assertIsInstance(knot.plot('standard'),Graphics)
        self.assertIsInstance(knot.plot('plat'),Graphics)
        data=knot._presentation_data['plat']
        self.assertEqual(data['word'],knot._honest()[1]['word'])
        self.assertEqual(data['bottom'],[[1,2],[3,4]])
        self.assertEqual(data['top'],data['bottom'])
        self.assertIsInstance(knot.plot('le',view='box'),BoxDiagrams)
        self.assertIn('Lê’s box and knot',knot.plot('le',view='box').svg())
        knot.plot('le',which='V')
        with patch('jonesrec._backend.call',side_effect=AssertionError('recomputed geometry')):
            knot.plot('standard');knot.plot('plat');knot.plot('le',which='V')
        self.assertIsNone(knot._matrices)

    def test_general_braid_uses_the_engine_nested_plat(self):
        knot=Knot.from_braid([1,1,1])
        knot.plot('plat')
        data=knot._presentation_data['plat']
        self.assertEqual(data['word'],[1,1,1])
        self.assertEqual(data['strands'],4)
        self.assertEqual(data['bottom'],[[1,4],[2,3]])
        self.assertEqual(data['top'],data['bottom'])
        with self.assertRaises(ValueError):knot.plot('standard',which='U')
        with self.assertRaises(ValueError):knot.plot('unknown')

    def test_production_grid_preserves_components_linking_and_framing(self):
        from jonesrec.visualization.planar._production_grid import ProductionGrid
        knot=Knot('4_1');gallery=knot.plot_diagrams(style='grid')
        self.assertIsInstance(gallery,ProductionGrid)
        data=gallery.data
        original=knot.plot_diagrams(style='production').data
        self.assertEqual(data['production'],original)
        for side,linking in [('U',0),('V',1)]:
            panel=data['panels'][side]
            self.assertEqual(set(panel['components']),{0,1})
            self.assertEqual(panel['linking']['0,1'],linking)
            for component,writhe in panel['source_writhe'].items():
                self.assertEqual(writhe,panel['display_writhe'][component]+panel['framing_offsets'][component])
            for a,b in panel['arrows']:
                x,y=panel['points'][a],panel['points'][b]
                self.assertNotEqual(x,y)
                self.assertTrue(x[0]==y[0] or x[1]==y[1])
            self.assertEqual(len(panel['crossings']),panel['source_crossings'])
            self.assertTrue(panel['presentation_preserved'])
            self.assertTrue({'u','v','UV','U′V′'}.issubset(set(panel['arrow_tags'])))
        ElementTree.fromstring(gallery.svg())
        self.assertNotIn('fixed puncture strands',gallery.svg())
        with patch('jonesrec._backend.call',side_effect=AssertionError('recomputed grid')):
            self.assertIsInstance(knot.plot('le',which='U',view='grid'),ProductionGrid)
        self.assertIsNone(knot._matrices)

    def test_box_net_keeps_faces_and_interior_strands_distinct(self):
        knot=Knot('4_1');box=knot.plot_diagrams()
        self.assertIsInstance(box,BoxDiagrams)
        points=[tuple(map(F,p)) for p in box.data['curves']['plat']]
        edges=list(zip(points,points[1:]+points[:1]))
        interior=[(a,b) for a,b in edges if face(a,b) is None]
        self.assertEqual(len(interior),2)
        self.assertEqual({a[0] for a,b in interior},{1,5})
        net=box.faces(face_labels=True)
        self.assertEqual(net.data,box.data)
        self.assertEqual(len(net.geometry['faces']),6)
        self.assertEqual(len(net.geometry['folds']),5)
        for label in ('Top','Back','Bottom','Front'):
            self.assertIn(label,net.svg())
        self.assertIn('Dashed strands lie on the back or bottom face',box.svg())
        with patch('jonesrec._backend.call',side_effect=AssertionError('recomputed geometry')):
            knot.plot('le',which='V',view='3d')
        self.assertIsNone(knot._matrices)


if __name__=='__main__':unittest.main()

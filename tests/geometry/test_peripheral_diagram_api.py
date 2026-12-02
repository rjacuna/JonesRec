"""The public diagram objects compose actual geometry and graph operations."""
import tempfile
import unittest
from pathlib import Path
from unittest.mock import patch
from unittest.mock import Mock
from types import SimpleNamespace

from jonesrec import Knot, ConnectivityDiagram, PeripheralDiagram
from jonesrec.visualization.box._box_net import PaperNet
from jonesrec.visualization.box._box_interactive import BoxModel


class PeripheralDiagramAPITests(unittest.TestCase):
    def setUp(self):
        self._directory=tempfile.TemporaryDirectory()
        self.addCleanup(self._directory.cleanup)
        self.database=Path(self._directory.name)/'operators.sqlite'
    def test_standalone_graph_dispatches_through_preparation_and_selection(self):
        from jonesrec._worker import enhance_connectivity
        source={'edges':[],'loops':[],'factor':[[0,0,0,0,1]],'order':[]}
        prepared=dict(source,prepared=True)
        selected=dict(source,selected=True)
        prepare=Mock(return_value=prepared)
        plan={'selected_spec':selected,'envelope_certificate':{'checked':True}}
        select=Mock(return_value=plan)
        with patch.dict('sys.modules',{
            'u_laurent_engine':SimpleNamespace(prepare_connectivity=prepare),
            'enhanced_certification':SimpleNamespace(select_plan=select),
            'skein_store':SimpleNamespace(digest=lambda value:'source-hash'),
        }):
            result=enhance_connectivity({'spec':source})
        prepare.assert_called_once_with(source,r3=200,beam=50)
        select.assert_called_once_with(prepared)
        self.assertIs(result['spec'],selected)
        self.assertIs(result['enhancement']['production_plan'],plan)

    def test_constructor_bounds_and_lazy_descriptors(self):
        with patch('jonesrec._backend.call') as backend:
            k=Knot.two_bridge(5,3,operator_db=self.database)
            self.assertEqual(k.basis_length(),3)
            for i in range(3):
                self.assertIsInstance(k.longitude(i),PeripheralDiagram)
                self.assertIs(k.longitude(i),k.longitude(i))
                self.assertEqual(k.longitude_plus_meridian(i).side,'V')
            backend.assert_not_called()
            for invalid in (-1,1.5,True):
                with self.assertRaises(ValueError):k.longitude(invalid)
            for method in (k.longitude,k.longitude_plus_meridian):
                with self.assertRaises(IndexError):method(3)
        for pair in ((4,1),(9,3),(5,5),(5,2)):
            with self.assertRaises(ValueError):Knot.two_bridge(*pair)

    def test_geometry_views_and_graph_agree_on_the_requested_insertion(self):
        k=Knot.two_bridge(3,1,operator_db=self.database)
        for diagram in (k.longitude(1),k.longitude_plus_meridian(1)):
            net=diagram.box_net()
            view=diagram.plot3D()
            self.assertIsInstance(net,PaperNet)
            self.assertIsInstance(view,BoxModel)
            self.assertEqual(net.which,diagram.side)
            self.assertEqual(view.which,diagram.side)
            self.assertEqual(len(net.data['basis']),1)
            graph=diagram.diagram()
            self.assertIs(graph,diagram.diagram())
            self.assertEqual(graph.spec['design']['side'],diagram.side)
            self.assertEqual(graph.spec['design']['basis_power'],1)
            self.assertIsNone(graph.enhancement_details)
            self.assertEqual(len(graph.layout()['crossings']),len(graph.spec['order']))
        self.assertIsNone(k._matrices)

    def test_enhancement_preserves_source_and_round_trips(self):
        from jonesrec.peripheral_family import PeripheralWordDiagram
        graph=Knot('3_1',operator_db=self.database).longitude(0).diagram(enhanced=False)
        source=graph.spec
        enhanced=graph.enhance(max_states=32,pickup=False)
        self.assertEqual(graph.spec,source)
        self.assertIs(enhanced,graph.enhance(max_states=32,pickup=False))
        self.assertIs(enhanced,enhanced.enhance())
        self.assertIn('simplification',enhanced.enhancement_details)
        with tempfile.TemporaryDirectory() as directory:
            restored=PeripheralWordDiagram.from_file(enhanced.export(Path(directory)/'enhanced.json'))
            self.assertEqual(restored.instructions,enhanced.instructions)

    def test_component_colors_survive_production_enhancement(self):
        from matplotlib.colors import to_hex
        k=Knot('3_1',operator_db=self.database)
        for insertion,color in ((k.longitude(1),'#0072b2'),(k.longitude_plus_meridian(1),'#009e73')):
            enhanced=insertion.enhance(max_states=32,pickup=False)
            fig=enhanced.plot()
            colors={to_hex(line.get_color()) for ax in fig.axes for line in ax.lines}
            self.assertIn(color,colors)
            self.assertIn('#d55e00',colors)
            self.assertIn('#223b5b',colors)
            fig.clear()

    def test_marked_curl_preserves_its_bracket_through_enhancement(self):
        # A genuine one-crossing unknot checks the R1 framing multiplier.
        from spherogram import Link
        link=Link(braid_closure=[1])
        ids={c:i for i,c in enumerate(link.crossings)}
        spec=dict(edges=[[ids[c],h,ids[u],k,0,0] for c in link.crossings
                         for h,(u,k) in enumerate(c.adjacent)],
                  loops=[],order=[0],factor=[[0,0,0,0,1]])
        enhanced=ConnectivityDiagram(spec,database=self.database).enhance()
        self.assertEqual(enhanced.spec['order'],[])
        # A curl reduces to its framing factor times the contractible circle.
        self.assertIn('production_plan',enhanced.enhancement_details)
        self.assertEqual(len(enhanced.spec['factor']),2)
        self.assertTrue(all(row[-1]==1 for row in enhanced.spec['factor']))
        from sage.all import LaurentPolynomialRing, ZZ
        ring=LaurentPolynomialRing(ZZ,'A');A=ring.gen();delta=-A**2-A**(-2)
        bracket=ring.zero()
        for exponent,pairs in [(-1,[(0,1),(2,3)]),(1,[(0,3),(1,2)])]:
            adjacency={h:[] for h in range(4)}
            for v,h,u,k,_,_ in spec['edges']:adjacency[h].append(k)
            for a,b in pairs:adjacency[a].append(b);adjacency[b].append(a)
            seen=set();loops=0
            for h in range(4):
                if h in seen:continue
                loops+=1;pending=[h]
                while pending:
                    vertex=pending.pop()
                    if vertex in seen:continue
                    seen.add(vertex);pending.extend(adjacency[vertex])
            bracket+=A**exponent*delta**loops
        reduced=sum(row[4]*A**row[0] for row in enhanced.spec['factor'])
        self.assertEqual(reduced,bracket)


if __name__=='__main__':unittest.main()

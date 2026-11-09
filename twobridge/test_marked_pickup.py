"""Replay, exact skein values and negative controls for marked strand pickup."""
import copy
import json
from pathlib import Path
import unittest
import graph_bracket as G
import marked_pickup as P
import relative_tangle as T
from test_relative_tangle import value

FIXTURES = json.loads((Path(__file__).parent/'fixtures/strand_pickup.json').read_text())


class MarkedPickupTests(unittest.TestCase):
    def test_long_and_framing_pickups_preserve_exact_values(self):
        for fixture in FIXTURES:
            with self.subTest(fixture=fixture['name']):
                spec = fixture['spec']
                result = P.apply(spec,fixture['move'],set(spec['order']))
                self.assertEqual(len(spec['order'])-len(result['order']),fixture['removed'])
                self.assertEqual(result['factor'],fixture['factor'])
                self.assertEqual(value(spec),value(result))
                self.assertEqual(T.inventory(spec),T.inventory(result))

    def marked_source(self):
        from le_geometry import peripheral,as_curve
        edges,loops = G.from_curves([as_curve(peripheral(5,3,0)[0])],component_roles=['U'])
        return {'edges':[[v,h,u,k,*w] for (v,h),((u,k),w) in sorted(edges.items())],
                'order':G.crossing_order(edges,beam_width=50),'loops':[list(w) for w in loops],
                'factor':[[0,0,0,0,1]],**G.component_data(edges)}

    def test_puncture_collars_are_exactly_removable(self):
        source = self.marked_source()
        for choice in range(16):
            pinned,pins = P._pin(source,choice)
            restored = P._unpin(source,pinned,pins)
            for key in ('edges','factor','loops','component_roles','order'):
                self.assertEqual(restored[key],source[key])
            self.assertEqual(len(pins),2)

    def test_marked_pickup_and_puncture_negative_control(self):
        source = self.marked_source()
        source['loops'] = [[1,1]]
        source['loop_roles'] = ['basis:0']
        # Work on a genuine two-puncture example, with an explicit local detour.
        birth = next(T.births(source,set(source['order'])))
        detour = T.apply(source,birth,set(source['order']))
        move = next(P.proposals(detour,set(detour['order'])))
        result = P.apply(detour,move,set(detour['order']))
        self.assertLess(len(result['order']),len(detour['order']))
        self.assertEqual(value(detour),value(result))
        self.assertEqual(T.inventory(detour),T.inventory(result))
        pinned,pins = P._pin(detour,move['pin_choice'])
        dual = P.S.dual_graph_as_nx(P._link(pinned),graph_class=P.nx.MultiGraph)
        edges = P.U.edges_of(pinned)
        charged = next(i for i,face in enumerate(dual.faces)
                       if any(sum(edges[P._port(c.rotate(1))][1][j] for c in face) for j in range(2)))
        bad = copy.deepcopy(move)
        bad['faces'] = sorted(set(bad['faces'])|{charged})
        with self.assertRaisesRegex(ValueError,'unpunctured'):
            P.apply(detour,bad,set(detour['order']))

    def test_fixed_wall_and_altered_route_are_rejected(self):
        fixture = FIXTURES[0]
        source,move = fixture['spec'],fixture['move']
        with self.assertRaises(ValueError): P.apply(source,move,set())
        bad = copy.deepcopy(move)
        bad['route_edges'][0] = [999,0]
        with self.assertRaises(ValueError): P.apply(source,bad,set(source['order']))
        bad = copy.deepcopy(move)
        bad['strand'].reverse()
        with self.assertRaises(ValueError): P.apply(source,bad,set(source['order']))

    def test_enhancer_records_and_replays_pickup(self):
        source = FIXTURES[1]['spec']
        result = T.enhance(source,max_states=1,max_extra_crossings=0,pickup=True)
        receipt = result['enhancement']['relative_tangle']
        self.assertTrue(any(m['kind']=='pickup' for m in receipt['moves']))
        self.assertTrue(T.replay(source,result['spec'],receipt))
        self.assertEqual(value(source),value(result['spec']))
        bad = copy.deepcopy(receipt)
        next(m for m in bad['moves'] if m['kind']=='pickup')['route_edges'][0] = [999,0]
        with self.assertRaises(ValueError): T.replay(source,result['spec'],bad)


if __name__ == '__main__': unittest.main()

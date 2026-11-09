"""Exact arithmetic and adversarial replay tests for relative simplification."""
import copy
import unittest
from pathlib import Path
import sys
sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
import graph_bracket as G
import u_laurent_engine as U
import relative_tangle as T


def value(spec):
    return (G.frontier(U.edges_of(spec), spec['order']) *
            G.Poly(U.decode(spec['factor'])) * G.factor_loops(spec['loops'])).d


def curl():
    return {'edges': [[0,0,0,1,0,0],[0,1,0,0,0,0],
                      [0,2,0,3,0,0],[0,3,0,2,0,0]],
            'factor': [[0,0,0,0,1]], 'loops': [], 'order': [0],
            'component_roles': [[0,h,'basis:0'] for h in range(4)]}


def link_spec(word):
    from spherogram import Link
    link = Link(braid_closure=word)
    ids = {c: i for i,c in enumerate(link.crossings)}
    return {'edges': [[ids[c],h,ids[u],k,0,0] for c in link.crossings
                      for h,(u,k) in enumerate(c.adjacent)],
            'loops': [], 'factor': [[0,0,0,0,1]], 'order': list(range(len(ids)))}


class RelativeTangleTests(unittest.TestCase):
    def check_result(self, source, **options):
        result = T.enhance(source, **options)
        self.assertTrue(T.replay(source, result['spec'], result['enhancement']['relative_tangle']))
        self.assertEqual(value(source), value(result['spec']))
        self.assertEqual(T.inventory(source), T.inventory(result['spec']))
        return result

    def test_curl_framing_and_last_component_are_retained(self):
        result = self.check_result(curl())['spec']
        self.assertEqual(result['order'], [])
        self.assertEqual(result['loops'], [[0,0]])
        self.assertEqual(result['loop_roles'], ['basis:0'])
        self.assertEqual(result['factor'], [[-3,0,0,0,-1]])

    def test_protected_crossing_is_untouched(self):
        source = curl()
        result = self.check_result(source, movable=[])['spec']
        self.assertEqual(result, source)

    def test_puncture_faces_cannot_be_removed(self):
        source = curl()
        for i, w in enumerate(((1,0),(-1,0),(0,1),(0,-1))):
            source['edges'][i][-2:] = w
        result = self.check_result(source)['spec']
        self.assertEqual(result, source)

    def test_bigons_keep_all_closed_components(self):
        for word in ([1,-1], [1,-1,1,-1], [1,2,1,-2,-1,-2], [1,2,-2,-1]):
            result = self.check_result(link_spec(word))
            self.assertLessEqual(len(result['spec']['order']),len(word))

    def test_boundary_ports_and_fixed_edges_survive(self):
        source = link_spec([1,2,-2,-1,1])
        result = self.check_result(source, movable=[1,2])
        boundary = result['enhancement']['relative_tangle']['boundary']
        self.assertTrue(boundary['ports'])
        self.assertEqual(boundary['fixed'], [0,3,4])

    def test_finger_moves_are_planar_exact_and_reversible(self):
        source = link_spec([1,2,1,2])
        active = set(source['order'])
        moves = list(T.births(source, active))
        self.assertTrue(moves)
        for move in moves:
            child = T.apply(source, move, active)
            self.assertEqual(len(child['order']), len(source['order'])+2)
            self.assertEqual(value(child), value(source))
            self.assertEqual(T.inventory(child), T.inventory(source))
            x = max(child['order'])-1
            y = x+1
            inverses = [m for m in T.reductions(child, set(child['order']))
                        if {m['port'][0], U.edges_of(child)[tuple(m['port'])][0][0]} == {x,y}]
            self.assertTrue(inverses)
            back = T.apply(child, inverses[0], set(child['order']))
            self.assertEqual(back['edges'], sorted(source['edges']))

    def test_finger_moves_transport_the_whole_face_potential(self):
        from le_geometry import peripheral,as_curve
        from collections import Counter
        edges,loops = G.from_curves([as_curve(peripheral(5,3,0)[0])],component_roles=['U'])
        source = {'edges':[[v,h,u,k,*w] for (v,h),((u,k),w) in sorted(edges.items())],
                  'order':G.crossing_order(edges,beam_width=50),'loops':loops,
                  'factor':[[0,0,0,0,1]],**G.component_data(edges)}
        initial = Counter(w for f,w in T.faces(edges) if w != (0,0))
        from itertools import islice
        for move in islice(T.births(source,set(source['order'])),24):
            child = T.apply(source,move,set(source['order']))
            charges = Counter(w for f,w in T.faces(U.edges_of(child)) if w != (0,0))
            self.assertEqual(charges,initial)
            self.assertEqual(value(source),value(child))

    def test_all_six_figure_eight_peripheral_inputs(self):
        from le_geometry import peripheral, as_curve
        from basis_geometry import basis
        for side, slope in [('U', 0), ('V', 1)]:
            for power in range(3):
                with self.subTest(side=side, power=power):
                    edges, loops = G.from_curves(
                        [as_curve(peripheral(5,3,slope)[0])] + basis(power),
                        component_roles=[side] + [f'basis:{i}' for i in range(power)])
                    source = {'edges': [[v,h,u,k,*w] for (v,h),((u,k),w) in sorted(edges.items())],
                              'loops': [list(w) for w in loops], 'factor': [[0,0,0,0,1]],
                              'order': G.crossing_order(edges, beam_width=50), **G.component_data(edges)}
                    self.check_result(source, max_states=100)
                    # Nonzero edge windings must also survive a finger move.
                    move = next(T.births(source, set(source['order'])), None)
                    if move:
                        child = T.apply(source, move, set(source['order']))
                        self.assertEqual(value(child), value(source))

    def test_tampered_record_is_rejected(self):
        source = curl()
        result = T.enhance(source)
        receipt = copy.deepcopy(result['enhancement']['relative_tangle'])
        receipt['moves'][0]['port'] = [99,0]
        with self.assertRaises(ValueError): T.replay(source,result['spec'],receipt)
        receipt = copy.deepcopy(result['enhancement']['relative_tangle'])
        receipt['boundary']['ports'].append([99,0])
        with self.assertRaises(ValueError): T.replay(source,result['spec'],receipt)
        changed = copy.deepcopy(result['spec'])
        changed['factor'] = [[3,0,0,0,-1]]
        with self.assertRaises(ValueError): T.replay(source,changed,result['enhancement']['relative_tangle'])

    def test_finite_budget_and_input_validation(self):
        result = self.check_result(link_spec([1,2,1,2,1,2]), max_states=1)
        receipt = result['enhancement']['relative_tangle']
        self.assertLessEqual(receipt['states_discovered'],1)
        for bad in (0, -1, 1.5, True):
            with self.assertRaises(ValueError): T.enhance(curl(),max_states=bad)
        with self.assertRaises(ValueError): T.enhance(curl(),movable=[99])
        bad = curl()
        bad['edges'][0][-1] = 1
        with self.assertRaises(ValueError): T.enhance(bad)


if __name__ == '__main__': unittest.main()

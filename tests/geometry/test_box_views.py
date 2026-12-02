"""Physical gluing, exact coordinate transport, and portable model exports."""
from fractions import Fraction as F
from itertools import combinations
from pathlib import Path
import tempfile
import unittest

from jonesrec import Knot
from jonesrec.visualization.box._box_net import construction,assemble,flatten,overlap,PaperNet
from jonesrec.visualization.box._box_interactive import BoxModel
from jonesrec.visualization.box._box_flaps import flaps


class BoxViewTests(unittest.TestCase):
    def test_net_closes_to_the_six_faces_without_overlap(self):
        g=construction()
        self.assertEqual(len(g['faces']),6)
        self.assertEqual(len(g['folds']),5)
        self.assertEqual(len(g['seams']),7)
        for name,polygon in g['faces'].items():
            for p in polygon:
                self.assertEqual(flatten(name,assemble(name,p)),p)
        for a,b in combinations(g['faces'].values(),2):self.assertFalse(overlap(a,b))
        for i,tab in enumerate(g['tabs']):
            for p in [*g['faces'].values(),*g['tabs'][:i]]:self.assertFalse(overlap(tab,p))
        graph={name:set() for name in g['faces']}
        for join in [*g['folds'],*g['seams']]:
            parts=join['parts']
            ends=[{assemble(p['face'],p['a']),assemble(p['face'],p['b'])} for p in parts]
            self.assertEqual(ends[0],ends[1])
            if join in g['folds']:
                a,b=(p['face'] for p in parts);graph[a].add(b);graph[b].add(a)
        seen=set();pending=['Top']
        while pending:
            n=pending.pop()
            if n not in seen:seen.add(n);pending.extend(graph[n]-seen)
        self.assertEqual(seen,set(graph))

    def test_mirrored_flaps_fold_onto_exact_top_arcs(self):
        k=Knot('4_1')
        panels=flaps(k.plot('le').data)
        self.assertEqual(len(panels),2)
        for panel in panels:
            self.assertTrue(panel['segments'])
            h=panel['hinge']
            for original,mirror in zip(panel['original'],panel['segments']):
                # A half-turn about the hinge maps (x,y,z) to
                # (2h-x,y,2-z); on the top plane z=1 stays fixed.
                self.assertEqual(original,[(2*h-x,y,2-z) for x,y,z in mirror])
        g=construction()
        for flap in g['flaps']:
            for polygon in [*g['faces'].values(),*g['wings'],*g['tabs']]:
                self.assertFalse(overlap(flap,polygon))
        self.assertFalse(overlap(*g['flaps']))

    def test_net_has_physical_dimensions_and_portable_exports(self):
        k=Knot('4_1');net=k.plot('le',view='net')
        self.assertIsInstance(net,PaperNet)
        self.assertIn('width="297mm" height="210mm"',net.svg())
        self.assertIn('100.0 x 50.0 x 25.0 mm',net.svg())
        self.assertIn('50 mm',net.svg())
        with tempfile.TemporaryDirectory() as d:
            svg=net.save(Path(d)/'net.svg');pdf=net.save(Path(d)/'net.pdf')
            self.assertTrue(svg.read_text().startswith('<svg'))
            self.assertTrue(pdf.read_bytes().startswith(b'%PDF-'))
        with self.assertRaises(ValueError):k.plot_diagrams().net(scale=100)
        self.assertIsNone(k._matrices)

    def test_insertion_nets_select_the_requested_production_curve(self):
        k=Knot('4_1')
        for side,color in [('U','#0072b2'),('V','#009e73')]:
            net=k.plot('le',which=side,view='net')
            self.assertEqual(net.which,side)
            ink=[p for p in net.primitives() if p['kind']=='path' and p['color']==color]
            self.assertTrue(ink)
            self.assertFalse(any(p['dash'] for p in ink))
            layout=net.parallel_layout
            self.assertGreaterEqual(layout['clearance']*net.enlargement,layout['baseline'])
            self.assertEqual(net.data['curves'],k.plot_diagrams().data['curves'])

    def test_net_keeps_straight_runs_and_uses_a_polygonal_meridian(self):
        k=Knot('4_1')
        u=k.plot('le',which='U',view='net').parallel_layout
        v=k.plot('le',which='V',view='net').parallel_layout
        n=u['count']
        for original,copy in zip(u['paths'][:n],u['paths'][n:]):
            self.assertGreaterEqual(len(copy),len(original))
        # One full turn uses four vertices at the two short connectors.
        self.assertEqual(sum(map(len,v['paths']))-sum(map(len,u['paths'])),4)

    def test_meridian_has_parallel_runs_and_two_short_connectors(self):
        from jonesrec.visualization.box._parallel_layout import meridian_steps
        profile=meridian_steps()
        self.assertEqual(len(profile),6)
        for a,b in ((0,1),(2,3),(4,5)):
            self.assertEqual(profile[a][1],profile[b][1])
        for a,b in ((1,2),(3,4)):
            self.assertNotEqual(profile[a][1],profile[b][1])
            self.assertLess(profile[b][0]-profile[a][0],.1)
        self.assertEqual(profile[1][2],-profile[3][2])

    def test_crossing_transition_has_parallel_approaches_and_one_connector(self):
        from jonesrec.visualization.box._parallel_layout import parallel_crossing_transition,cross,sub,intersection
        paths=[[(-2,0),(2,0)],[(-2,-.2),(2,.2)]]
        changed,_=parallel_crossing_transition(paths,[[1,1],[0,0]])
        self.assertEqual(changed[0],paths[0])
        p=changed[1]
        self.assertEqual(len(p),4)
        over=sub(paths[0][1],paths[0][0])
        self.assertAlmostEqual(cross(sub(p[1],p[0]),over),0)
        self.assertAlmostEqual(cross(sub(p[3],p[2]),over),0)
        self.assertIsNotNone(intersection(p[1],p[2],*paths[0]))

    def test_underpass_at_a_polyline_vertex_is_not_skipped(self):
        from jonesrec.visualization.box._parallel_layout import cut_underpasses
        paths=[[(-2,0),(2,0)],[(-1,-1),(0,0),(1,1)]]
        pieces=cut_underpasses(paths,[[1,1],[0,0,0]],.2)
        under=[(a,b) for k,a,b in pieces if k==1]
        self.assertEqual(len(under),2)
        for a,b in under:
            self.assertGreaterEqual(min(abs(a[1]),abs(b[1])),.2-1e-10)
        self.assertIn((0,(-2.,0.),(2.,0.)),pieces)

    def test_shallow_underpass_gap_uses_perpendicular_clearance(self):
        from jonesrec.visualization.box._parallel_layout import cut_underpasses
        paths=[[(-2,0),(2,0)],[(-2,-.2),(2,.2)]]
        under=[(a,b) for k,a,b in cut_underpasses(paths,[[1,1],[0,0]],.05) if k==1]
        self.assertEqual(len(under),2)
        for a,b in under:
            self.assertGreaterEqual(min(abs(a[1]),abs(b[1])),.05-1e-10)

    def test_parallel_offset_has_constant_segment_distance(self):
        from jonesrec.visualization.box._parallel_layout import parallel
        from math import hypot
        path=[(0,0),(4,0),(4,3)]
        copy=parallel(path,.25)
        for a,b,p,q in zip(path,path[1:],copy,copy[1:]):
            dx,dy=b[0]-a[0],b[1]-a[1]
            for x,y in (p,q):
                self.assertAlmostEqual(abs(dx*(y-a[1])-dy*(x-a[0]))/hypot(dx,dy),.25)

    def test_spaced_stills_retain_the_peripheral_linking_numbers(self):
        from jonesrec.visualization.box._box_stills import _projection_layout
        from jonesrec.visualization.box._parallel_layout import intersection,cross,sub
        for name in ('4_1','8_11'):
            data=Knot(name).plot_diagrams().data
            for side,wanted in [('U',0),('V',1)]:
                a,b,za,zb,*_=_projection_layout(data,side)
                signed=0
                for i,(p,q) in enumerate(zip(a,a[1:])):
                    for j,(r,s) in enumerate(zip(b,b[1:])):
                        hit=intersection(p,q,r,s)
                        if hit:
                            t,u=hit
                            depth=za[i]+t*(za[i+1]-za[i])-zb[j]-u*(zb[j+1]-zb[j])
                            signed+=1 if cross(sub(q,p),sub(s,r))*depth>0 else -1
                self.assertEqual(signed,2*wanted)

    def test_interactive_export_embeds_assets_and_retains_source(self):
        k=Knot('4_1');model=k.plot('le')
        self.assertIsInstance(model,BoxModel)
        original=model.data
        markup=model.html()
        self.assertIn('THREE.OrbitControls',markup)
        self.assertIn('THREE.CylinderBufferGeometry',markup)
        self.assertIn('THREE.SphereBufferGeometry',markup)
        self.assertNotIn('paintDiagram',markup)
        self.assertNotIn('<script src=',markup)
        self.assertIn('Save image',markup)
        self.assertNotIn('Flap fold',markup)
        self.assertNotIn('rotation.y=',markup)
        self.assertIn('Both insertions',markup)
        self.assertIn('sandbox="allow-scripts allow-downloads"',model._repr_html_())
        self.assertEqual(model.data,original)
        self.assertEqual(model.data,k.plot('le',view='box').data)
        self.assertIsNone(k._matrices)

    def test_basis_pipe_uses_exact_vertices_and_shared_radius(self):
        import json
        model=Knot('4_1').plot('le',basis=1)
        markup=model.html()
        payload,_=json.JSONDecoder().raw_decode(markup.split('const source=',1)[1])
        self.assertEqual(payload['basis'],[[[.25,.25,.5],[5.75,.25,.5],
                                          [5.75,1.75,.5],[.25,1.75,.5]]])
        self.assertIn('pipe(p.concat([p[0]]),0xd55e00,source.pipeRadius)',markup)
        self.assertIn('radius=source.pipeRadius',markup)
        self.assertIn('SphereBufferGeometry(radius,12,8)',markup)
        self.assertIn('Basis loops γ',markup)

    def test_basis_net_depth_and_seam_endpoints(self):
        from jonesrec.visualization.box._box_net import basis_projection
        from jonesrec.visualization.box._parallel_layout import cut_underpasses
        polygon=[(F(1,4),F(1,4),F(1,2)),(F(23,4),F(1,4),F(1,2)),
                 (F(23,4),F(7,4),F(1,2)),(F(1,4),F(7,4),F(1,2))]
        runs=basis_projection(polygon)
        for i,(name,points,depth) in enumerate(runs):
            self.assertEqual(points[-1],runs[(i+1)%4][1][0])
            self.assertEqual(depth,1 if name.endswith('end') else -1)
            for p in points:self.assertEqual(assemble(name,flatten(name,p)),p)
        # A horizontal basis run over the vertical closing strand cuts blue only.
        paths=[[(0,-1),(0,1)],[(-1,0),(1,0)]]
        pieces=cut_underpasses(paths,[[0,0],[1,1]],.1,groups=[0,1])
        self.assertEqual(sum(k==0 for k,a,b in pieces),2)
        self.assertEqual(sum(k==1 for k,a,b in pieces),1)
        net=Knot('4_1').plot('le',view='net',basis=1)
        self.assertIn('#d55e00',net.svg())

    def test_box_net_family_has_distinct_parallel_basis_tracks(self):
        from jonesrec.visualization.box._box_net import basis_net_paths,assemble
        family=list(Knot('4_1').box_nets(count=3))
        self.assertEqual([(s,j) for s,j,n in family],
                         [('U',0),('U',1),('U',2),('V',0),('V',1),('V',2)])
        for side,j,net in family:
            source=net.data
            self.assertEqual(len(source['basis']),j)
            paths,depths=basis_net_paths(source,net.parallel_layout['baseline'])
            self.assertEqual(len(paths),4*j)
            self.assertEqual(len(set(tuple(tuple(p) for p in path) for path in paths)),4*j)
            # The four projected runs of each copy attach at matching box edges.
            faces=['Front','Right end','Back','Left end']
            for offset in range(0,len(paths),4):
                for i in range(4):
                    a=assemble(faces[i],paths[offset+i][-1])
                    b=assemble(faces[(i+1)%4],paths[offset+(i+1)%4][0])
                    for x,y in zip(a,b):self.assertAlmostEqual(float(x),float(y))
            colors={p.get('color') for p in net.primitives()}
            self.assertIn('#223b5b',colors)
            self.assertIn('#0072b2' if side=='U' else '#009e73',colors)
            self.assertEqual('#d55e00' in colors,j>0)
            self.assertEqual(net.data,source)


if __name__=='__main__':unittest.main()

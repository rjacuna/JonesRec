"""Source correspondence from b(p,q) constructors to Lê's insertion setup.

Only Python syntax is read. The input knot identification and the general
PL/insertion/slide theorems are trusted as agreed; no execution is certified.
The contract connects the actual constructor operands, not sample polygons.
"""
import ast
import hashlib
import json
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
CONTRACT = Path(__file__).with_name('le_construction_source_contract.json')
BINDINGS = [
 ('le_geometry.py','knot',"arc(p,m,'u')",'same attaching arc as original knot'),
 ('le_geometry.py','knot','u+list(reversed(v))','LeConstruction.initial'),
 ('slide_geometry.py','slide_with_certificate',"arc(p,m,'u')",'same attaching arc as original knot'),
 ('slide_geometry.py','slide_with_certificate','unwrap(u)','PeriodicRibbon boundary transport'),
 ('slide_geometry.py','_boundary','left+[(path[-1][0]+delta,path[-1][1])]+right[::-1]+[(path[0][0]-delta,path[0][1])]','closed ribbon around the specified arc'),
 ('slide_geometry.py','slide_with_certificate','certify_ribbon(path,omega)','Construction.RibbonValid'),
 ('slide_geometry.py','slide_with_certificate','collar_clearance(boundary)','SlideClearance.certified_swept_clearance'),
 ('slide_geometry.py','slide_with_certificate','omega[i:j+1]','SlideClosure.slice_a'),
 ('slide_geometry.py','slide_with_certificate','omega[j:]+omega[:i+1]','SlideClosure.slice_b'),
 ('slide_geometry.py','close_pair','a[0] != b[-1] or a[-1] != b[0]','SlideClosure.Runtime.closePair_cuts'),
 ('slide_geometry.py','close_pair','start[2]<F(3,4) or end[2]<F(3,4)','SlideExterior.production_connector_disjoint_basis'),
 ('slide_geometry.py','close_pair','[(end[0]+F(1,1000000),end[1],F(3,4)),(start[0]+F(2,1000000),start[1],F(3,4))]','SlideClosure.Runtime.connector'),
 ('slide_geometry.py','close_pair','(a+connector,b+list(reversed(connector)))','SlideClosure.left_edges; right_edges; connector_reverse'),
 ('slide_geometry.py','xyz_with_witness','((1-depth)*X+3*depth,(1-depth)*y+depth,(1-depth)*z+depth/2)','PolygonTransport.liftQ; LeConstruction.radial_subdivision'),
 ('slide_geometry.py','slide_with_certificate','framings[0]!=framings[1]','common reference framing guard'),
 ('le_geometry.py','peripheral_with_certificate','radial_collar(k,max_epsilon=max_epsilon,center=DEFAULT_CENTER)','RadialCollar; PeripheralIdentification.CertifiedCollar'),
 ('le_geometry.py','peripheral_with_certificate','isolated_closing_prism(k,sh)','isolated meridional patch'),
 ('le_geometry.py','peripheral_with_certificate','slope-lk','LeConstruction.helix_corrects_slope'),
 ('le_geometry.py','peripheral_with_certificate','bottom[0]-1','LeConstruction.collar_endpoints'),
 ('le_geometry.py','peripheral_with_certificate','range(1,abs(turns)*4)','LeConstruction.helix_vertices'),
 ('le_geometry.py','peripheral_with_certificate','circle[(j if turns>0 else -j)%4]','PeripheralHelix.direction_abs'),
 ('le_geometry.py','peripheral_with_certificate','bottom[2]+F(j,abs(turns)*4)*(top[2]-bottom[2])','PeripheralHelix.phase_matches_height'),
 ('le_geometry.py','peripheral_with_certificate','(1+xx,1+yy,z)','PeripheralIdentification.Data.patch_segment'),
 ('basis_geometry.py','basis_offset','F(index, 1000 + 16*index)','SlideBasis.offset_bounds; offset_strict'),
 ('basis_geometry.py','basis_polygon','[(F(1,4)-d,F(1,4)-d,F(1,2)),(F(23,4)+d,F(1,4)-d,F(1,2)),(F(23,4)+d,F(7,4)+d,F(1,2)),(F(1,4)-d,F(7,4)+d,F(1,2))]','SlideBasis.vertex; LeConstruction.Basis.surrounds_punctures; disjoint_copies'),
 ('basis_geometry.py','basis','F(1,10**11*(i+1)*(i+2))','SlideExterior.basisEpsilon_bound'),
 ('basis_geometry.py','basis','range(count)','SlideExterior.BasisPerturbation.family'),
 ('vertex_perturbation.py','vertex_offsets','str(F(coordinate))','coordinate-dependent shared vertex displacement'),
 ('vertex_perturbation.py','horizontal_vertex','(x + perturbation*dx, y + perturbation*dy, z)','SlideExterior.BasisPerturbation.ofBoundedCoefficients'),
 ('le_geometry.py','as_curve','horizontal_vertex(point, offset, perturbation)','shared conversion for both closures'),
 ('production_geometry.py','ProductionGeometry.construct','peripheral_with_certificate(core, 0)','same core, U slope zero'),
 ('production_geometry.py','ProductionGeometry.construct','peripheral_with_certificate(core, 1)','same core, V slope one'),
 ('production_geometry.py','ProductionGeometry.check_binding',"c['core']",'retained original core identity'),
 ('production_geometry.py','ProductionGeometry.compile_sources',"reference-diagram['writhes'][0]",'SharedGeometry.Evaluation.source_framing'),
 ('k811_longitude_first_jet.py','product_jet','[as_curve(curve)]+basis(k)','independent basis links inserted before evaluation'),
 ('le_geometry.py','crosssection','s%6','PeriodicRibbon periodic perimeter parameter'),
 ('le_geometry.py','crosssection','(s,F(1))','PolygonTransport crosssection top edge'),
 ('le_geometry.py','crosssection','(F(2),3-s)','PolygonTransport crosssection right edge'),
 ('le_geometry.py','crosssection','(5-s,F(0))','PolygonTransport crosssection bottom edge'),
 ('le_geometry.py','crosssection','(F(0),s-5)','PolygonTransport crosssection left edge'),
 ('slide_geometry.py','xyz_with_witness','j%6 in (0,2,3,5)','face-corner subdivision before boundary transport'),
 ('slide_geometry.py','unwrap','s-out[-1][1]>3','unwrap by full periods only'),
 ('slide_geometry.py','unwrap','s-out[-1][1]<-3','unwrap by full periods only'),
]


def canonical(node):
    return ast.dump(node, include_attributes=False)


def resolve(tree, name):
    for part in name.split('.'):
        matches = [n for n in tree.body if isinstance(n, (ast.ClassDef, ast.FunctionDef)) and n.name == part]
        if len(matches) != 1:
            raise ValueError('Missing or ambiguous constructor: ' + name)
        tree = matches[0]
    return tree


def check_sources(sources=None):
    contract = json.loads(CONTRACT.read_text())
    sources = sources or {name: (ROOT/'twobridge'/name).read_text() for name in contract['module_ast_sha256']}
    trees = {name: ast.parse(sources[name]) for name in contract['module_ast_sha256']}
    for name, tree in trees.items():
        if hashlib.sha256(canonical(tree).encode()).hexdigest() != contract['module_ast_sha256'][name]:
            raise ValueError('Unreviewed constructor module: ' + name)
    for name, function, expression, theorem in BINDINGS:
        node = resolve(trees[name], function)
        expected = canonical(ast.parse(expression, mode='eval').body)
        if not any(canonical(n) == expected for n in ast.walk(node)):
            raise ValueError('Constructor mismatch: ' + name + ':' + function + ':' + theorem)
    return {'scope': __doc__.strip(), 'bindings': [dict(source=n+':'+f, expression=e, theorem=t)
            for n,f,e,t in BINDINGS], 'contract': contract,
            'source_sha256': {name: hashlib.sha256(sources[name].encode()).hexdigest() for name in trees}}


if __name__ == '__main__':
    print(json.dumps(check_sources(),indent=2))

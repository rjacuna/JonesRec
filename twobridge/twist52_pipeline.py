"""Apply the stored 5_2 operator to the exact empty-skein longitude orbit.

The b(7,5) presentation is equivalent to b(7,3) since 3*5=1 mod 7.
Diagram evaluation and matrix assembly are independent of Jones recurrence
data. The unchanged stored operator is loaded only for the final check.
sage -python twobridge/twist52_pipeline.py
"""
import argparse
import hashlib
import subprocess
import sys
import time
from pathlib import Path
from sage.all import matrix, vector, identity_matrix, PolynomialRing, ZZ
from skein_store import Store, digest
from fusion_tangle import compile_curves, fusion_rules
from le_geometry import as_curve, peripheral, knot, project_pd
from slide_geometry import slide
from basis_geometry import basis
from bracket_first_jet import product_jet
from graph_bracket import bracket
from geometry_certificate import certify_polygon
from k811_quantum_slide import ambient
from quantum_longitude import (K, t, x, y, SlideReducer, from_bracket,
    oriented_longitude, FM, M, tm, semilinear_apply, eigenvalue_extension)
from trefoil_pipeline import reconstruct, polynomial, encode_matrix, ROOT, DEFAULT_DB
from figure_eight_pipeline import immutable_export, cyclic_relation, stored_comparison

DESIGN = {'schema': 'twist52-relative-skein-v1', 'knot': '5_2',
    'presentation': [7, 5], 'equivalent_presentation': [7, 3],
    'basis': ['1', 'y', 'y^2', 'y^3'], 'rank': 4,
    'slide_insertions': 'independent insertion for every required reduction degree',
    'q': 't^-4', 'meridian': 'x=-(M+M^-1)', 'boundary_sign': -1,
    'mirror_transport': 'geometric t -> t^-1, geometric M -> M^-1; independently fixed by ordinary Jones polynomial',
    'general_high_color_compression_implemented': False}
RUN = digest(DESIGN)


def mirror_coefficient(c):
    """Mirror q and q^N together, preserving the forward coefficient twist."""
    c = FM(c)
    def substitute(p):
        return sum((FM(a(M=1/M))*tm**(-i) for i,a in enumerate(p.list())),FM(0))
    return substitute(c.numerator())/substitute(c.denominator())


def compute(path):
    store = Store(path)
    fusion_rules()
    store.put(RUN, 'input', 0, DESIGN)
    store.event(RUN, 'attempt', commit=subprocess.check_output(
        ['git', 'rev-parse', 'HEAD'], cwd=ROOT, text=True).strip(),
        sources={name: hashlib.sha256((Path(__file__).parent/name).read_bytes()).hexdigest()
                 for name in ('twist52_pipeline.py', 'figure_eight_pipeline.py',
                              'trefoil_pipeline.py', 'fusion_tangle.py', 'skein_store.py',
                              'le_geometry.py', 'slide_geometry.py', 'graph_bracket.py',
                              'quantum_longitude.py', 'geometry_certificate.py',
                              'basis_geometry.py', 'bracket_first_jet.py')})
    import snappy
    diagram = snappy.Link(project_pd(knot(7,5)[0]))
    diagram.simplify('global')
    identified = list(map(str, diagram.exterior().identify()))
    assert '5_2(0,0)' in identified and len(diagram.crossings) == 5
    store.put(RUN, 'geometry', 'identification',
              {'identified': identified, 'simplified_crossings': 5})
    # Establish handedness from the ordinary Jones polynomial, without using
    # the stored recurrence or searching coordinate transformations for a fit.
    points = knot(7,5)[0]
    ordinary_bracket = bracket([as_curve(points)])
    writhe = product_jet(points,0)[1](x=-2,y=-2)/6
    assert writhe in ZZ
    ordinary = (sum(K(c)*t**e for e,c in ambient(ordinary_bracket).items())
                *(-K(t)**3)**(-int(writhe))/(-K(t)**2-K(t)**-2))
    expected = t**-4-t**-8+2*t**-12-t**-16+t**-20-t**-24
    assert ordinary == expected(t=1/t)
    store.put(RUN,'geometry','handedness',
              {'writhe':int(writhe),'geometric_J2':str(ordinary),
               'stored_convention_J2':str(expected),
               'mirror_transport_required':True})
    start = time.time()
    left, right = slide(7,5)
    curves = {'left': left, 'right': right,
              'U': peripheral(7,5,0)[0], 'V': peripheral(7,5,1)[0]}
    for name, curve in curves.items():
        store.put(RUN, 'geometry', name, certify_polygon(curve))
    values = {}

    def evaluate(name, j):
        curve = curves[name]
        spec = compile_curves([as_curve(curve)]+basis(j))
        key = digest(spec)
        store.put(key, 'diagram', 0, spec)
        store.put(RUN, 'diagram', '%s:%s' % (name,j), {'hash': key})
        result, task, reused = reconstruct(spec, store)
        value = polynomial(result)
        store.put(RUN, 'reconstruction', '%s:%s' % (name,j), {'task': task})
        direct = from_bracket(bracket([as_curve(curve)]+basis(j)))
        if value != direct:
            raise ArithmeticError('independent exact bracket mismatch')
        values[name,j] = value
        print('reconstructed', name, j, 'degree', value.degree(), 'terms', len(result),
              'reused', reused, 'seconds', round(time.time()-start,2), flush=True)
        return value

    for name in ('U','V'):
        for j in range(4):
            evaluate(name,j)
    maximum_degree = max(p.degree() for p in values.values())
    rows = {}
    for j in range(maximum_degree-4+1):
        rows[4+j] = evaluate('right',j)-evaluate('left',j)
    reducer = SlideReducer(4,rows)
    raw = []
    framings = {}
    for s,name in enumerate(('U','V')):
        _, first = product_jet(curves[name],0)
        w = first(x=-2,y=-2)/6
        assert w in ZZ
        framings[name] = int(w+s)
        raw.append(reducer.columns([values[name,j] for j in range(4)])
                   *(-K(t)**3)**(-int(w+s)))
    D = oriented_longitude(*raw,trace_sign=-1,boundary_sign=-1)
    inverse = raw[0].apply_map(lambda c: eigenvalue_extension(c,-1))-D
    for A,B,sign in ((D,inverse,-1),(inverse,D,1)):
        assert matrix(FM,4,4,lambda i,j:
                      semilinear_apply(A,B.column(j),sign)[i]) == identity_matrix(FM,4)
    geometric_D, geometric_inverse = D,inverse
    D = D.apply_map(mirror_coefficient)
    inverse = inverse.apply_map(mirror_coefficient)
    for A,B,sign in ((D,inverse,-1),(inverse,D,1)):
        assert matrix(FM,4,4,lambda i,j:
                      semilinear_apply(A,B.column(j),sign)[i]) == identity_matrix(FM,4)
    E = D/(-(tm**-2*M-tm**2/M)/(M-1/M))
    sys.path.insert(0,str(ROOT/'aj'))
    from opstore import OpStore
    u,meta = OpStore().best('5_2','A')
    if u is None:
        raise ValueError('no stored 5_2 operator')
    coefficients = [sum((FM(c)*tm**(-4*(e-j))*M**(2*j)
                        for (b,j,e),c in u.items() if b==i),FM(0))
                    for i in range(meta['ord']+1)]
    v = vector(FM,[1,0,0,0]); orbit = [v]
    for j in range(meta['ord']):
        orbit.append(semilinear_apply(E,orbit[-1],-1))
    residual = sum((c*w for c,w in zip(coefficients,orbit)),vector(FM,[0]*4))
    print('stored operator residual zero:',not any(residual),flush=True)
    relation,C = cyclic_relation(E)
    P = PolynomialRing(FM,'L'); L = P.gen()
    specialized = sum(FM(c(t=-1))*L**j for j,c in enumerate(relation))
    record = {'design':DESIGN,'surface_framing_exponents':framings,
        'slide_rows':{str(d):str(p) for d,p in rows.items()},
        'U':encode_matrix(raw[0]),'V':encode_matrix(raw[1]),
        'geometric_skein_D':encode_matrix(geometric_D),
        'geometric_skein_inverse':encode_matrix(geometric_inverse),
        'skein_D':encode_matrix(D),'skein_inverse':encode_matrix(inverse),
        'reduced_E':encode_matrix(E),'cyclic_basis':encode_matrix(C),
        'cyclic_determinant':str(C.det()),
        'peripheral_monic_coefficients':list(map(str,relation)),
        'minimum_peripheral_order':len(relation)-1,
        'specialized_peripheral_polynomial':str(specialized),
        'checks':['SnapPy complement identification and five crossings',
                  'polygon perturbations preserve embeddings',
                  'all reconstructed diagrams match independent exact bracket',
                  'CRT uniqueness from independent support and coefficient bounds',
                  'both full quantum semilinear inverse identities',
                  'first cyclic dependence checked exactly'],
        'jones_minimality_claimed':False}
    store.put(RUN,'matrix',0,record)
    print('Saved matrix',immutable_export('twist52_quantum_longitude',record),flush=True)
    comparison = stored_comparison(relation,'5_2',stored_operator=(u,meta))
    comparison.update(matrix_sha256=digest(record),
        direct_stored_polynomial_residual=list(map(str,residual)),
        direct_stored_polynomial_kills_empty_skein=not any(residual))
    store.put(RUN,'comparison',digest(comparison),comparison)
    print('Saved comparison',immutable_export('twist52_peripheral_comparison',comparison),flush=True)
    if any(residual):
        raise ArithmeticError('stored operator does not kill this quantum skein orbit')
    assert comparison['matches_peripheral_generator_up_to_coefficient_unit']
    store.event(RUN,'completed',elapsed_seconds=time.time()-start)
    print('PASS stored 5_2 operator kills empty-skein orbit exactly',flush=True)
    return record,comparison


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--db',type=Path,default=DEFAULT_DB)
    compute(parser.parse_args().db)

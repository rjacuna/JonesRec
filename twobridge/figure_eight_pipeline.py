"""Exact figure-eight quantum longitude and peripheral cyclic relation.

No Jones recurrence is used to construct the matrix. The stored operator is
loaded only after the slide and peripheral computations and exact checks.
sage -python twobridge/figure_eight_pipeline.py --compute
"""
import argparse
import hashlib
import json
import subprocess
import time
from pathlib import Path
from sage.all import matrix, vector, identity_matrix, PolynomialRing, ZZ
from skein_store import Store, digest
from fusion_tangle import compile_curves, fusion_rules
from le_geometry import as_curve, peripheral
from slide_geometry import slide
from basis_geometry import basis
from bracket_first_jet import product_jet
from graph_bracket import bracket
from quantum_longitude import (K, t, x, y, SlideReducer, from_bracket,
    oriented_longitude, FM, M, tm, semilinear_apply, eigenvalue_extension)
from trefoil_pipeline import reconstruct, polynomial, encode_matrix, ROOT, DEFAULT_DB

DESIGN = {'schema': 'figure-eight-relative-skein-v1', 'knot': '4_1',
    'presentation': [5, 3], 'basis': ['1', 'y', 'y^2'], 'rank': 3,
    'slide_insertions': ['1', 'y', 'y^2', 'y^3'],
    'q': 't^-4', 'meridian': 'x=-(M+M^-1)', 'boundary_sign': -1,
    'general_high_color_compression_implemented': False}
RUN = digest(DESIGN)


def immutable_export(kind, record):
    target = ROOT/'aj/data'/(kind+'_'+digest(record)[:16]+'.json')
    content = json.dumps(record, sort_keys=True, indent=2)+'\n'
    if target.exists():
        if target.read_text() != content:
            raise ValueError('immutable export conflict')
    else:
        with target.open('x') as handle:
            handle.write(content)
    return target


def cyclic_relation(E):
    """First exact dependence, with coefficient twist at every iterate."""
    rank = E.nrows()
    v = vector(FM, [1]+[0]*(rank-1))
    columns = [v]
    for d in range(1, rank+1):
        w = semilinear_apply(E, columns[-1], -1)
        C = matrix(FM, columns).transpose()
        if matrix(FM, columns+[w]).transpose().rank() == d:
            a = C.solve_right(w)
            assert C*a == w
            coefficients = list(-a)+[FM(1)]
            assert sum((coefficients[j]*columns[j] for j in range(d)),
                       vector(FM, [0]*rank))+w == 0
            return coefficients, C
        columns.append(w)
    raise ArithmeticError('finite-rank orbit has no relation')


def stored_comparison(coefficients, knot='4_1', stored_operator=None):
    import sys
    sys.path.insert(0, str(ROOT/'aj'))
    from opstore import OpStore
    u, meta = stored_operator if stored_operator is not None else OpStore().best(knot, 'A')
    if u is None:
        raise ValueError('no stored figure-eight Jones operator')
    # Store coordinate x=q^(N-1); the skein meridian is M^2=q^N.
    # This is the explicit conversion documented in aj/pretty.py.
    stored = [sum((FM(c)*tm**(-4*(e-j))*M**(2*j)
                   for (b, j, e), c in u.items() if b == i), FM(0))
              for i in range(meta['ord']+1)]
    monic = [c/stored[-1] for c in stored]
    matched = monic == coefficients
    return {'operator_revision': meta,
        'operator_coefficients_sha256': digest([[*k, c] for k, c in sorted(u.items())]),
        'substitution': 'q=t^-4, stored x=q^-1*M^2, E=reduced forward longitude',
        'stored_leading_coefficient': str(stored[-1]),
        'stored_monic_coefficients': list(map(str, monic)),
        'matches_peripheral_generator_up_to_coefficient_unit': matched,
        'stored_all_index_annihilation_from_matrix': matched}


def compute(path):
    store = Store(path)
    fusion_rules()
    store.put(RUN, 'input', 0, DESIGN)
    store.event(RUN, 'attempt', commit=subprocess.check_output(
        ['git', 'rev-parse', 'HEAD'], cwd=ROOT, text=True).strip(),
        sources={name: hashlib.sha256((Path(__file__).parent/name).read_bytes()).hexdigest()
                 for name in ('figure_eight_pipeline.py', 'trefoil_pipeline.py',
                              'fusion_tangle.py', 'skein_store.py')})
    start = time.time()
    left, right = slide(5, 3)
    curves = {'left': left, 'right': right,
              'U': peripheral(5, 3, 0)[0], 'V': peripheral(5, 3, 1)[0]}
    values = {}
    for name, curve in curves.items():
        # Peripheral insertions reach degree six, requiring the separately
        # evaluated fourth slide row. Multiplying a slide row by y is invalid.
        for j in range(4 if name in ('left', 'right') else 3):
            spec = compile_curves([as_curve(curve)]+basis(j))
            key = digest(spec)
            store.put(key, 'diagram', 0, spec)
            store.put(RUN, 'diagram', '%s:%s' % (name, j), {'hash': key})
            result, task, reused = reconstruct(spec, store)
            values[name, j] = polynomial(result)
            store.put(RUN, 'reconstruction', '%s:%s' % (name, j), {'task': task})
            direct = from_bracket(bracket([as_curve(curve)]+basis(j)))
            if values[name, j] != direct:
                raise ArithmeticError('independent bracket mismatch')
            print('reconstructed', name, j, 'terms', len(result),
                  'reused', reused, 'seconds', round(time.time()-start, 2), flush=True)
    rows = {3+j: values['right', j]-values['left', j] for j in range(4)}
    reducer = SlideReducer(3, rows)
    raw = []
    framings = {}
    for s, name in enumerate(('U', 'V')):
        _, first = product_jet(curves[name], 0)
        w = first(x=-2, y=-2)/6
        if w not in ZZ:
            raise ValueError('nonintegral writhe calibration')
        framings[name] = int(w+s)
        raw.append(reducer.columns([values[name, j] for j in range(3)])
                   *(-K(t)**3)**(-int(w+s)))
    D = oriented_longitude(*raw, trace_sign=-1, boundary_sign=-1)
    U = raw[0].apply_map(lambda c: eigenvalue_extension(c, -1))
    inverse = U-D
    for A, B, sign in ((D, inverse, -1), (inverse, D, 1)):
        assert matrix(FM, 3, 3, lambda i, j:
                      semilinear_apply(A, B.column(j), sign)[i]) == identity_matrix(FM, 3)
    ratio = -(tm**-2*M-tm**2/M)/(M-1/M)
    E = D/ratio
    coefficients, C = cyclic_relation(E)
    P = PolynomialRing(FM, 'L'); L = P.gen()
    classical = (L-1)*(L**2-(M**4-M**2-2-M**-2+M**-4)*L+1)
    specialized = sum(FM(c(t=-1))*L**j for j, c in enumerate(coefficients))
    assert specialized == classical
    record = {'design': DESIGN, 'slide_rows': {str(d): str(p) for d, p in rows.items()},
        'surface_framing_exponents': framings,
        'U': encode_matrix(raw[0]), 'V': encode_matrix(raw[1]),
        'skein_D': encode_matrix(D), 'skein_inverse': encode_matrix(inverse),
        'reduced_E': encode_matrix(E), 'cyclic_basis': encode_matrix(C),
        'cyclic_determinant': str(C.det()),
        'peripheral_monic_coefficients': list(map(str, coefficients)),
        'minimum_peripheral_order': len(coefficients)-1,
        'specialized_peripheral_polynomial': str(specialized),
        'checks': ['all fourteen diagrams agree with independent exact bracket',
                   'CRT uniqueness from independent support and coefficient bounds',
                   'both full quantum semilinear inverse identities',
                   'first cyclic dependence checked exactly',
                   'classical figure-eight boundary polynomial'],
        'jones_minimality_claimed': False}
    store.put(RUN, 'matrix', 0, record)
    target = immutable_export('figure_eight_quantum_longitude', record)
    print('Saved matrix', target, flush=True)
    comparison = stored_comparison(coefficients)
    comparison['matrix_sha256'] = digest(record)
    store.put(RUN, 'comparison', digest(comparison), comparison)
    print('Stored comparison', json.dumps(comparison, sort_keys=True), flush=True)
    print('Saved comparison', immutable_export('figure_eight_peripheral_comparison', comparison), flush=True)
    store.event(RUN, 'completed', elapsed_seconds=time.time()-start)
    return record, comparison


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--db', type=Path, default=DEFAULT_DB)
    parser.add_argument('--compute', action='store_true')
    args = parser.parse_args()
    compute(args.db)

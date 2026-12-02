"""Resumable, exact trefoil relative-skein/CRT/longitude prototype.

sage -python twobridge/trefoil_pipeline.py --compute --check
sage -python twobridge/trefoil_pipeline.py --check

The fusion front end uses the existing KL rules, then lowers elementary
channels to a shared TL connectivity frontier. It is not yet a general
high-color compressed F-move evaluator. No stored Jones recurrence is input.
"""
import argparse
import hashlib
import json
import subprocess
import time
from pathlib import Path
from sage.all import QQ, ZZ, GF, PolynomialRing, matrix, next_prime, identity_matrix
from skein_store import Store, digest
from fusion_tangle import compile_curves, contract, fusion_rules, chebyshev
from le_geometry import as_curve, peripheral
from slide_geometry import slide
from basis_geometry import basis
from bracket_first_jet import product_jet
from quantum_longitude import (Y, K, t, x, y, SlideReducer, from_bracket,
                              oriented_longitude, FM, M, tm, semilinear_apply,
                              eigenvalue_extension)
from graph_bracket import bracket

ROOT = Path(__file__).resolve().parents[1]
DEFAULT_DB = ROOT/'out/skein_longitude.sqlite'
DESIGN = {'schema': 'trefoil-relative-skein-v3', 'knot': '3_1', 'presentation': [3, 1],
          'basis': ['S_0(y)', 'S_1(y)'], 'rank': 2, 'q': 't^-4',
          'meridian': 'x=-(M+M^-1)', 'boundary_sign': -1,
          'longitude_orientation': 'determined by b(3,1) peripheral geometry; not inferred from knot name',
          'framing': 'peripheral (1,s) evaluator surface framing -s',
          'general_high_color_compression_implemented': False}
RUN = digest(DESIGN)


def inputs(store):
    a, b = slide(3, 1)
    curves = {'left': a, 'right': b,
              'U': peripheral(3, 1, 0)[0], 'V': peripheral(3, 1, 1)[0]}
    result = {}
    for name, curve in curves.items():
        for j in range(2):
            spec = compile_curves([as_curve(curve)]+basis(j))
            key = digest(spec)
            store.put(key, 'diagram', 0, spec)
            store.put(RUN, 'diagram', '%s:%s' % (name, j), {'hash': key})
            result[name, j] = spec
    return result, curves


def modular_polynomial(spec, p, store):
    """Interpolate a proven Laurent band; verify at two unused t values."""
    task = digest({'diagram': digest(spec), 'prime': int(p), 'stage': 'interpolate-v1'})
    existing = store.get(task, 'result', 0)
    if existing is not None:
        return existing, task, True
    F = GF(p)
    lo, hi = spec['t_band']
    count = hi-lo+1
    points = []
    n = 1
    while len(points) < count+2:
        a = F(n)
        if not a:
            raise ValueError('prime too small for interpolation band')
        if a**4+1:  # elementary fusion-projector denominator
            points.append(a)
        n += 1
    values = []
    dependencies = []
    for a in points:
        value, key, reused = contract(spec, F, a, store)
        # Meridian identification x'=x occurs AFTER retaining relative output.
        merged = {}
        for (i, j, k), c in value.dict().items():
            merged[i+j, k] = merged.get((i+j, k), F(0))+c
        values.append({m: c for m, c in merged.items() if c})
        dependencies.append(key)
    support = sorted(set().union(*(set(v) for v in values[:count])))
    V = matrix(F, [[a**i for i in range(count)] for a in points[:count]])
    B = matrix(F, [[value.get(m, F(0))*a**(-lo) for m in support]
                   for a, value in zip(points[:count], values[:count])])
    coefficients = V.solve_right(B)
    result = [[i+lo, *m, int(coefficients[i, j])]
              for i in range(count) for j, m in enumerate(support) if coefficients[i, j]]
    for a, value in zip(points[count:], values[count:]):
        predicted = {}
        for e, j, k, c in result:
            predicted[j, k] = predicted.get((j, k), F(0))+F(c)*a**e
        if {m: c for m, c in predicted.items() if c} != value:
            raise ValueError('held-out interpolation mismatch')
    store.put(task, 'result', 0, result)
    store.put(task, 'verification', 'interpolation',
              {'proven_t_band': [lo, hi], 'fit_points': count, 'holdout_points': 2,
               'evaluation_tasks': dependencies})
    return result, task, False


def reconstruct(spec, store, stop_after_primes=None):
    task = digest({'diagram': digest(spec), 'stage': 'integer-crt-v1'})
    old = store.get(task, 'result', 0)
    if old is not None:
        return old, task, True
    bound = int(spec['integer_coefficient_bound'])
    modulus, coefficients, records = 1, {}, []
    p = ZZ(2**30)
    checkpoints = store.slots(task, 'crt')
    if checkpoints:
        latest = store.get(task, 'crt', max(map(int, checkpoints)))
        modulus = int(latest['modulus'])
        records = latest['sources']
        coefficients = {tuple(row[:3]): int(row[3]) for row in latest['coefficients']}
        if modulus != int(__import__('math').prod(r['prime'] for r in records)):
            raise ValueError('inconsistent CRT checkpoint modulus')
        if any(store.get(r['task'], 'result', 0) is None for r in records):
            raise ValueError('incomplete CRT checkpoint dependencies')
        p = ZZ(records[-1]['prime'])
    performed = 0
    while modulus <= 2*bound:
        p = next_prime(p)
        residue, source, reused = modular_polynomial(spec, p, store)
        r = {tuple(row[:3]): int(row[3]) for row in residue}
        # Union supports: a coefficient vanishing modulo one prime is not absent.
        inverse = pow(modulus, -1, int(p))
        coefficients = {m: coefficients.get(m, 0)+modulus*((r.get(m, 0)-coefficients.get(m, 0))*inverse % int(p))
                        for m in set(coefficients) | set(r)}
        modulus *= int(p)
        records.append({'prime': int(p), 'task': source})
        store.put(task, 'crt', len(records),
                  {'modulus': str(modulus), 'sources': records,
                   'coefficients': [[*m, str(c)] for m, c in sorted(coefficients.items())]})
        performed += 1
        if stop_after_primes is not None and performed >= stop_after_primes:
            raise InterruptedError('intentional interruption after durable CRT checkpoint')
    result = [[*m, int(c-modulus if c > modulus//2 else c)]
              for m, c in sorted(coefficients.items()) if c]
    if any(abs(row[-1]) > bound for row in result):
        raise ValueError('CRT lift exceeds independent coefficient bound')
    for record in records:
        r = store.get(record['task'], 'result', 0)
        actual = {tuple(row[:3]): row[-1] % record['prime'] for row in result if row[-1] % record['prime']}
        if actual != {tuple(row[:3]): row[-1] for row in r}:
            raise ValueError('lift fails reduction to a stored residue')
    store.put(task, 'result', 0, result)
    store.put(task, 'verification', 'crt',
              {'coefficient_bound': str(bound), 'modulus': str(modulus),
               'modulus_exceeds_twice_bound': True, 'sources': records,
               'all_residues_checked': True})
    return result, task, False


def polynomial(record):
    return Y(sum(K(t)**e*K(x)**j*y**k*c for e, j, k, c in record))


def encode_rat(c):
    """Canonical exact strings in named Sage rings; no floats or pickle."""
    return str(c)


def encode_matrix(A):
    return [[encode_rat(c) for c in row] for row in A.rows()]


def assemble(values, curves):
    rows = {2+j: values['right', j]-values['left', j] for j in range(2)}
    reducer = SlideReducer(2, rows)
    # S_0=1, S_1=y. Higher annular basis changes are tested separately.
    assert chebyshev(0) == [1] and chebyshev(1) == [0, 1]
    raw = []
    for s, name in enumerate(('U', 'V')):
        p0, p1 = product_jet(curves[name], 0)
        w = p1(x=-2, y=-2)/6
        if w not in ZZ:
            raise ValueError('nonintegral writhe calibration')
        raw.append(reducer.columns([values[name, j] for j in range(2)]) * (-K(t)**3)**(-int(w+s)))
    D = oriented_longitude(*raw, trace_sign=-1, boundary_sign=-1)
    # From U=D+T and tV=mu D+mu^-1 T, T=U-D.
    Uext = raw[0].apply_map(lambda c: eigenvalue_extension(c, -1))
    T = Uext-D
    # D sigma and T sigma^-1 are inverses over Q(t,M), for all t.
    DT = matrix(FM, 2, 2, lambda i, j: semilinear_apply(D, T.column(j), -1)[i])
    TD = matrix(FM, 2, 2, lambda i, j: semilinear_apply(T, D.column(j), 1)[i])
    if DT != identity_matrix(FM, 2) or TD != identity_matrix(FM, 2):
        raise ValueError('full quantum semilinear inverse identity failed')
    ratio = -(tm**-2*M-tm**2/M)/(M-1/M)
    E = D/ratio
    return rows, raw, D, T, E


def jet_record(A, order):
    variable = t if A.base_ring() == K else tm
    return [[[str(c.derivative(variable, n)(t=-1)/ZZ(n).factorial()) for n in range(order+1)]
             for c in row] for row in A.rows()]


def compute(path):
    reference = True
    store = Store(path)
    store.put(RUN, 'input', 0, DESIGN)
    revision = subprocess.check_output(['git', 'rev-parse', 'HEAD'], cwd=ROOT, text=True).strip()
    sources = {name: hashlib.sha256((Path(__file__).parent/name).read_bytes()).hexdigest()
               for name in ('trefoil_pipeline.py', 'fusion_tangle.py', 'skein_store.py')}
    store.event(RUN, 'attempt', commit=revision, sources=sources)
    st = time.time()
    specs, curves = inputs(store)
    values = {}
    for key, spec in specs.items():
        result, task, reused = reconstruct(spec, store)
        values[key] = polynomial(result)
        store.put(RUN, 'reconstruction', '%s:%s' % key, {'task': task})
        if reference:
            direct = from_bracket(bracket([as_curve(curves[key[0]])]+basis(key[1])))
            if direct != values[key]:
                raise ValueError('independent exact-reference mismatch: %s' % (key,))
        print('reconstructed', key, 'terms', len(result), 'reused', reused,
              'seconds', round(time.time()-st, 2), flush=True)
    rows, raw, D, T, E = assemble(values, curves)
    record = {'design': DESIGN, 'slide_rows': {str(d): str(p) for d, p in rows.items()},
              'U': encode_matrix(raw[0]), 'V': encode_matrix(raw[1]),
              'skein_D': encode_matrix(D), 'skein_T': encode_matrix(T),
              'reduced_E': encode_matrix(E),
              'checks': ['both full quantum semilinear inverse identities',
                         'CRT uniqueness from independent coefficient bound',
                         'all eight diagrams match independent exact bracket'],
              'full_oriented_action_verified': True,
              'exact_relative_peripheral_columns_verified': reference}
    store.put(RUN, 'matrix', 0, record)
    for order in range(3):
        store.put(RUN, 'milestone', order,
                  {'variable': 'h=t+1', 'modulus': 'h^%d' % (order+1),
                   'U': jet_record(raw[0], order), 'V': jet_record(raw[1], order),
                   'D': jet_record(D, order), 'E': jet_record(E, order),
                   'source': digest(record), 'scope': 'full verified quantum action truncated at the stated order'})
    # Preserve and explicitly correct the development record with wrong framing.
    old_design = dict(DESIGN, schema='trefoil-relative-skein-v2')
    old_run = digest(old_design)
    if store.get(old_run, 'matrix', 0) is not None:
        store.put(old_run, 'verification', 'framing-correction',
                  {'passed': False, 'reason': 'framing exponent had opposite sign; inverse identity fails',
                   'superseded_by': RUN, 'exact_unframed_diagram_reconstructions_remain_valid': True})
    first_run = digest(dict(DESIGN, schema='trefoil-relative-skein-v1'))
    if store.get(first_run, 'input', 0) is not None:
        store.put(first_run, 'verification', 'graph-input-correction',
                  {'passed': False, 'reason': 'compiler reused a local variable and emitted an empty graph',
                   'superseded_by': RUN, 'completed_matrix_existed': False})
    target = ROOT/'aj/data'/('trefoil_quantum_longitude_'+digest(record)[:16]+'.json')
    content = json.dumps(record, sort_keys=True, indent=2)+'\n'
    if target.exists() and target.read_text() != content:
        raise ValueError('immutable export conflict')
    if not target.exists():
        with target.open('x') as handle:
            handle.write(content)
    print('Saved immutable matrix export', target, flush=True)
    store.event(RUN, 'completed', elapsed_seconds=time.time()-st)
    return record


def check(path):
    store = Store(path)
    record = store.get(RUN, 'matrix', 0)
    if record is None:
        raise ValueError('no completed trefoil matrix')
    specs, curves = inputs(store)
    values = {}
    for key, spec in specs.items():
        result, task, reused = reconstruct(spec, store)
        if not reused:
            raise ValueError('check found missing reconstruction')
        values[key] = polynomial(result)
        assert values[key] == from_bracket(bracket([as_curve(curves[key[0]])]+basis(key[1])))
    rows, raw, D, T, E = assemble(values, curves)
    assert record['U'] == encode_matrix(raw[0]) and record['V'] == encode_matrix(raw[1])
    # The classical b(3,1) geometry has longitude eigenvalues 1 and -M^-6;
    # negative-trace skein D has the opposite signs.
    Z = PolynomialRing(FM, 'L'); L = Z.gen()
    classical = D.apply_map(lambda c: FM(c(t=-1)))
    assert classical.charpoly('L') == (L+1)*(L-M**-6)
    for order in range(3):
        milestone = store.get(RUN, 'milestone', order)
        assert milestone['U'] == jet_record(raw[0], order)
        assert milestone['V'] == jet_record(raw[1], order)
        assert milestone['D'] == jet_record(D, order)
        assert milestone['E'] == jet_record(E, order)
    print('PASS trefoil exact relative columns, independent full-bracket reference, '
          'both full quantum inverse identities, classical longitude polynomial, and orders 0,1,2', flush=True)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--db', type=Path, default=DEFAULT_DB)
    parser.add_argument('--compute', action='store_true')
    parser.add_argument('--check', action='store_true')
    args = parser.parse_args()
    if args.compute:
        compute(args.db)
    if args.check or not args.compute:
        check(args.db)

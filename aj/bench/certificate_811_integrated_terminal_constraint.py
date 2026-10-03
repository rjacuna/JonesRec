"""Actual k2=n terminal-source constraints from its diagonal color law.

The saved 44-to16 embedding is a pointwise identity of the actual finite
k1 source.  Its diagonal color defect therefore kills that actual source.
This producer computes an exact kernel embedding and replays both original
face transports.  It retains the pre-product guards and does not infer an
all-index source theorem, a target zero, or state independence from algebra.
"""
import json, sys, time
from pathlib import Path
ROOT = Path(__file__).resolve().parents[2]
sys.path[:0] = [str(ROOT / 'aj'), str(ROOT / 'aj/bench')]
from sage.all import GF, load, save, matrix, vector
from certificate_811_local import OUT


def main():
    start = time.perf_counter()
    source = load(str(OUT / 'actual_integrated_first_affine56.sobj'))
    face = load(str(OUT / 'actual_integrated_second_face_sources.sobj'))
    terminal = load(str(OUT / 'actual_integrated_second_terminal_relations.sobj'))
    K = terminal['field']; v, N, Y, Z = map(K, K.ring().gens())

    def substitute(f, xs):
        den = f.denominator()(*xs)
        if not den:
            raise ArithmeticError('identically zero original terminal guard')
        return K(f.numerator()(*xs)) / den

    def shift(f, d):
        return substitute(f, [v, v*N if d == 3 else N, Y,
                              v**2*Z if d == 2 else Z])

    E = terminal['physical44_embedding']
    keep = list(terminal['retained_indices'])
    original_guards = {str(d): [f.denominator() for f in M.list() if f]
                       for d, M in face['terminal_transports'].items()}
    stages = []
    for stage in range(16):
        transports = {}; defects = {}; rows = []
        for d, M in face['terminal_transports'].items():
            ME = M*E
            T = ME.matrix_from_rows(keep)
            H = ME-E.apply_map(lambda f: shift(f, d))*T
            transports[d] = T; defects[d] = H
            # Only diagonal-color constraints have the full k3<=n scope.
            # A third-index defect would supply a relation only at k3<n and
            # cannot be used here to eliminate a coordinate at the endpoint.
            if d == 3: rows += [row for row in H.rows() if any(row)]
        if not rows:
            print(json.dumps(dict(stage=stage, color_stable=True,
                                  k3_stable=not any(defects[2].list()),
                                  terminal_states=E.ncols())), flush=True)
            break
        H = matrix(K, rows)
        rowpiv = list(H.transpose().pivots())
        basis = H.matrix_from_rows(rowpiv)
        piv = list(basis.pivots())
        pivot = basis.matrix_from_columns(piv)
        inverse = pivot.inverse()
        G = inverse*basis
        if (inverse*pivot != matrix.identity(K, len(piv)) or
                pivot*inverse != matrix.identity(K, len(piv)) or
                H.matrix_from_columns(piv)*G != H):
            raise ArithmeticError('exact defect-generator coverage failed')
        free = [j for j in range(E.ncols()) if j not in piv]
        Q = matrix(K, E.ncols(), len(free))
        for j, k in enumerate(free): Q[k, j] = 1
        for j, k in enumerate(piv): Q[k, :] = -G.matrix_from_columns(free).row(j)
        if any((G*Q).list()) or any((H*Q).list()):
            raise ArithmeticError('actual terminal defect kernel failed')
        rec = dict(stage=stage, original_states=E.ncols(),
                   exact_constraint_rank=len(piv), reduced_states=len(free),
                   pivot_rows=rowpiv, pivot_columns=piv,
                   relation_source='diagonal_color_defect',
                   source_scope='all natural n and k3<=n with original guards',
                   exact_inverse_and_full_generator_coverage=True)
        stages.append(dict(report=rec, physical44_embedding_before=E,
                           physical44_retained_indices_before=keep,
                           provisional_transports=transports, defects=defects,
                           generator=G, pivot=pivot, pivot_inverse=inverse,
                           elimination_embedding=Q,
                           generator_original_guards=[f.denominator() for A in [E,pivot,inverse,G,Q]
                                                      for f in A.list() if f]))
        E = E*Q; keep = [keep[j] for j in free]
        print(json.dumps(rec), flush=True)
    else:
        raise ArithmeticError('terminal actual-source constraints did not stabilize')

    if E.matrix_from_rows(keep) != matrix.identity(K, E.ncols()):
        raise ArithmeticError('terminal retained-source readout is not identity')
    readout = E.row(0)
    reachable = {i for i,f in enumerate(readout) if f}
    while True:
        expanded = reachable | {j for i in reachable for T in transports.values()
                                 for j in range(E.ncols()) if T[i,j]}
        if expanded == reachable: break
        reachable = expanded
    reachable = sorted(reachable)
    readout_transports = {d:T.matrix_from_rows_and_columns(reachable,reachable)
                         for d,T in transports.items()}
    F = GF(1000003); fv = F(4); checks = []

    def ev(f, n, k3):
        xs = [fv, fv**n, F(1), fv**(2*k3)]
        den = f.denominator().change_ring(F)(*xs)
        if not den:
            raise ArithmeticError(('terminal actual-source guard fails', n, k3, str(f.denominator())))
        return F(f.numerator().change_ring(F)(*xs))/den

    states = {}
    for r in source['actual_source_states']:
        if r['k2'] != r['n']: continue
        n, k3 = r['n'], r['k3']
        actual = vector(F, list(r['state'][:40])+list(r['state'][52:56]))
        reduced = vector(F, [actual[i] for i in keep])
        if E.apply_map(lambda f: ev(f, n, k3)).change_ring(F)*reduced != actual:
            raise ArithmeticError(('terminal exact constraint fails on actual source', n, k3))
        states[n, k3] = reduced
        checks.append(dict(n=n, k3=k3, source_reconstruction=True))
    shiftchecks = 0
    for (n, k3), actual in states.items():
        for d, T in transports.items():
            nxt = (n+1, k3) if d == 3 else (n, k3+1)
            if d == 2 and k3 >= n: continue
            if nxt not in states: continue
            if T.apply_map(lambda f: ev(f, n, k3)).change_ring(F)*actual != states[nxt]:
                raise ArithmeticError(('terminal reduced actual shift mismatch', n, k3, d))
            shiftchecks += 1

    def pol(p):
        return [[list(map(int, e)), str(c.numerator()), str(c.denominator())]
                for e, c in p.dict().items()]
    def frac(f):
        return dict(numerator=pol(f.numerator()), denominator=pol(f.denominator()))
    def mat(A):
        return dict(rows=A.nrows(), columns=A.ncols(),
                    entries=[[frac(f) for f in row] for row in A.rows()])

    guards = []
    for st in stages:
        guards += st['generator_original_guards']
    guards += [f.denominator() for f in E.list() if f]
    added_factors = sorted({p for den in guards for p, m in den.factor()}, key=str)
    def natural_guard_witness(p):
        # n=k3+t with t,k3 natural.  Exponents become
        # a+b*t+(b+2*c)*k3.  A strict constant gap and nonnegative
        # two slopes give one unique largest Laurent exponent for every
        # actual index pair, even at n=k3=0.  This is a sufficient
        # characteristic-zero guard witness, not a finite sample test.
        terms = list(p.dict().items())
        for exponent, coefficient in terms:
            exponent = tuple(map(int, exponent))
            a,b,y,c = map(int, exponent)
            if y: continue
            if all(not ey and a>aa and b>=bb and b+2*c>=bb+2*cc
                   for (aa,bb,ey,cc), z in terms if (aa,bb,ey,cc) != exponent):
                return dict(proved_by_unique_dominant_exponent=True,
                            dominant_exponent=list(exponent),
                            dominant_coefficient=str(coefficient),
                            index_cone='n=k3+t; k3,t natural')
        return dict(proved_by_unique_dominant_exponent=False)
    added_guard_records = [dict(factor=str(p), witness=natural_guard_witness(p))
                           for p in added_factors]
    factors = list(map(str, added_factors))
    report = dict(status='actual_terminal_source_color_defect_constraints_replayed',
                  original_pointwise_states=16, stable_terminal_states=E.ncols(),
                  readout_invariant_terminal_states=len(reachable),
                  readout_invariant_indices=reachable,
                  exact_char0_source_constraint_stages=[s['report'] for s in stages],
                  diagonal_color_transport_stability=True,
                  original_terminal_transport_stability=not any(defects[2].list()),
                  third_index_endpoint_extension_not_inferred=True,
                  actual_source_reconstruction_checks=len(checks),
                  actual_guarded_source_shift_checks=shiftchecks,
                  all_added_guard_factors=factors,
                  added_guard_witnesses=added_guard_records,
                  all_added_guards_have_Nat_cone_witness=all(r['witness']['proved_by_unique_dominant_exponent'] for r in added_guard_records),
                  source_constraint_scope='k3<=n for diagonal color; k3<n for third-index shift; original source embedding at both colors',
                  diagonal_color_order='color n to n+1 at old k2=n, then strict k2 shift to n+1',
                  singular_endpoint_index_matrix_not_evaluated=True,
                  coefficient_algebra_characteristic_zero=True,
                  source_checks_specialized_only=True,
                  kernel_source_and_all_index_guard_binding_complete=False,
                  target_zero_not_claimed=True, ann_all_proved=False,
                  seconds=time.perf_counter()-start)
    save(dict(field=K, stages=stages, physical44_embedding=E,
              retained_indices=keep, reduced_transports=transports,
              actual_readout_row=readout, readout_invariant_indices=reachable,
              readout_invariant_transports=readout_transports,
              final_stability_defects=defects,
              original_terminal_transport_guards=original_guards,
              source_checks=checks, report=report),
         str(OUT / 'actual_integrated_terminal_constraint.sobj'))
    portable = dict(schema='actual.terminal.source.color.constraint.v1',
                    variables=list(map(str, K.ring().gens())),
                    physical44_embedding=mat(E), retained_indices=keep,
                    actual_readout_row=[frac(f) for f in readout],
                    readout_invariant_indices=reachable,
                    readout_invariant_transports={str(d):mat(T) for d,T in readout_transports.items()},
                    reduced_transports={str(d): mat(T) for d, T in transports.items()},
                    final_stability_defects={str(d): mat(T) for d, T in defects.items()},
                    stages=[dict(report=s['report'], generator=mat(s['generator']),
                                 pivot=mat(s['pivot']), pivot_inverse=mat(s['pivot_inverse']),
                                 elimination_embedding=mat(s['elimination_embedding']),
                                 original_guard_polynomials=[pol(p) for p in s['generator_original_guards']])
                            for s in stages],
                    original_terminal_transport_guards={d:[pol(p) for p in ps]
                                                         for d,ps in original_guards.items()},
                    added_guard_factors=[dict(polynomial=pol(p), witness=natural_guard_witness(p))
                                         for p in added_factors],
                    report=report)
    (OUT / 'actual_integrated_terminal_constraint.json').write_text(
        json.dumps(portable, separators=(',', ':'))+'\n')
    print(json.dumps(report), flush=True)


if __name__ == '__main__': main()

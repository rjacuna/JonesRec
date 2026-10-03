"""Compact original second-face source images and selected-row guard circuits.

The lower32 image is pointwise in the real first-index integrand. The
terminal12 image additionally uses a genuine diagonal-color finite source
constraint; that source theorem is explicitly retained as unfinished.
No singular second-index endpoint matrix is evaluated separately.
"""
import argparse, hashlib, json, sys, time
from pathlib import Path
ROOT = Path(__file__).resolve().parents[2]
sys.path[:0] = [str(ROOT / 'aj'), str(ROOT / 'aj/bench')]
from sage.all import QQ, PolynomialRing, load, matrix
from certificate_811_local import OUT


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--selected-row', type=int, default=3)
    args = ap.parse_args(); start = time.perf_counter()
    names = ['actual_integrated_second_lower_relations.sobj',
             'actual_integrated_second_terminal_relations.sobj',
             'actual_integrated_terminal_constraint.sobj',
             'actual_integrated_first_affine56.sobj',
             'actual_integrated_second_face_sources.sobj']
    paths = [OUT / name for name in names]
    lower, terminal, stable, first, faces = [load(str(p)) for p in paths]
    selectedpath = OUT / 'actual_integrated_third_selected_primitive_recipe_char0_rows4.json'
    selected = json.loads(selectedpath.read_text()); paths.append(selectedpath)
    row = selected['selected_moment_rows'][args.selected_row]
    P = PolynomialRing(QQ, ['v', 'N', 'X1', 'X2', 'X3'])
    G = P.fraction_field(); v, N, X, Y, Z = map(G, P.gens())
    def scalar(f):
        f = lower['field'](f)
        def poly(p):
            return sum((G(c)*v**a*N**b*Y**y*Z**z
                        for (a,b,y,z),c in p.dict().items()), G(0))
        return poly(f.numerator())/poly(f.denominator())
    def integrand(f):
        def poly(p):
            return sum((scalar(c)*X**i for i,c in enumerate(p.list())), G(0))
        return poly(f.numerator())/poly(f.denominator())
    def terms(p):
        return [[list(map(int,e)),str(c.numerator()),str(c.denominator())]
                for e,c in sorted(p.dict().items())]
    factor_cache = {}
    def factor(p):
        if p not in factor_cache:
            fact = p.factor(); unit = QQ(fact.unit()); rebuilt = P(unit); records = []
            for a,m in fact:
                rebuilt *= a**m; records.append(dict(polynomial=terms(a),multiplicity=int(m)))
            if rebuilt != p: raise ArithmeticError('original face denominator factors do not reconstruct')
            factor_cache[p] = dict(unit_numerator=str(unit.numerator()),
                                   unit_denominator=str(unit.denominator()),factors=records)
        return factor_cache[p]
    def pair(f):
        f = G(f)
        return dict(numerator=terms(f.numerator()),denominator=terms(f.denominator()),
                    exact_denominator_factor_recipe=factor(f.denominator()))
    def sparse(A, convert=scalar):
        return dict(rows=A.nrows(),columns=A.ncols(),entries=[
            dict(row=i,column=j,**pair(convert(A[i,j])))
            for i in range(A.nrows()) for j in range(A.ncols()) if A[i,j]])
    def dense(A, convert=integrand):
        return [[pair(convert(f)) for f in r] for r in A.rows()]
    El = lower['physical44_embedding'].apply_map(scalar).change_ring(G)
    keep = list(map(int,lower['retained_indices']))
    compact = matrix(G,44,32)
    for j,i in enumerate(keep): compact[i,j] = 1
    C = v**6*N**4-1; T = v**4*N**2-1
    recipes = [(3,[(1,-1),(2,v**4*N**2/C)]),
               (8,[(5,-1),(7,v**4*N**2/C)]),
               (9,[(6,-C/(v**2*N**2*T)),(7,v**2/T)])]
    for group, cs in recipes:
        for t in range(4):
            for old,c in cs: compact[4*group+t,keep.index(4*old+t)] = c
    if El != compact: raise ArithmeticError('literal El differs from actual negative-face compact relations')
    mapped = lower['mapped_first_integrand_rows']; point = lower['pointwise_embedding']; piv = lower['pivot_indices']
    if point.change_ring(mapped.base_ring())*mapped.matrix_from_rows(piv) != mapped:
        raise ArithmeticError('literal lower pointwise integrand reconstruction fails')
    tmapped = terminal['mapped_first_integrand_rows']; tpoint = terminal['pointwise_embedding']; tpiv = terminal['pivot_indices']
    if tpoint.change_ring(tmapped.base_ring())*tmapped.matrix_from_rows(tpiv) != tmapped:
        raise ArithmeticError('literal terminal pointwise integrand reconstruction fails')
    if len(stable['stages']) != 1: raise ArithmeticError('immutable terminal elimination stage changed')
    stage = stable['stages'][0]; Q = stage['elimination_embedding']; E16 = terminal['physical44_embedding']; E12 = stable['physical44_embedding']
    if E16*Q != E12 or any((stage['generator']*Q).list()):
        raise ArithmeticError('literal terminal16 to12 finite-constraint elimination fails')
    refs = sorted({entry['fraction_id'] for key,value in row.items()
                   if isinstance(value,list) and value and isinstance(value[0],dict) and 'fraction_id' in value[0]
                   for entry in value})
    catalog = selected['literal_coefficient_catalog']
    selected_catalog = [catalog[i] for i in refs]
    # These are denominator products as circuits, not a giant expanded LCM.
    # The original preproducts and shifted products remain separate guards.
    guard_circuits = [dict(fraction_id=i,
        unshifted=catalog[i]['exact_denominator_factor_recipe'],
        qX2_shift=dict(original_factor_recipe_fraction_id=i,exponent_map='(a,b,y,z)->(a+2*y,b,y,z)'),
        qX3_shift=dict(original_factor_recipe_fraction_id=i,exponent_map='(a,b,y,z)->(a+2*z,b,y,z)')) for i in refs]
    report = dict(schema='actual.second.face.source.and.selected.guard.recipe.v1',
        variables=list(P.variable_names()),sources=[dict(path=str(p),sha256=hashlib.sha256(p.read_bytes()).hexdigest()) for p in paths],
        lower=dict(source44_selectors=keep,original_embedding44x32=sparse(lower['physical44_embedding']),
            compact_dropped_group_relations=[dict(source44_group=g,retained_group_coefficients=[dict(group=i,coefficient=pair(c)) for i,c in cs]) for g,cs in recipes],
            negative_closed_embedding4x2=dense(lower['negative_closed_embedding']),
            original_first_integrand10x4=dense(lower['original_first_integrand_rows']),
            mapped_actual_first_integrand10x2=dense(mapped),pointwise_pivot_indices=list(map(int,piv)),
            pointwise_embedding10x7=sparse(point),
            finite_source_recipe='apply NegativeFace811.state_lower_face, the literal 10x4 incident basis, and the pointwise10x7 relation to each k1<=n summand; sum; child4 retained identically',
            exact_original_embedding_coordinate_replays=44*32,
            actual_source_kernel_binding_complete=False),
        terminal=dict(pointwise_source44_selectors=list(map(int,terminal['retained_indices'])),
            original_pointwise_embedding44x16=sparse(E16),
            negative_single_term_embedding4x2=dense(terminal['negative_single_term_embedding']),
            positive_middle_single_term_embedding4x2=sparse(terminal['positive_middle_single_term_embedding']),
            original_first_integrand10x4=dense(terminal['original_first_integrand_rows']),
            mapped_actual_first_integrand10x2=dense(tmapped),pointwise_pivot_indices=list(map(int,tpiv)),
            pointwise_embedding10x7=sparse(tpoint),
            stable_source44_selectors=list(map(int,stable['retained_indices'])),
            original_stable_embedding44x12=sparse(E12),
            actual_constraint_generator4x16=sparse(stage['generator']),
            finite_constraint_elimination16x12=sparse(Q),
            literal_diagonal_color_defect16=sparse(stage['defects'][3]),
            original_diagonal_color_source44_reference=dict(path=str(paths[4]),key='terminal_transports',direction=3,
                order='M2(v*N,N^2)*C44(v,N,N^2)',
                obligation='derive the actual first-integrated source44 color law; then both actual pointwise terminal16 images imply H*actualTerminal16=0'),
            original_generator_guards=[pair(scalar(f)) for f in stage['generator_original_guards']],
            pointwise16_source_recipe='actual k2=n negative and positive-middle channels have one readout term; apply their top/readout ratios to every real k1 summand and child',
            additional12_source_constraint_kernel_complete=False,
            pointwise16_does_not_imply_stable12_without_actual_finite_constraint=True),
        selected_primitive=dict(selected130_row=args.selected_row,row_recipe=row,literal_fraction_catalog=selected_catalog,
            source_coefficient_catalog_variables=selected['variables'],fraction_id_guard_circuits=guard_circuits,
            common_denominator_circuit='product of all referenced unshifted and qX2/qX3 denominator circuits, plus actual selected shape denominators and already-bound original M2/M3 denominators; retain rational units and multiplicities',
            literal_common_polynomial_not_expanded=True,
            coefficient_identity=selected['coefficient_identity'],finite_identity=selected['finite_identity'],
            canonical_upper_order='form Fl(qX2)*M2*Eu first; cancel rational product; only then evaluate X2=N^2',
            strict_source_domain='k2<n and k3<n for the original two source shifts; all-natural first summation index',
            source44_k2_kernel_commit='900c474',selected_primitive_kernel_binding_complete=False),
        characteristic_zero_coefficient_reconstruction=True,
        actual_finite_source_and_guard_kernel_instantiation_separately_required=True,
        independent_source_or_annihilation_premise=False,ann_all_proved=False,seconds=time.perf_counter()-start)
    path = OUT / ('actual_integrated_second_face_source_recipe_selected_row'+str(args.selected_row)+'.json')
    path.write_text(json.dumps(report,separators=(',',':'))+'\n')
    print(json.dumps(dict(path=str(path),bytes=path.stat().st_size,
        sha256=hashlib.sha256(path.read_bytes()).hexdigest(),selected_row=args.selected_row,
        lower44_embedding_replays=1408,terminal16_to12_replays=528,
        selected_literal_fraction_count=len(refs),seconds=report['seconds'])),flush=True)


if __name__ == '__main__': main()

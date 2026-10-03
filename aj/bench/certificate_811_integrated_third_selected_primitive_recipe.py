"""Literal selected130 third primitive and original actual k2 source recipes.

Export a bounded exact row pilot, retaining every original numerator,
denominator and true face selector. No source/recurrence premise is inferred.
"""
import argparse,hashlib,json,sys,time
from pathlib import Path
ROOT=Path(__file__).resolve().parents[2]
sys.path[:0]=[str(ROOT/'aj'),str(ROOT/'aj/bench')]
from sage.all import QQ,PolynomialRing,load,vector
from certificate_811_local import OUT


def main():
    ap=argparse.ArgumentParser(description=__doc__);ap.add_argument('--rows',type=int,default=4)
    args=ap.parse_args();start=time.perf_counter()
    if not 1<=args.rows<=130:raise ValueError('row batch must be between1 and130')
    names=['actual_integrated_third_source_char0.sobj','actual_integrated_second_source_char0_chart.sobj',
           'actual_integrated_affine56_constraint.sobj','actual_integrated_first_affine56.sobj',
           'fullincident_boundary13_quotient_formal.sobj','actual_integrated_second_lower_relations.sobj',
           'actual_integrated_terminal_constraint.sobj']
    paths=[OUT/name for name in names];third,chart,constraint,first,local,lower,terminal=[load(str(p)) for p in paths]
    sourcebindings=OUT/'fullincident_boundary13_source_bindings.json';binding=json.loads(sourcebindings.read_text());paths.append(sourcebindings)
    selectedrecipe=OUT/'actual_integrated_third_endpoint_selected_recipe_char0.json';sparse=json.loads(selectedrecipe.read_text());paths.append(selectedrecipe)
    M2=third['original_second44_connection'];M3=third['original_third44_connection'];B=third['second_quotient_basis'];Fl=third['second_axis_flux44']
    T=third['third_quotient130_transport'];Lo=third['negative_lower32_coupling'];Up=third['positive_terminal12_coupling']
    L=M2.base_ring();R=L.ring();K=R.base_ring();v,N,Z=map(K,K.ring().gens());Y=R.gen();q=v**2
    P4=PolynomialRing(QQ,['v','N','X2','X3']);G=P4.fraction_field();vg,Ng,Yg,Zg=map(G,P4.gens())
    def coefficient(f):
        def polynomial(p):return sum((G(c)*vg**a*Ng**b*Zg**z for (a,b,z),c in p.dict().items()),G(0))
        return polynomial(f.numerator())/polynomial(f.denominator())
    def flat(f):
        def polynomial(p):return sum((coefficient(K(c))*Yg**i for i,c in enumerate(p.list())),G(0))
        return polynomial(f.numerator())/polynomial(f.denominator())
    def original(f):
        def polynomial(p):return sum((G(c)*vg**a*Ng**b*Yg**y*Zg**z for (a,b,y,z),c in p.dict().items()),G(0))
        return polynomial(f.numerator())/polynomial(f.denominator())
    def terms(p):return [[list(map(int,e)),str(c.numerator()),str(c.denominator())] for e,c in sorted(p.dict().items())]
    def pair(f):return dict(numerator=terms(f.numerator()),denominator=terms(f.denominator()))
    def nested(f):
        def polynomial(p):return [dict(integrated_index_power=i,coefficient=pair(K(c))) for i,c in enumerate(p.list()) if c]
        return dict(numerator=polynomial(f.numerator()),denominator=polynomial(f.denominator()))
    catalog=[];ids={};factor_cache={}
    def factor_recipe(p):
        if p not in factor_cache:
            fact=p.factor();unit=QQ(fact.unit());rebuilt=p.parent()(unit);fs=[]
            for a,m in fact:
                rebuilt*=a**m;fs.append(dict(polynomial=terms(a),multiplicity=int(m)))
            if rebuilt!=p:raise ArithmeticError('original primitive denominator factor reconstruction fails')
            factor_cache[p]=dict(unit_numerator=str(unit.numerator()),unit_denominator=str(unit.denominator()),factors=fs)
        return factor_cache[p]
    def entry(f,kind):
        g=flat(f) if kind=='nested' else coefficient(f) if kind=='coefficient' else original(f)
        key=(kind,f)
        if key not in ids:
            ids[key]=len(catalog);catalog.append(dict(id=ids[key],literal_flat_fraction=pair(g),
                **(dict(original_nested_fraction=nested(f)) if kind=='nested' else dict(original_fraction=pair(f))),
                exact_denominator_factor_recipe=factor_recipe(g.denominator())))
        return ids[key]
    def matrix_records(A,kind):return [dict(row=i,column=j,fraction_id=entry(A[i,j],kind)) for i in range(A.nrows()) for j in range(A.ncols()) if A[i,j]]
    def row_records(row,kind):return [dict(column=j,fraction_id=entry(f,kind)) for j,f in enumerate(row) if f]
    def shiftY(f):return L(f.numerator()(q*Y))/f.denominator()(q*Y)
    def shiftZ(f):
        def poly(p):return R([K(c.numerator()(v,N,q*Z))/c.denominator()(v,N,q*Z) for c in p.list()])
        return L(poly(f.numerator()))/poly(f.denominator())
    def face_scalar(f):
        g=L(sum((K(c)*v**a*N**b*Y**y*Z**z for (a,b,y,z),c in f.numerator().dict().items()),L(0)))/sum((K(c)*v**a*N**b*Y**y*Z**z for (a,b,y,z),c in f.denominator().dict().items()),L(0))
        if g.numerator().degree()>0 or g.denominator().degree()>0:raise ArithmeticError('true face matrix retains k2 dependence')
        return K(g.numerator()[0])/g.denominator()[0]
    El=lower['physical44_embedding'].apply_map(face_scalar).change_ring(K);Eu=terminal['physical44_embedding'].apply_map(face_scalar).change_ring(K)
    rows=[]
    for i in range(args.rows):
        literal=B.row(i).apply_map(shiftZ)*M3;flux=Fl.row(i);remainder=T.row(i).change_ring(L)*B
        if literal!=flux.apply_map(shiftY)*M2-flux+remainder:raise ArithmeticError('original selected130 primitive coefficient identity fails')
        lower_row=flux.apply_map(lambda f:K(f.numerator()(1))/f.denominator()(1))*El
        upper_row=(flux.apply_map(shiftY)*M2*Eu.change_ring(L)).apply_map(lambda f:K(f.numerator()(N**2))/f.denominator()(N**2))
        if -lower_row!=Lo.row(i) or upper_row!=Up.row(i):raise ArithmeticError('original primitive lower/terminal contraction identity fails')
        rows.append(dict(selected130_row=i,original_sparse_moment_recipe=sparse['sparse_original_B130_rows'][i],
            literal_original_source44_row=row_records(literal,'nested'),original_second_axis_primitive44=row_records(flux,'nested'),
            original_quotient130_coefficient_row=row_records(T.row(i),'coefficient'),
            original_negative_lower32_coefficient_row=row_records(Lo.row(i),'coefficient'),
            original_positive_terminal12_coefficient_row=row_records(Up.row(i),'coefficient'),
            primitive_support=[j for j,f in enumerate(flux) if f],exact_original44_identity=True,
            original_shifted_primitive_product_contracted_before_terminal_evaluation=True))
    keep=list(range(40))+list(range(48,52));E=constraint['elimination_embedding'];reduced=constraint['reduced_transports'][1]
    if reduced.matrix_from_rows_and_columns(keep,keep).apply_map(original).change_ring(G)!=M2.apply_map(flat).change_ring(G):raise ArithmeticError('original reduced source44 k2 connection differs from retained char0')
    if any(reduced.matrix_from_rows_and_columns(keep,list(range(40,48))).list()):raise ArithmeticError('actual invariant44 k2 law has an unretained lower8 column')
    retained52=list(map(int,constraint['retained_indices']))
    provisional=first['transports'][1]*E
    if provisional.matrix_from_rows(retained52)!=reduced:raise ArithmeticError('literal affine56 elimination coefficient law fails')
    first_geometry=json.loads((OUT/'fullincident_boundary13_geometry.json').read_text())
    first_keep=first_geometry['actual_readout_reachable_indices']
    if list(map(int,sparse['actual_lower32_retained_source44_selectors']))!=list(map(int,lower['retained_indices'])):raise ArithmeticError('true lower32 selectors changed')
    incident=[0,1,2,4,5,6,7,8,10,11]
    first_physical_flux=local['first_axis_physical_fluxes'][0].matrix_from_rows(first_keep)
    report=dict(schema='actual.third.selected.primitive.k2.source.recipe.char0.v1',variables=['v','N','X2','X3'],
        original_nested_coefficient_variables=['v','N','X3'],original_integrated_index_variable='X2',
        sources=[dict(path=str(p),sha256=hashlib.sha256(p.read_bytes()).hexdigest()) for p in paths],
        original_second44_connection=matrix_records(M2,'nested'),original_third44_connection_reference=dict(path='actual_integrated_third_original_tail4_provenance.json',sha256=hashlib.sha256((OUT/'actual_integrated_third_original_tail4_provenance.json').read_bytes()).hexdigest()),
        selected_moment_rows=rows,exact_original44_primitive_coordinate_replays=44*args.rows,
        original_lower32_embedding=matrix_records(El,'coefficient'),original_terminal12_embedding=matrix_records(Eu,'coefficient'),
        lower32_source44_selectors=list(map(int,lower['retained_indices'])),terminal12_source44_selectors=list(map(int,terminal['retained_indices'])),
        original_reduced52_source44_selectors=keep,original_affine56_source44_selectors=list(range(40))+list(range(52,56)),
        original_affine56_retained52_selectors=retained52,original_rank4_elimination56x52_sparse=matrix_records(E,'original'),
        original_rank4_source_constraint4x56_sparse=matrix_records(constraint['generator'],'original'),
        original_first_axis_lower8_correction44_sparse=matrix_records(first['first_axis_lower_corrections'][1],'original'),
        original_first_axis_physical_flux44_support=[dict(volume44_row=i,original_lifted52_row=first_keep[i],
            physical16_columns=[j for j,f in enumerate(first_physical_flux.row(i)) if f],
            original_fraction_reference=dict(source_artifact='fullincident_boundary13_quotient_formal.sobj',key='first_axis_physical_fluxes',direction_index=0,row=first_keep[i])) for i in range(44)],
        original_K2_incident_records=[rec for rec in binding['records'] if rec['direction']==1 and rec['basis_index'] in incident],
        original_K2_preproduct_guards_and_scalar_leaf_reference=dict(path=str(sourcebindings),sha256=hashlib.sha256(sourcebindings.read_bytes()).hexdigest(),key='records',direction=1,basis_indices=incident),
        original_K2_incident_index12_primitive_reference=dict(path='actual_integrated_affine56_constraint.json',key='generator',kernel_binding='RankFourPrimitiveBinding811.literal_source_constraint'),
        source_recipe='actualSource44=[finite k1 volume40, genuine born1child4]; eliminated original incident12 volume4 is replaced using literal rank4 source constraint, retaining its lower8 and child4 coefficients.',
        coefficient_identity='B_i(v,N,Y,q*Z)*M3_44 = T_i*B + Fl_i(v,N,q*Y,Z)*M2_44 - Fl_i(v,N,Y,Z)',
        finite_identity='selectedMoment_i(k3+1)=sum_j T_ij*selectedMoment_j(k3) - Fl_i(1)*El*actualLower32 + contracted(Fl_i(qY)*M2_44*Eu)|Y=N^2*actualTerminal12',
        literal_coefficient_catalog=catalog,scope='k2<n for original actual source44 k2 shift; k3<n for selected third shift; terminal canonical product evaluated only after contraction',
        exact_original_source44_mask_and_elimination_replays=44*44,
        actual_source44_k2_law_kernel_binding_complete=False,selected_primitive_kernel_binding_complete=False,
        independent_source_or_annihilation_premise=False,ann_all_proved=False,seconds=time.perf_counter()-start)
    path=OUT/('actual_integrated_third_selected_primitive_recipe_char0_rows'+str(args.rows)+'.json');path.write_text(json.dumps(report,separators=(',',':'))+'\n')
    print(json.dumps(dict(path=str(path),bytes=path.stat().st_size,sha256=hashlib.sha256(path.read_bytes()).hexdigest(),
        row_count=args.rows,primitive_support=[r['primitive_support'] for r in rows],literal_fraction_catalog_size=len(catalog),seconds=report['seconds'])),flush=True)


if __name__=='__main__':main()

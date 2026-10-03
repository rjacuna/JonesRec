"""Bounded exact QQ(v,N) replay of genuine third-lower swap coefficients.

Use the immutable original176 chart and actual44 source connection. Each
antisymmetric row is a true finite double-box reindexing identity. This
producer checks its quotient/primitive coefficients and both contracted
faces, retaining full16 before the separately owed terminal12 source step.
No dense174 inverse or fixed-operator polynomial expansion is constructed.
"""
import argparse, json, sys, time
from pathlib import Path
ROOT=Path(__file__).resolve().parents[2]
sys.path[:0]=[str(ROOT/'aj'),str(ROOT/'aj/bench')]
from sage.all import QQ, PolynomialRing, load, matrix, vector
from certificate_811_local import OUT
from certificate_811_integrated_augmented_source_relations import origin, atomic_save
from certificate_811_integrated_lower_symmetry_relations import pairs


def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--start',type=int,default=0);ap.add_argument('--count',type=int,default=4)
    ap.add_argument('--assemble',action='store_true')
    args=ap.parse_args();started=time.perf_counter();incident,swaps=pairs()
    if args.assemble:assemble(started,incident,swaps);return
    if not 0<=args.start<len(swaps) or not 1<=args.count<=64:
        raise ValueError('exact source coefficient children contain1..64 rows')
    count=min(args.count,len(swaps)-args.start)
    paths=[OUT/'actual_integrated_second_source_char0_chart.sobj',OUT/'actual_integrated_second_lower_relations.sobj',
        OUT/'actual_integrated_terminal_constraint.sobj',OUT/'actual_integrated_second_terminal_relations.sobj',
        OUT/'actual_integrated_terminal_two_first_primitive_char0.sobj']
    chart,lower,terminal,point,first_primitives=[load(str(p)) for p in paths]
    P=PolynomialRing(QQ,['v','N']);F=P.fraction_field();v,N=map(F,P.gens())
    R=PolynomialRing(F,'Y');K=R.fraction_field();Y=K(R.gen());q=v**2;e=N**2
    def scalar3(f):
        def poly(a):return P({(i,j):sum((c for (a,b,z),c in a.dict().items() if (a,b)==(i,j)),QQ(0))
            for i,j in {(a,b) for a,b,z in a.dict()}})
        den=poly(f.denominator())
        if not den:raise ArithmeticError('original characteristic-zero chart lower-face denominator vanishes')
        return F(poly(f.numerator()))/den
    def rational(f):
        def poly(a):return R([scalar3(c) for c in a.list()])
        return K(poly(f.numerator()))/poly(f.denominator())
    def scalar4(f):
        def poly(a):return P({(i,j):sum((c for (a,b,y,z),c in a.dict().items() if (a,b)==(i,j)),QQ(0))
            for i,j in {(a,b) for a,b,y,z in a.dict()}})
        den=poly(f.denominator())
        if not den:raise ArithmeticError('original characteristic-zero endpoint coefficient denominator vanishes')
        return F(poly(f.numerator()))/den
    def at(f,y):
        den=f.denominator()(y)
        if not den:raise ArithmeticError('contracted characteristic-zero symmetry endpoint has a pole')
        return F(f.numerator()(y))/den
    def shift(f):return K(f.numerator()(q*Y))/f.denominator()(q*Y)
    M=chart['original_second_connection44'].apply_map(rational).change_ring(K)
    B=chart['retained_physical44_basis'].apply_map(rational).change_ring(K)
    ambient=chart['ambient_physical44_basis'].apply_map(rational).change_ring(K)
    projection=chart['projection'].apply_map(scalar3).change_ring(F)
    corrections=chart['quotient_flux_corrections'].apply_map(rational).change_ring(K)
    El=lower['physical44_embedding'].apply_map(scalar4).change_ring(F)
    Eu=terminal['physical44_embedding'].apply_map(scalar4).change_ring(F)
    Epoint=point['physical44_embedding'].apply_map(scalar4).change_ring(F)
    G=terminal['stages'][0]['generator'].apply_map(scalar4).change_ring(F)
    free=list(map(int,terminal['stages'][0]['report']['pivot_columns']))
    if G.matrix_from_columns(free)!=matrix.identity(F,4):raise ArithmeticError('literal terminal generator normalization changed')
    records=[];rows=[]
    print(json.dumps(dict(phase='lower_symmetry_char0_original_chart_loaded',seconds=time.perf_counter()-started)),flush=True)
    for idx in range(args.start,args.start+count):
        lhs,rhs=swaps[idx];a=vector(F,176);a[lhs]=1;a[rhs]=-1
        coeff=a*projection;flux=a.change_ring(K)*corrections
        difference=flux.apply_map(shift)*M-flux
        if a.change_ring(K)*ambient!=difference+coeff.change_ring(K)*B:
            raise ArithmeticError('exact QQ original176 symmetry primitive identity fails')
        lo=flux.apply_map(lambda f:at(f,F(1))).change_ring(F)*El
        transported=flux.apply_map(shift)*M
        upper16=(transported*Epoint.change_ring(K)).apply_map(lambda f:at(f,e)).change_ring(F)
        upper12=(transported*Eu.change_ring(K)).apply_map(lambda f:at(f,e)).change_ring(F)
        terminal_row=vector(F,16)
        pointkeep=list(map(int,point['retained_indices']));retained=list(map(int,terminal['retained_indices']))
        for j,col in enumerate(retained):terminal_row[pointkeep.index(col)]=upper12[j]
        multiplier=vector(F,[upper16[j] for j in free])
        if upper16!=terminal_row+multiplier*G:
            raise ArithmeticError('full16 upper minus original12 does not equal literal Hgen correction')
        row=vector(F,list(coeff)+list(-lo)+list(upper12));rows.append(row)
        records.append(dict(original_pair_index=idx,original_ambient_swap_pair=[lhs,rhs],original_ambient_row176=a,
            actual_quotient130=coeff,original_second_primitive44=flux,negative_lower32=-lo,
            canonical_full16_upper=upper16,original_terminal12_upper=upper12,
            exact_terminal_Hgen4_multiplier=multiplier,
            actual_terminal_source_kernel_instantiation_required=True))
        print(json.dumps(dict(phase='exact_lower_symmetry_coefficient_row',row=idx,flux_support=[i for i,f in enumerate(flux) if f],
            full16_terminal_regular=True,seconds=time.perf_counter()-started)),flush=True)
    report=dict(status='exact_characteristic_zero_lower_symmetry_coefficient_shard',start=args.start,count=count,
        total_family_rows=len(swaps),coefficient_field='QQ(v,N)',formal_second_index='Y',third_lower_face='X3=1',
        exact_original176_coefficient_replays=count*44,actual_coupled_source_order=[130,32,12],
        actual_full16_terminal_retained=True,original12_difference_bound_to_exact_Hgen4=True,
        symmetry_source_origin='finite k1/k2 reindexing with positive-channel swap at k3=0',
        original_first_created_child_and_both_second_endpoints_retained=True,
        original_preproduct_guards_retained_by_artifact_reference=True,characteristic_zero=True,
        kernel_finite_symmetry_source_instantiation_complete=False,generic_target_invariant_collection_checked=False,
        natural_original_guard_proofs_for_new_rows_complete=False,ann_all_proved=False,
        input_artifacts=[origin(p) for p in paths],seconds=time.perf_counter()-started)
    stem='actual_integrated_lower_symmetry_char0_'+str(args.start)+'_'+str(count);path=OUT/(stem+'.sobj')
    atomic_save(path,dict(field=F,formal_index_field=K,coupled_rows174=matrix(F,rows),records=records,
        actual_original_second_connection44=M,actual_lower32_embedding=El,actual_terminal16_embedding=Epoint,
        original_terminal12_embedding=Eu,original_terminal_Hgen4=G,report=report))
    report.update(artifact=origin(path),atomic_literal_readback=True)
    (OUT/(stem+'.json')).write_text(json.dumps(report,indent=2)+'\n')
    print(json.dumps({k:v for k,v in report.items() if k!='input_artifacts'}),flush=True)


def assemble(started,incident,swaps):
    records={};shards=[];field=None
    for jp in sorted(OUT.glob('actual_integrated_lower_symmetry_char0_*_*.json')):
        report=json.loads(jp.read_text())
        if report.get('status')!='exact_characteristic_zero_lower_symmetry_coefficient_shard':continue
        path=Path(report['artifact']['path'])
        if origin(path)!=report['artifact']:raise ArithmeticError('immutable QQ symmetry coefficient shard fingerprint changed')
        d=load(str(path));field=d['field']
        if d['report']['input_artifacts']!=report['input_artifacts']:raise ArithmeticError('QQ symmetry source provenance changed')
        for rec in d['records']:
            i=rec['original_pair_index']
            if i in records:raise ValueError('QQ symmetry coefficient shards overlap')
            if rec['original_ambient_swap_pair']!=list(swaps[i]):raise ArithmeticError('actual original double-box pair changed')
            records[i]=rec
        shards.append(dict(report_path=str(jp),**origin(path)))
    if set(records)!=set(range(len(swaps))):raise ValueError('QQ symmetry coefficient family is incomplete')
    records=[records[i] for i in range(len(swaps))]
    rows=matrix(field,[list(r['actual_quotient130'])+list(r['negative_lower32'])+list(r['original_terminal12_upper']) for r in records])
    from sage.all import GF
    finite=GF(1000003)
    def at_finite(f):
        den=f.denominator().change_ring(finite)(finite(4),finite(16))
        if not den:raise ArithmeticError('QQ new source fraction does not specialize at retained n2 fiber')
        return finite(f.numerator().change_ring(finite)(finite(4),finite(16)))/den
    actual_rows=[];finite_inputs=[]
    for name in ['actual_integrated_lower_symmetry_relations_0_4_n2','actual_integrated_lower_symmetry_relations_4_36_n2']:
        path=OUT/(name+'.sobj');p=load(str(path));actual_rows+=list(p['relations'].matrix_from_columns(list(range(1068,1242))).rows());finite_inputs.append(origin(path))
    if rows.apply_map(at_finite).change_ring(finite)!=matrix(finite,actual_rows):
        raise ArithmeticError('exactQQ source coefficients differ from retained genuine actual finite reindexing rows')
    rank=int(rows.rank())
    S=PolynomialRing(QQ,['v','N','Y']);L=S.fraction_field();vv,NN,YY=map(L,S.gens())
    def base_poly(p):return S({(a,b,0):c for (a,b),c in p.dict().items()})
    def base_fraction(c):return L(base_poly(c.numerator()))/base_poly(c.denominator())
    def flatten(f):
        if f.parent()==field:return base_fraction(f)
        def poly(p):return sum((base_fraction(c)*YY**i for i,c in enumerate(p.list())),L(0))
        return poly(f.numerator())/poly(f.denominator())
    def polynomial(p):return [[list(map(int,e)),str(c.numerator()),str(c.denominator())] for e,c in sorted(p.dict().items())]
    catalog=[];fraction_index={};denominator_index={};denominators=[]
    def frac(f):
        g=flatten(f)
        if g not in fraction_index:
            den=g.denominator()
            if den not in denominator_index:
                ff=den.factor();unit=QQ(ff.unit());rec=dict(polynomial=polynomial(den),unit=[str(unit.numerator()),str(unit.denominator())],
                    factors=[dict(polynomial=polynomial(p),multiplicity=int(m)) for p,m in ff])
                replay=S(unit)
                for p,m in ff:replay*=p**m
                if replay!=den:raise ArithmeticError('new source denominator factor multiplicity/unit replay fails')
                denominator_index[den]=len(denominators);denominators.append(rec)
            fraction_index[g]=len(catalog);catalog.append(dict(id=len(catalog),numerator=polynomial(g.numerator()),
                denominator=polynomial(den),denominator_recipe_id=denominator_index[den]))
        return fraction_index[g]
    def sparse(row):return [[int(i),frac(f)] for i,f in enumerate(row) if f]
    original_incident=[0,1,2,4,5,6,7,8,10,11]
    def descriptor(flat):
        g,col=divmod(flat,44);i,t=divmod(col,4);a,b,f=incident[i];c,d=divmod(t,2)
        return dict(original_ambient176_row=flat,second_shape_index=g,actual_first44_column=col,
            first_volume_incident=i,original_incident13=original_incident[i],first_shape_index=f,
            channel_bits=[a,b,c,d],source_kind='genuine finite first volume')
    recipes=[];zero_flux=[]
    for r in records:
        idx=r['original_pair_index'];lhs,rhs=swaps[idx]
        if not any(r['original_second_primitive44']):zero_flux.append(idx)
        recipes.append(dict(row=idx,lhs_source_moment=descriptor(lhs),rhs_source_moment=descriptor(rhs),
            original_ambient_signs=[1,-1],actual_quotient130=sparse(r['actual_quotient130']),
            original_second_primitive44=sparse(r['original_second_primitive44']),
            negative_lower32=sparse(r['negative_lower32']),canonical_full16_upper=sparse(r['canonical_full16_upper']),
            original_terminal12_upper=sparse(r['original_terminal12_upper']),
            exact_terminal_Hgen4_multiplier=sparse(r['exact_terminal_Hgen4_multiplier'])))
    report=dict(status='exact_lower_symmetry_char0_recipe_complete',source_rows=40,exact_QQ_source_coefficient_rank=rank,
        exact_original176_coordinate_replays=1760,exact_coefficient_specialization_matches_actual_n2_rows=True,
        zero_second_primitive_rows=zero_flux,portable_unique_fractions=len(catalog),unique_denominator_recipes=len(denominators),
        denominator_rational_units_and_multiplicities_retained=True,full16_terminal_and_exact_Hgen4_correction_retained=True,
        characteristic_zero=True,kernel_finite_source_reindexing_proof_complete=False,
        original_all_natural_guard_proofs_complete=False,generic52_color_relation_closure_proved=False,
        stable_raw_target_family_proved=False,ann_all_proved=False,shards=shards,
        actual_finite_specialization_inputs=finite_inputs,seconds=time.perf_counter()-started)
    stem='actual_integrated_lower_symmetry_char0_recipe';path=OUT/(stem+'.sobj')
    atomic_save(path,dict(field=field,coupled_rows174=rows,records=records,report=report));report['artifact']=origin(path)
    portable=dict(schema='actual.lower.symmetry.char0.recipe.v1',variables=['v','N','Y'],
        source_definition='actual weighted source44 first40 volume rows; double box k1,k2 in range(n+1), k3=0; genuine child4 remains in primitive/face reduction',
        shape_functions=['1','1/(index-v^(-4)*N^(-2))','1/(index-v^(-2))'],
        actual_source_column_order='4*incident10+2*middle_bit+last_bit; child columns40..43',
        actual_coupled_column_order=[130,32,12],original_incident13_selection=original_incident,
        exact_finite_source_reason='Swap k1/k2 in equal finite boxes; first alpha+2 leaf equals middle alpha+2 node at k3=0; negative alpha-1 node is symmetric; swap first/middle bits and rational shape weights',
        recipes=recipes,literal_fraction_catalog=catalog,denominator_factor_recipes=denominators,report=report)
    jsonpath=OUT/(stem+'.json');jsonpath.write_text(json.dumps(portable,separators=(',',':'))+'\n')
    print(json.dumps({k:v for k,v in report.items() if k not in ['shards','actual_finite_specialization_inputs']}),flush=True)


if __name__=='__main__':main()

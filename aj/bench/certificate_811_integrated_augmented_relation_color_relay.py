"""Transport genuine next-color finite-source relations through frozen Phi2.

The incoming rows are literal born3 finite differences or actual endpoint
source identities. Their old-color images use the complete checked1319
transition with all births. No annihilation or residual recurrence is an input.
"""
import hashlib,json,sys,time
from pathlib import Path
from types import SimpleNamespace
ROOT=Path(__file__).resolve().parents[2]
sys.path[:0]=[str(ROOT/'aj'),str(ROOT/'aj/bench')]
from sage.all import GF,load,save,matrix,vector
from certificate_811_local import OUT
from certificate_811_integrated_augmented_pullback import ActualFiber,BornFiber


def origin(p):return dict(path=str(p),sha256=hashlib.sha256(p.read_bytes()).hexdigest(),bytes=p.stat().st_size)


def main():
    started=time.perf_counter();F=GF(1000003);v=F(4);n=3;N=v**n;q=v**2;e=N**2;x0=q*e
    transitionpath=OUT/'actual_integrated_augmented_color1319_n2.sobj';transition=load(str(transitionpath))
    Phi=transition['color1319'];oldsource=transition['actual_old1319'];newsource=transition['actual_new1319']
    if Phi*oldsource!=newsource:raise ArithmeticError('frozen complete actual source/color transition readback fails')
    birthpath=OUT/'actual_integrated_birth_strata.sobj';births=load(str(birthpath));birth=next(s for s in births['strata'] if set(s['born_axes'])=={2})
    owner=ActualFiber.__new__(ActualFiber);owner.F=F;owner.v=v;owner.N=N;owner.q=q;owner.e=e;owner.x0=x0;owner.p=1/(v**4*e);owner.s=1/q
    owner.data=SimpleNamespace(born=birth);b=BornFiber(owner);K,Y=b.K,b.Y
    principal=b.M.apply_map(lambda f:b.at(f*(Y-e),e)).change_ring(F)
    charts=[('linear_all',matrix(F,11,0),Y-x0),('constant_regular_terminal',principal,K(1)),
        ('zero_resonance',b.M.apply_map(lambda f:b.at(f,F(0))).change_ring(F)/q-matrix.identity(F,11),1/Y-1/x0),
        ('self_preimage',b.M.apply_map(lambda f:b.at(f,b.s/q)).change_ring(F),1/(Y-b.s)-1/(x0-b.s)),
        ('base_preimage',b.M.apply_map(lambda f:b.at(f,b.p/q)).change_ring(F),1/(Y-b.p)-1/(x0-b.p))]
    rows=[];records=[];originalpaths=[transitionpath,birthpath]
    for kind,A,shape in charts:
        for weight in A.left_kernel().basis_matrix().rows():
            primitive=weight.change_ring(K)*shape;literal=b.delta(primitive)
            coeff,correction,_,_=b.reduce(literal);primitive-=correction
            reconstruct=vector(K,[sum((K(coeff[11*j+i])*h for j,h in enumerate(b.shapes)),K(0)) for i in range(11)])
            if b.delta(primitive)!=reconstruct:raise ArithmeticError('incoming born3 literal finite-difference row fails')
            lower=primitive.apply_map(lambda f:b.at(f,F(1))).change_ring(F)
            upper=(primitive.apply_map(b.shift)*b.M).apply_map(lambda f:b.at(f,e)).change_ring(F)
            row=vector(F,1319);row[1242:1297]=coeff;row[1297:1308]=lower;row[1308:]=-upper
            if row.dot_product(newsource):raise ArithmeticError('incoming genuine born3 finite telescope fails the independently defined actual n3 source')
            rows.append(row);records.append(dict(kind=kind,literal_first_primitive11=primitive,coefficient_row55=coeff,lower11=lower,canonical_upper11=upper))
    born_count=len(rows)
    for label,name,offset in [('lower','actual_integrated_second_lower_relations.sobj',1297),('terminal','actual_integrated_second_terminal_relations.sobj',1308)]:
        p=OUT/name;originalpaths.append(p);point=load(str(p))
        def at_face(f):
            xs=[v,N,F(1) if label=='lower' else e,e]
            den=f.denominator().change_ring(F)(*xs)
            if not den:raise ArithmeticError('original actual endpoint source image guard fails at next color')
            return F(f.numerator().change_ring(F)(*xs))/den
        E=point['pointwise_embedding'].apply_map(at_face).change_ring(F);image=matrix(F,11,8)
        image[:10,:7]=E;image[10,7]=1
        for relation in image.left_kernel().basis_matrix().rows():
            row=vector(F,1319);row[offset:offset+11]=relation
            if row.dot_product(newsource):raise ArithmeticError('incoming actual endpoint source image relation fails at next color')
            rows.append(row);records.append(dict(kind=label+'_pointwise_source',pointwise_image11x8=image,original_relation11=relation))
    point_count=len(rows)-born_count
    primitivepath=OUT/'actual_integrated_terminal_two_first_primitive_char0.sobj';primitive=load(str(primitivepath));originalpaths.append(primitivepath)
    def scalar(f):
        def poly(p):return sum((F(c)*v**a*N**bb for (a,bb),c in p.dict().items()),F(0))
        den=poly(f.denominator())
        if not den:raise ArithmeticError('original terminal first-primitive guard fails at next color')
        return poly(f.numerator())/den
    selectors=list(map(int,load(str(OUT/'actual_integrated_second_terminal_relations.sobj'))['pivot_indices']))
    for i,relation in enumerate(primitive['actual_terminal_scalar_constraints2x8'].apply_map(scalar).change_ring(F).rows()):
        row=vector(F,1319)
        for j,k in enumerate(selectors):row[1308+k]=relation[j]
        row[1318]=relation[7]
        if row.dot_product(newsource):raise ArithmeticError('incoming derived terminal first primitive fails at next color')
        rows.append(row);records.append(dict(kind='terminal_genuine_first_primitive',QQ_coefficient_source=origin(primitivepath),scalar_constraint_row=i,first_volume_selectors=selectors))
    if len(rows)>64:raise ValueError('bounded relay child exceeds64 genuine relations')
    incoming=matrix(F,rows);pulled=incoming*Phi
    if any(incoming*newsource) or any(pulled*oldsource):raise ArithmeticError('complete actual color relay loses genuine finite-source zero contractions')
    priorpath=OUT/'actual_integrated_augmented_source_relation_projection_born_faces_first_terminal_n2.sobj';prior=load(str(priorpath));originalpaths.append(priorpath)
    H=matrix(F,list(prior['relation_matrix'].rows())+list(pulled.rows()));ids=list(H.transpose().pivots());basis=H.matrix_from_rows(ids)
    cols=list(basis.pivots());inverse=basis.matrix_from_columns(cols).inverse()
    if H!=H.matrix_from_columns(cols)*inverse*basis:raise ArithmeticError('all actual transported relation rows fail literal basis coverage')
    def reduce(row):
        weights=vector(F,[row[j] for j in cols])*inverse;remainder=row-weights*basis
        if any(remainder[j] for j in cols):raise ArithmeticError('relay relation projection pivot elimination fails')
        return dict(original=row,weights=weights,remainder=remainder)
    projections={name:reduce(rec['original']) for name,rec in prior['reductions'].items()}
    collectionpath=OUT/'actual_integrated_raw_row_collection_n2_rows4_at_2.sobj';collection=load(str(collectionpath));originalpaths.append(collectionpath)
    U=matrix(F,[collection['rows'][i] for i in collection['target_base_colors']]);projected=matrix(F,[reduce(r)['remainder'] for r in U.rows()])
    if any(H*oldsource) or any(projected*oldsource):raise ArithmeticError('relay projection loses the actual old finite-source contractions')
    report=dict(status='genuine_next_color_relation_relay_complete',field=dict(v=4,prime=1000003,old_n=2,new_n=3),
        source_blocks=[1068,174,55,11,11],incoming_born3_finite_difference_rows=born_count,incoming_actual_pointwise_face_rows=point_count,
        incoming_genuine_terminal_first_primitive_rows=2,total_incoming_relation_rows=len(rows),
        incoming_relation_rank=incoming.rank(),transported_relation_rank=pulled.rank(),
        previous_source_relation_rows=prior['relation_matrix'].nrows(),previous_source_relation_rank=len(prior['independent_relation_rows']),
        enlarged_relation_rows=H.nrows(),enlarged_relation_rank=basis.nrows(),new_independent_source_relation_rows=basis.nrows()-len(prior['independent_relation_rows']),
        projected_nonzero={name:sum(bool(a) for a in rec['remainder']) for name,rec in projections.items()},
        transported_raw_target_prefix_ranks=[int(projected.matrix_from_rows(list(range(i))).rank()) for i in range(1,5)],
        transported_raw_target_projected_nonzero=[sum(bool(a) for a in row) for row in projected.rows()],
        independently_replayed_complete_actual_transition=True,actual_old_and_new_source_contractions_zero=True,
        genuine_finite_differences_and_both_original_faces_retained=True,all_color_births_retained=True,
        characteristic_zero_full_relay=False,kernel_finite_source_and_full_transition_instantiation_complete=False,
        stable_target_collection_proved=False,ann_all_proved=False,original_artifacts=[origin(p) for p in originalpaths],seconds=time.perf_counter()-started)
    stem='actual_integrated_genuine_relation_color_relay_n3_to_n2';path=OUT/(stem+'.sobj');tmp=OUT/(stem+'_writing.sobj')
    if path.exists():raise ValueError('preserve immutable next-color source relation relay')
    payload=dict(incoming_relations=incoming,incoming_source_recipes=records,transported_relations=pulled,
        relation_matrix=H,independent_relation_rows=ids,pivot_columns=cols,pivot_inverse=inverse,raw_projections=projections,
        transported_raw_collection_projection=projected,report=report)
    save(payload,str(tmp))
    if load(str(tmp))!=payload:raise ArithmeticError('next-color genuine relay atomic literal readback fails')
    tmp.replace(path);report.update(artifact=origin(path),atomic_literal_readback=True)
    (OUT/(stem+'.json')).write_text(json.dumps(report,indent=2,default=int)+'\n')
    print(json.dumps({k:v for k,v in report.items() if k!='original_artifacts'},default=int),flush=True)


if __name__=='__main__':main()

"""Genuine finite third-axis telescope relations in the actual1319 chart.

Every row is a literal source difference with both endpoints, after the
actual terminal174 is contracted into its born3 box/lower/terminal sources.
These are finite-field coefficient/source diagnostics, not zero premises.
Bound each replay child to64 rows and release the default shared lane.
"""
import argparse, hashlib, json, sys, time
from pathlib import Path
ROOT = Path(__file__).resolve().parents[2]
sys.path[:0] = [str(ROOT/'aj'), str(ROOT/'aj/bench')]
from sage.all import GF,PolynomialRing,load, save, matrix, vector
from certificate_811_local import OUT
from certificate_811_integrated_augmented_pullback import OriginalData, ActualFiber


def origin(p):
    return dict(path=str(p),sha256=hashlib.sha256(p.read_bytes()).hexdigest(),bytes=p.stat().st_size)


def atomic_save(p,payload):
    if p.exists(): raise ValueError('immutable finite source-relation shard already exists')
    tmp=p.with_name(p.stem+'_writing.sobj');save(payload,str(tmp))
    if load(str(tmp))!=payload: raise ArithmeticError('source-relation atomic literal save/load fails')
    tmp.replace(p)


def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--family',choices=['stored','zero','born','faces','first_terminal','assemble'],default='stored')
    ap.add_argument('--start',type=int,default=0);ap.add_argument('--count',type=int,default=8)
    args=ap.parse_args();started=time.perf_counter()
    if args.family=='assemble': assemble(started);return
    if not 0<=args.start or not 1<=args.count<=64: raise ValueError('bounded source-relation children contain1..64 rows')
    if args.family=='first_terminal':first_terminal(started,args);return
    data=OriginalData();fiber=ActualFiber(data,2);F,K,Z=fiber.F,fiber.K,fiber.Z;b=fiber.born;KY=b.K
    sourcepath=OUT/'actual_integrated_augmented_color1319_n2.sobj';actual=load(str(sourcepath))['actual_old1319']
    residualpath=OUT/'actual_integrated_third_residual_extended_n2.sobj';residual=load(str(residualpath))
    def rational(f):
        return K(fiber.P([F(c) for c in f.numerator().list()]))/fiber.P([F(c) for c in f.denominator().list()])
    retained_M=residual['connection'].apply_map(rational).change_ring(K)
    if fiber.M!=retained_M: raise ArithmeticError('original source174 connection differs from retained telescope chart')
    stored=[]
    for rec in residual['kernel_constraints']:
        for basis in rec['basis'].rows(): stored.append((rec['kind'],basis.change_ring(K)*rational(rec['shape'])))
    if len(stored)!=residual['relation_matrix'].nrows(): raise ArithmeticError('literal stored finite telescope order changed')
    born_primitives=[]
    point_relations=[]
    if args.family=='faces':
        for label,name,offset in [('lower','actual_integrated_second_lower_relations.sobj',1297),
                                   ('terminal','actual_integrated_second_terminal_relations.sobj',1308)]:
            d=load(str(OUT/name))
            def at_point(f):
                xs=[fiber.v,fiber.N,F(1) if label=='lower' else fiber.e,fiber.e]
                return F(f.numerator().change_ring(F)(*xs))/F(f.denominator().change_ring(F)(*xs))
            E=d['pointwise_embedding'].apply_map(at_point).change_ring(F)
            image=matrix(F,11,E.ncols()+1);image[:10,:E.ncols()]=E;image[10,E.ncols()]=1
            for row in image.left_kernel().basis_matrix().rows():point_relations.append((label,offset,row,image,list(d['pivot_indices']),OUT/name))
    if args.family=='born':
        principal=b.M.apply_map(lambda f:b.at(f*(b.Y-fiber.e),fiber.e)).change_ring(F)
        charts=[('linear_all',matrix(F,11,0),b.Y-fiber.x0),
            ('constant_regular_terminal',principal,b.K(1)),
            ('zero_resonance',b.M.apply_map(lambda f:b.at(f,F(0))).change_ring(F)/fiber.q-matrix.identity(F,11),1/b.Y-1/fiber.x0),
            ('self_preimage',b.M.apply_map(lambda f:b.at(f,b.s/fiber.q)).change_ring(F),1/(b.Y-b.s)-1/(fiber.x0-b.s)),
            ('base_preimage',b.M.apply_map(lambda f:b.at(f,b.p/fiber.q)).change_ring(F),1/(b.Y-b.p)-1/(fiber.x0-b.p))]
        for kind,A,shape in charts:
            for basis in A.left_kernel().basis_matrix().rows():born_primitives.append((kind,basis.change_ring(KY)*shape))
    total=len(stored) if args.family=='stored' else len(born_primitives) if args.family=='born' else len(point_relations) if args.family=='faces' else 174
    if args.family in ['born','faces']:args.count=min(args.count,total-args.start)
    if args.start+args.count>total: raise ValueError('source-relation shard exceeds the actual finite family')
    El0=fiber.El.apply_map(lambda f:b.at(f,F(1))).change_ring(F)
    Eue=fiber.Eu.apply_map(lambda f:b.at(f,fiber.e)).change_ring(F)
    records=[];relations=[]
    for i in range(args.start,args.start+args.count):
        if args.family=='faces':
            label,offset,pointrow,image,piv,path=point_relations[i]
            if any(pointrow*image):raise ArithmeticError('original pointwise source image coefficient row does not replay')
            relation=vector(F,1319);relation[offset:offset+11]=pointrow
            if relation.dot_product(actual):raise ArithmeticError('pointwise source image fails the actual born3 endpoint source')
            relations.append(relation);records.append(dict(original_family=args.family,original_row=i,original_pointwise_source_face=label,
                original_source_artifact=origin(path),pointwise_source_embedding11x8=image,pointwise_retained_volume_selectors=piv,
                genuine_child11_selector=10,original_pointwise_relation11=pointrow,
                source_recipe='first10 source moments use the actual negative-node lower/single-term top ratio, then the exact10x7 first-integrand reconstruction; genuine child11 retained identically; divide only the already-proved nonzero endpoint tail scalar',
                terminal_pointwise16_kernel_binding_separately_required=label=='terminal',actual_five_block_source_contraction=0));continue
        if args.family=='born':
            kind,primitive=born_primitives[i];literal=b.delta(primitive)
            coeff,correction,_,_=b.reduce(literal);primitive-=correction
            reconstructed=vector(KY,[sum((b.K(coeff[11*j+t])*h for j,h in enumerate(b.shapes)),b.K(0)) for t in range(11)])
            if b.delta(primitive)!=reconstructed:raise ArithmeticError('original born3 finite source difference does not replay')
            lower=primitive.apply_map(lambda f:b.at(f,F(1))).change_ring(F)
            upper=(primitive.apply_map(b.shift)*b.M).apply_map(lambda f:b.at(f,fiber.e)).change_ring(F)
            relation=vector(F,1319);relation[1242:1297]=coeff;relation[1297:1308]=lower;relation[1308:]=-upper
            if relation.dot_product(actual):raise ArithmeticError('genuine born3 finite telescope fails the actual source')
            relations.append(relation);records.append(dict(original_family=args.family,original_row=i,original_primitive_kind=kind,
                born3_primitive11=primitive,born3_coefficient_row55=coeff,born3_lower11=lower,born3_terminal11=upper,
                actual_five_block_source_contraction=0));continue
        if args.family=='stored':
            kind,primitive=stored[i];coeff=vector(F,1068);coeff[:870]=residual['relation_matrix'].row(i)
            if fiber.delta(primitive)!=fiber.weighted(coeff): raise ArithmeticError('original stored source-difference coefficient row does not replay')
        else:
            kind='all_coordinate_zero_moment_primitive';primitive=vector(K,174)
            primitive[i]=1/Z-1/fiber.x0
            literal=fiber.delta(primitive);coeff,correction,_,_=fiber.reduce(literal)
            primitive-=correction
            if fiber.delta(primitive)!=fiber.weighted(coeff): raise ArithmeticError('new genuine zero-moment source difference does not replay')
        lower=primitive.apply_map(lambda f:fiber.at(f,F(1))).change_ring(F)
        upper=(primitive.apply_map(fiber.shift)*fiber.M).apply_map(lambda f:fiber.at(f,fiber.e)).change_ring(F)
        born_box=upper[:130].change_ring(KY)*fiber.B*fiber.E
        born_coeff,born_flux,born_lower,born_upper=b.reduce(born_box)
        lower_born=upper[130:162]*El0+born_lower;upper_born=upper[162:]*Eue+born_upper
        relation=vector(F,list(coeff)+list(lower)+list(-born_coeff)+list(-lower_born)+list(-upper_born))
        if relation.dot_product(actual): raise ArithmeticError('genuine third telescope relation fails the actual five-block source')
        if args.family=='stored':
            trace=residual['generator_traces'][i]
            if lower!=trace['lower174'] or upper!=trace['canonical_upper174']: raise ArithmeticError('original stored finite telescope trace changed')
        relations.append(relation)
        records.append(dict(original_family=args.family,original_row=i,original_primitive_kind=kind,
            third_primitive174=primitive,third_coefficient_row1068=coeff,
            lower174=lower,canonical_contracted_upper174=upper,
            genuinely_coupled_born3_box11=born_box,born3_primitive11=born_flux,
            born3_coefficient_row55=born_coeff,born3_lower11=lower_born,born3_terminal11=upper_born,
            actual_five_block_source_contraction=0))
    report=dict(status='genuine_augmented_finite_source_telescope_relations_replayed',
        family=args.family,start=args.start,count=args.count,total_family_rows=total,
        source_blocks=[1068,174,55,11,11],n=2,v=4,prime=1000003,
        literal_third_coordinate_identities=0 if args.family in ['born','faces'] else 174*args.count,literal_born3_coordinate_identities=11*args.count,
        both_original_endpoints_and_real_born3_box_retained=True,
        all_actual_five_block_contractions_zero=True,independent_zero_box_premise=False,
        characteristic_zero=False,kernel_finite_source_instantiation_complete=False,
        stable_fixed_raw_target_module_checked=False,ann_all_proved=False,
        original_source_artifacts=data.fingerprints,
        original_finite_source_artifacts=[origin(sourcepath),origin(residualpath)],
        seconds=time.perf_counter()-started)
    stem='actual_integrated_augmented_source_relations_'+args.family+'_'+str(args.start)+'_'+str(args.count)+'_n2'
    p=OUT/(stem+'.sobj');payload=dict(relations=matrix(F,relations),records=records,report=report)
    atomic_save(p,payload);report.update(artifact=origin(p),atomic_literal_readback=True)
    (OUT/(stem+'.json')).write_text(json.dumps(report,indent=2)+'\n')
    print(json.dumps({k:v for k,v in report.items() if k not in ['original_source_artifacts','original_finite_source_artifacts']}),flush=True)


def first_terminal(started,args):
    from certificate_811_network import evaluator
    from math import prod
    from functools import lru_cache
    if args.start!=0:raise ValueError('the genuine two-scalar terminal primitive is one bounded shard')
    charpath=OUT/'actual_integrated_terminal_two_first_primitive_char0.sobj';char=load(str(charpath))
    pointpath=OUT/'actual_integrated_second_terminal_relations.sobj';point=load(str(pointpath))
    sourcepath=OUT/'actual_integrated_augmented_color1319_n2.sobj';actual=load(str(sourcepath))['actual_old1319']
    F=GF(1000003);v=F(4);n=2;N=v**n;q=v**2;e=N**2
    P=PolynomialRing(F,'X1');L=P.fraction_field();X=L(P.gen())
    def scalar(f):
        def poly(p):return sum((F(c)*v**i*N**j for (i,j),c in p.dict().items()),F(0))
        return poly(f.numerator())/poly(f.denominator())
    def original(f):
        def poly(p):return P([scalar(c) for c in p.list()])
        return L(poly(f.numerator()))/poly(f.denominator())
    def at(f,x):
        if not f.denominator()(x):raise ArithmeticError('terminal primitive actual finite-source guard fails')
        return F(f.numerator()(x))/f.denominator()(x)
    def mapped(f):
        def coefficient(c):
            def poly(p):return sum((F(a)*v**i*N**j*e**y for (i,j,y,z),a in p.dict().items()),F(0))
            return poly(c.numerator())/poly(c.denominator())
        def poly(p):return P([coefficient(c) for c in p.list()])
        return L(poly(f.numerator()))/poly(f.denominator())
    _,ch,_=evaluator(v,include_channels=True)
    @lru_cache(None)
    def qi(j):return (v**j-v**(-j))/(v-1/v)
    @lru_cache(None)
    def fac(j):return prod((qi(i) for i in range(1,j+1)),start=F(1))
    def h(k):return F(-1)**k*fac(n-k)/(fac(k)**2*fac(n+k+1))
    def top(a,ks):return F(-1)**(a*(n+1))*v**(a*(n+1)*(n+2))*qi(2*n+3)*prod((fac(n+1+k)/fac(n+1-k) for k in ks),start=F(1))
    states=[h(k)*ch(-1,n,(k,n))*vector(F,[ch(2,n,(k,)),top(2,[k])]) for k in range(n+1)]
    E=char['actual_negative_terminal_embedding4x2'].apply_map(original).change_ring(L)
    Meff=char['effective_first_connection2x2'].apply_map(original).change_ring(L)
    for k in range(n):
        if Meff.apply_map(lambda f:at(f,v**(2*k))).change_ring(F)*states[k]!=states[k+1]:
            raise ArithmeticError('literal effective first transport fails the independently defined actual channels')
    U=F(-1)**(n+1)*fac(2*n+2)/fac(n+1)**2;child=U*top(2,[])*top(-1,[n])
    mappedrows=point['mapped_first_integrand_rows'].apply_map(mapped).change_ring(L)
    volume=sum((mappedrows.apply_map(lambda f:at(f,v**(2*k))).change_ring(F)*states[k] for k in range(n+1)),vector(F,10))
    first11=vector(F,list(volume)+[child]);born_terminal=actual[1308:]
    coordinate=next(i for i,a in enumerate(first11) if a);common=born_terminal[coordinate]/first11[coordinate]
    if not common or common*first11!=born_terminal:raise ArithmeticError('real born3 terminal source is not the actual finite first source with its child normalization')
    piv=list(map(int,point['pivot_indices']));records=[];relations=[]
    for r in char['records']:
        b=r['physical_flux4'].apply_map(original);eff=b*E;target=r['actual_terminal_constraint_first_row2'].apply_map(original)
        child_coefficient=scalar(r['actual_child_coefficient'])
        finite=sum((target.apply_map(lambda f:at(f,v**(2*k))).dot_product(states[k]) for k in range(n+1)),F(0))
        lower=b.apply_map(lambda f:at(f,F(1))).dot_product(E.apply_map(lambda f:at(f,F(1))).change_ring(F)*states[0])
        upper=r['canonical_contracted_first_upper4'].apply_map(scalar).dot_product(E.apply_map(lambda f:at(f,e)).change_ring(F)*states[n])
        if lower or finite!=upper-lower or upper!=-child_coefficient*child:
            raise ArithmeticError('genuine first finite telescope or actual lower/child boundary fails')
        scalar_row=char['actual_terminal_scalar_constraints2x8'].row(r['row']).apply_map(scalar)
        relation=vector(F,1319)
        for j,i in enumerate(piv):relation[1308+i]=scalar_row[j]
        relation[1318]=scalar_row[7]
        if relation.dot_product(actual):raise ArithmeticError('derived terminal first primitive fails the actual five-block source')
        records.append(dict(original_scalar_constraint_row=int(r['row']),literal_QQ_primitive_source=origin(charpath),
            original_physical_flux4=b,actual_effective_first_flux2=eff,actual_first_constraint_integrand2=target,
            independently_evaluated_first_states2=states,actual_first_integrated_volume10=volume,actual_true_child=child,
            actual_upper=upper,actual_lower=lower,actual_finite_sum=finite,
            exact_actual_born3_terminal_common_scalar=common,actual_constraint_scalar_row8=scalar_row,
            pointwise_retained_volume_selectors=piv,all_original_boundary_and_true_child_terms_retained=True))
        relations.append(relation)
    prior=json.loads((OUT/'actual_integrated_augmented_source_relations_faces_0_6_n2.json').read_text())
    report=dict(status='genuine_augmented_finite_source_telescope_relations_replayed',family='first_terminal',start=0,count=2,total_family_rows=2,
        source_blocks=[1068,174,55,11,11],n=2,v=4,prime=1000003,original_source_artifacts=prior['original_source_artifacts'],
        original_finite_source_artifacts=[origin(sourcepath),origin(charpath),origin(pointpath)],
        exact_QQ_coefficient_primitive_previously_replayed=True,independent_actual_first_channel_shift_checks=n,
        both_original_endpoints_and_real_born3_box_retained=True,all_actual_five_block_contractions_zero=True,
        independently_supplied_Hgen_zero_premise=False,characteristic_zero=False,kernel_finite_source_instantiation_complete=False,
        stable_fixed_raw_target_module_checked=False,ann_all_proved=False,seconds=time.perf_counter()-started)
    stem='actual_integrated_augmented_source_relations_first_terminal_0_2_n2';p=OUT/(stem+'.sobj')
    atomic_save(p,dict(relations=matrix(F,relations),records=records,report=report));report.update(artifact=origin(p),atomic_literal_readback=True)
    (OUT/(stem+'.json')).write_text(json.dumps(report,indent=2)+'\n');print(json.dumps({k:v for k,v in report.items() if k not in ['original_source_artifacts','original_finite_source_artifacts']}),flush=True)


def assemble(started):
    families=['stored','zero'];born_shards=list(OUT.glob('actual_integrated_augmented_source_relations_born_*_n2.json'))
    face_shards=list(OUT.glob('actual_integrated_augmented_source_relations_faces_*_n2.json'))
    if born_shards:families.append('born')
    if face_shards:families.append('faces')
    first_terminal_shards=list(OUT.glob('actual_integrated_augmented_source_relations_first_terminal_*_n2.json'))
    if first_terminal_shards:families.append('first_terminal')
    shards=[];rows=[];coverage={family:set() for family in families};expected={'stored':215,'zero':174}
    for family in coverage:
        for jp in sorted(OUT.glob('actual_integrated_augmented_source_relations_'+family+'_*_n2.json')):
            report=json.loads(jp.read_text());a=report['artifact'];p=Path(a['path'])
            if origin(p)!=a: raise ArithmeticError('immutable finite source-relation artifact fingerprint changed')
            payload=load(str(p));ids=set(range(report['start'],report['start']+report['count']))
            if family in ['born','faces','first_terminal']:expected[family]=report['total_family_rows']
            if coverage[family]&ids: raise ValueError('source-relation assembly has overlapping literal shards')
            if payload['report']['original_source_artifacts']!=report['original_source_artifacts']: raise ArithmeticError('source-relation coefficient provenance changed')
            coverage[family]|=ids;rows+=list(payload['relations'].rows());shards.append(dict(report_path=str(jp),**a))
        if coverage[family]!=set(range(expected[family])): raise ValueError('genuine source-relation family is incomplete: '+family)
    H=matrix(rows);F=H.base_ring();independent_rows=list(H.transpose().pivots());basis=H.matrix_from_rows(independent_rows)
    columns=list(basis.pivots());inverse=basis.matrix_from_columns(columns).inverse()
    if H!=H.matrix_from_columns(columns)*inverse*basis: raise ArithmeticError('all coupled source relation rows fail exact coverage')
    joinedpath=OUT/'actual_integrated_joined_raw_target1319_n2.sobj';hornerpath=OUT/'actual_integrated_raw_target_horner_n2_at_2.sobj'
    joined=load(str(joinedpath))['joined_raw_target']['fixed_raw_target_row1319'];horner=load(str(hornerpath))['row1319']
    def reduce(row):
        weights=vector(F,[row[j] for j in columns])*inverse;remainder=row-weights*basis
        if any(remainder[j] for j in columns): raise ArithmeticError('coupled source relation pivot elimination fails')
        return dict(original=row,weights=weights,remainder=remainder)
    reductions={'joined':reduce(joined),'horner':reduce(horner),'difference':reduce(horner-joined)}
    sourcepath=OUT/'actual_integrated_augmented_color1319_n2.sobj';actual=load(str(sourcepath))['actual_old1319']
    if any(H*actual) or any(r['remainder'].dot_product(actual) for r in reductions.values()): raise ArithmeticError('relation projection loses the real finite-source zero contraction')
    report=dict(status='genuine_finite_source_relation_projection_complete',
        field=dict(prime=1000003,v=4,n=2),source_blocks=[1068,174,55,11,11],
        stored_source_rows=215,zero_moment_rows=174,born3_finite_source_rows=expected.get('born',0),pointwise_born3_face_rows=expected.get('faces',0),genuine_first_terminal_primitive_rows=expected.get('first_terminal',0),coupled_relation_rows=H.nrows(),exact_relation_rank=basis.nrows(),
        remaining_augmented_coordinate_dimension=1319-basis.nrows(),
        projected_nonzero={name:sum(bool(a) for a in r['remainder']) for name,r in reductions.items()},
        target_representatives_equal_mod_genuine_relation_rows=not any(reductions['difference']['remainder']),
        actual_source_contractions_retained=True,all_original_face_and_born_terms_retained=True,
        characteristic_zero=False,kernel_finite_source_instantiation_complete=False,
        stable_fixed_raw_target_module_checked=False,ann_all_proved=False,
        input_artifacts=[origin(p) for p in [joinedpath,hornerpath,sourcepath]],shards=shards,
        seconds=time.perf_counter()-started)
    collectionpath=OUT/'actual_integrated_raw_row_collection_n2_rows4_at_2.sobj';collection_projection=None
    if collectionpath.exists():
        collection=load(str(collectionpath));U=matrix(F,[collection['rows'][i] for i in collection['target_base_colors']]);projected=matrix(F,[reduce(r)['remainder'] for r in U.rows()])
        if any(projected*actual):raise ArithmeticError('new genuine projection loses actual transported source zeros')
        report['transported_raw_collection_projected_prefix_ranks']=[int(projected.matrix_from_rows(list(range(i))).rank()) for i in range(1,U.nrows()+1)]
        report['transported_raw_collection_projected_nonzero']=[sum(bool(a) for a in r) for r in projected.rows()]
        report['frozen_raw_collection_artifact']=origin(collectionpath);collection_projection=projected
    stem='actual_integrated_augmented_source_relation_projection'+('_born' if born_shards else '')+('_faces' if face_shards else '')+('_first_terminal' if first_terminal_shards else '')+'_n2'
    p=OUT/(stem+'.sobj')
    atomic_save(p,dict(relation_matrix=H,independent_relation_rows=independent_rows,
        pivot_columns=columns,pivot_inverse=inverse,reductions=reductions,transported_raw_collection_projection=collection_projection,report=report))
    report.update(artifact=origin(p),atomic_literal_readback=True)
    (OUT/(stem+'.json')).write_text(json.dumps(report,indent=2)+'\n')
    print(json.dumps({k:v for k,v in report.items() if k not in ['input_artifacts','shards']}),flush=True)


if __name__=='__main__': main()

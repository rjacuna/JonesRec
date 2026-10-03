"""Genuine k1/k2 double-box swap relations at the actual third lower face.

At k3=0 the two positive channels agree and the negative channel is symmetric.
Antisymmetric volume moments therefore vanish by finite sum reindexing. Reduce
their original176 rows through the immutable second chart, retaining the real
first-created child and both contracted second endpoints. The first pilot is
finite-field evidence; it is not a generic/kernel source or Ann certificate.
"""
import argparse, hashlib, json, sys, time
from pathlib import Path
ROOT=Path(__file__).resolve().parents[2]
sys.path[:0]=[str(ROOT/'aj'),str(ROOT/'aj/bench')]
from sage.all import GF, PolynomialRing, load, matrix, vector
from certificate_811_local import OUT
from certificate_811_integrated_augmented_source_relations import origin, atomic_save
from certificate_811_network import evaluator


def pairs():
    # Actual source44 originalIncident=[0,1,2,4,5,6,7,8,10,11].
    incident=[(0,0,0),(0,0,1),(0,1,0),(0,1,1),(1,0,0),
              (1,0,1),(1,0,2),(1,1,0),(1,1,1),(1,1,2)]
    index={r:i for i,r in enumerate(incident)}; out=set()
    for i,(a,b,f) in enumerate(incident):
        for c in range(2):
            for d in range(2):
                for g in range(3):
                    swapped=index.get((c,b,g))
                    if swapped is None:continue
                    lhs=44*g+4*i+2*c+d
                    rhs=44*f+4*swapped+2*a+d
                    if lhs!=rhs:out.add(tuple(sorted((lhs,rhs))))
    return incident,sorted(out)


def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--start',type=int,default=0);ap.add_argument('--count',type=int,default=4)
    ap.add_argument('--n',type=int,choices=list(range(2,9)),default=2)
    ap.add_argument('--assemble',action='store_true')
    args=ap.parse_args();started=time.perf_counter();incident,swaps=pairs()
    if args.assemble:assemble(started,len(swaps),args.n);return
    if not 0<=args.start<len(swaps) or not 1<=args.count<=64:
        raise ValueError('bounded genuine symmetry shard requires1..64 rows')
    count=min(args.count,len(swaps)-args.start)
    chartpath=OUT/'actual_integrated_second_source_char0_chart.sobj'
    lowerpath=OUT/'actual_integrated_second_lower_relations.sobj'
    terminalpath=OUT/'actual_integrated_terminal_constraint.sobj'
    pointpath=OUT/'actual_integrated_second_terminal_relations.sobj'
    firstpath=OUT/'actual_integrated_first_affine56.sobj'
    sourcepath=OUT/'actual_integrated_augmented_color1319_n2.sobj'
    projectionpath=OUT/'actual_integrated_augmented_source_relation_projection_born_faces_first_terminal_n2.sobj'
    enlarged=OUT/'actual_integrated_augmented_source_relation_projection_lower_symmetry_n2.sobj'
    if args.n>2 and enlarged.exists():projectionpath=enlarged
    for color in range(3,args.n):
        candidate=OUT/('actual_integrated_augmented_source_relation_projection_lower_symmetry_through'+str(color)+'_n2.sobj')
        if candidate.exists():projectionpath=candidate
    chart,lower,terminal,point,first,source,old=map(lambda p:load(str(p)),
        [chartpath,lowerpath,terminalpath,pointpath,firstpath,sourcepath,projectionpath])
    F=GF(1000003);v=F(4);n=args.n;N=v**n;q=v**2;e=N**2
    P=PolynomialRing(F,'Y');K=P.fraction_field();Y=K(P.gen())
    p=1/(v**4*e);s=1/q;forms=[K(1),1/(Y-p),1/(Y-s),1/(Y-s)**2]
    def scalar3(f):
        def poly(a):return sum((F(c)*v**i*N**j for (i,j,z),c in a.dict().items()),F(0))
        den=poly(f.denominator())
        if not den:raise ArithmeticError('original second chart lower-face scalar guard fails')
        return poly(f.numerator())/den
    def rational(f):
        def poly(a):return P([scalar3(c) for c in a.list()])
        return K(poly(f.numerator()))/poly(f.denominator())
    def scalar4(f):
        xs=[v,N,F(1),F(1)];den=f.denominator().change_ring(F)(*xs)
        if not den:raise ArithmeticError('original endpoint coefficient lower-third guard fails')
        return F(f.numerator().change_ring(F)(*xs))/den
    def at(f,y):
        den=f.denominator()(y)
        if not den:raise ArithmeticError('original canceled finite symmetry coefficient guard fails')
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
    lowerkeep=list(map(int,lower['retained_indices']))
    terminalkeep=list(map(int,terminal['retained_indices']))
    pointkeep=list(map(int,point['retained_indices']))
    _,ch,top=evaluator(v,include_channels=True)
    from math import prod
    qi=lambda k:(v**k-v**(-k))/(v-1/v)
    fac=lambda k:prod((qi(i) for i in range(1,k+1)),start=F(1))
    h=lambda k:F(-1)**k*fac(n-k)/(fac(k)**2*fac(n+k+1))
    shape=lambda j,x:F(1) if j==0 else 1/(x-p) if j==1 else 1/(x-s)
    def actual_first_states(m):
        NN=v**m;pp=1/(v**4*NN**2);ss=1/v**2
        hm=lambda k:F(-1)**k*fac(m-k)/(fac(k)**2*fac(m+k+1))
        fm=lambda j,x:F(1) if j==0 else 1/(x-pp) if j==1 else 1/(x-ss)
        scale=v**(-2*m*(m+2))/qi(m+1);U=F(-1)**(m+1)*fac(2*m+2)/fac(m+1)**2
        out={}
        for k2 in range(m+1):
            rows=[]
            for a,b,f in incident:
                for c in range(2):
                    for d in range(2):
                        middle=top(2,m,(k2,0)) if c else ch(2,m,(k2,0))
                        tail=top(-3,m,(0,)) if d else ch(-3,m,(0,))
                        volume=sum((scale*hm(k1)*hm(k2)*hm(0)*fm(f,v**(2*k1))*
                            (top(2,m,(k1,)) if a else ch(2,m,(k1,)))*
                            (top(-1,m,(k1,k2)) if b else ch(-1,m,(k1,k2)))*middle*tail
                            for k1 in range(m+1)),F(0))
                        rows.append(volume)
            for c in range(2):
                for d in range(2):
                    middle=top(2,m,(k2,0)) if c else ch(2,m,(k2,0))
                    tail=top(-3,m,(0,)) if d else ch(-3,m,(0,))
                    first_forced_top=v**(2*(m+1)*(m+2))*qi(2*m+3)
                    rows.append(scale*U*hm(k2)*hm(0)*first_forced_top*top(-1,m,(k2,))*middle*tail)
            out[k2]=vector(F,rows)
        stored={int(r['k2']):vector(F,list(r['state'][:40])+list(r['state'][52:56]))
            for r in first['actual_source_states'] if int(r['n'])==m and int(r['k3'])==0}
        if stored and stored!=out:raise ArithmeticError('independent channel/birth1 first-source differs from immutable actual lattice')
        return out
    def actual174(m,states_m):
        NN=v**m
        def scalar_m(f):
            def poly(a):return sum((F(c)*v**i*NN**j for (i,j,z),c in a.dict().items()),F(0))
            return poly(f.numerator())/poly(f.denominator())
        def rat_m(f):
            def poly(a):return P([scalar_m(c) for c in a.list()])
            return K(poly(f.numerator()))/poly(f.denominator())
        BB=chart['retained_physical44_basis'].apply_map(rat_m).change_ring(K)
        return vector(F,list(sum((BB.apply_map(lambda f:at(f,v**(2*k))).change_ring(F)*states_m[k]
            for k in range(m+1)),vector(F,130)))+
            [states_m[0][i] for i in lowerkeep]+[states_m[m][i] for i in terminalkeep])
    states=actual_first_states(n);A174=actual174(n,states)
    actual=vector(F,1319);actual[1068:1242]=A174
    if n in [2,3] and A174!=source['actual_old1319' if n==2 else 'actual_new1319'][1068:1242]:
        raise ArithmeticError('frozen actual lower174 source does not bind to independent finite boxes')
    def point_value(flat,k1,k2):
        g,col=divmod(flat,44);i,t=divmod(col,4);a,b,f=incident[i];c,d=divmod(t,2)
        pos=lambda bit,k:top(2,n,(k,)) if bit else ch(2,n,(k,))
        neg=top(-1,n,(k1,k2)) if b else ch(-1,n,(k1,k2))
        tail=top(-3,n,(0,)) if d else ch(-3,n,(0,))
        return v**(-2*n*(n+2))/qi(n+1)*h(k1)*h(k2)*h(0)*shape(f,v**(2*k1))*shape(g,v**(2*k2))*pos(a,k1)*neg*pos(c,k2)*tail
    records=[];relations=[]
    for idx in range(args.start,args.start+count):
        lhs,rhs=swaps[idx];a=vector(F,176);a[lhs]=1;a[rhs]=-1
        for k1 in range(n+1):
            for k2 in range(n+1):
                if point_value(lhs,k1,k2)!=point_value(rhs,k2,k1):
                    raise ArithmeticError('literal actual two-index channel swap fails')
        finite=sum(((a.change_ring(K)*ambient).apply_map(lambda f:at(f,v**(2*k))).dot_product(states[k])
            for k in range(n+1)),F(0))
        if finite:raise ArithmeticError('genuine antisymmetric finite double box is nonzero')
        coeff=a*projection;flux=a.change_ring(K)*corrections
        if a.change_ring(K)*ambient!=flux.apply_map(shift)*M-flux+coeff.change_ring(K)*B:
            raise ArithmeticError('original176 symmetry reduction coefficient identity fails')
        lo=flux.apply_map(lambda f:at(f,F(1))).change_ring(F)*El
        transported=flux.apply_map(shift)*M
        up=(transported*Eu.change_ring(K)).apply_map(lambda f:at(f,e)).change_ring(F)
        up16=(transported*Epoint.change_ring(K)).apply_map(lambda f:at(f,e)).change_ring(F)
        actual_upper=up16.dot_product(vector(F,[states[n][i] for i in pointkeep]))
        if up.dot_product(A174[162:])!=actual_upper:
            raise ArithmeticError('genuine first-terminal constraints fail contracted16/12 upper comparison')
        relation=vector(F,1319);relation[1068:1198]=coeff
        relation[1198:1230]=-lo;relation[1230:1242]=up
        if relation.dot_product(actual):raise ArithmeticError('new lower-face symmetry loses actual source or endpoints')
        records.append(dict(original_pair_index=idx,original_ambient_swap_pair=[lhs,rhs],
            original_ambient_row176=a,quotient130=coeff,second_primitive44=flux,
            negative_lower32=-lo,positive_terminal12=up,canonical_contracted_terminal16=up16,
            original_k1_k2_reindexing_verified=True,actual_finite_double_box=finite,
            terminal12_source_requires_genuine_two_first_primitives=True))
        relations.append(relation)
    original_rows=matrix(F,relations)
    relay_checks=[];relay_inputs=[]
    if n<=3:
        rows=original_rows if n==2 else original_rows*source['color1319']
    else:
        colorpath=OUT/'actual_integrated_third_color_char0.sobj'
        color=load(str(colorpath))['coupled_color_transport174'];relay_inputs=[origin(colorpath)]
        reduced=original_rows.matrix_from_columns(list(range(1068,1242)))
        next_actual=A174
        for oldn in range(n-1,1,-1):
            oldN=v**oldn
            def color_at(f):
                xs=[v,oldN,F(1)];den=f.denominator().change_ring(F)(*xs)
                if not den:raise ArithmeticError('original strict lower color denominator fails')
                return F(f.numerator().change_ring(F)(*xs))/den
            C=color.apply_map(color_at).change_ring(F)
            old_actual=actual174(oldn,actual_first_states(oldn))
            if C*old_actual!=next_actual:raise ArithmeticError('literal174 lower color law fails independent finite boxes')
            if oldn==2 and C!=source['color1319'].matrix_from_rows_and_columns(list(range(1068,1242)),list(range(1068,1242))):
                raise ArithmeticError('original lower174 color differs from complete frozen Phi2')
            reduced=reduced*C;next_actual=old_actual
            relay_checks.append(dict(old_n=oldn,new_n=oldn+1,literal_source_coordinates=174,all_true_first_births_retained=True))
        rows=matrix(F,reduced.nrows(),1319);rows[:,1068:1242]=reduced
    actual2=source['actual_old1319']
    if any(rows*actual2):raise ArithmeticError('symmetry color relay loses actual source zero contraction')
    H=old['relation_matrix'];oldrank=int(H.rank());joined=H.stack(rows)
    piv=list(joined.transpose().pivots());basis=joined.matrix_from_rows(piv);cols=list(basis.pivots())
    inv=basis.matrix_from_columns(cols).inverse()
    def project(row):return row-vector(F,[row[i] for i in cols])*inv*basis
    targets={}
    for size in [4,8]:
        path=OUT/('actual_integrated_raw_row_collection_n2_rows'+str(size)+'_at_2.sobj')
        if path.exists():
            collection=load(str(path));U=matrix(F,[project(collection['rows'][i]) for i in collection['target_base_colors']])
            targets[str(size)]=dict(prefix_ranks=[int(U.matrix_from_rows(list(range(j))).rank()) for j in range(1,U.nrows()+1)],
                projected_nonzero=[sum(bool(x) for x in row) for row in U.rows()],artifact=origin(path))
    report=dict(status='actual_lower_third_finite_double_box_symmetry_relations',start=args.start,count=count,
        total_family_rows=len(swaps),field=dict(prime=1000003,v=4,n=2,k3=0),source_blocks=[1068,174,55,11,11],
        incoming_relation_rank=int(original_rows.rank()),pulled_relation_rank=int(rows.rank()),
        original_symmetry_color=n,original_color_to_fixed_n2=n>2,old_relation_rank=oldrank,new_relation_rank=len(piv),
        independent_new_relations=len(piv)-oldrank,all_actual_source_contractions_zero=True,
        direct_channel_point_swap_checks=count*(n+1)**2,actual_full16_terminal_contraction_retained=True,
        independently_defined_actual174_color_checks=relay_checks,
        original_quotient_elimination_retains_first_child_and_both_second_faces=True,
        symmetry_source_origin='finite double-box k1/k2 reindexing; alpha+2 middle at k3=0 equals first leaf; alpha-1 node symmetric',
        projected_target_collections=targets,characteristic_zero=False,kernel_source_instantiation_complete=False,
        terminal12_genuine_first_source_kernel_obligation_remains=True,stable_target_module_checked=False,ann_all_proved=False,
        input_artifacts=[origin(p) for p in [chartpath,lowerpath,terminalpath,pointpath,firstpath,sourcepath,projectionpath]]+relay_inputs,
        seconds=time.perf_counter()-started)
    stem='actual_integrated_lower_symmetry_relations_'+str(args.start)+'_'+str(count)+'_n'+str(n)+('_to_n2' if n>2 else '');path=OUT/(stem+'.sobj')
    atomic_save(path,dict(relations=rows,original_relations=original_rows,records=records,report=report));report.update(artifact=origin(path),atomic_literal_readback=True)
    (OUT/(stem+'.json')).write_text(json.dumps(report,indent=2)+'\n')
    print(json.dumps({k:v for k,v in report.items() if k!='input_artifacts'}),flush=True)


def assemble(started,total,through):
    oldpath=OUT/'actual_integrated_augmented_source_relation_projection_born_faces_first_terminal_n2.sobj'
    sourcepath=OUT/'actual_integrated_augmented_color1319_n2.sobj'
    old=load(str(oldpath));source=load(str(sourcepath));F=source['actual_old1319'].base_ring()
    coverage=set();shards=[];new=[]
    for jp in sorted(OUT.glob('actual_integrated_lower_symmetry_relations_*_n2.json')):
        report=json.loads(jp.read_text());path=Path(report['artifact']['path'])
        if report.get('original_color_to_fixed_n2',False):continue
        if origin(path)!=report['artifact']:raise ArithmeticError('immutable symmetry shard fingerprint changed')
        payload=load(str(path));ids=set(range(report['start'],report['start']+report['count']))
        if coverage&ids:raise ValueError('genuine symmetry relation shard coverage overlaps')
        if payload['report']['input_artifacts']!=report['input_artifacts']:
            raise ArithmeticError('genuine symmetry coefficient/source provenance changed')
        coverage|=ids;new+=list(payload['relations'].rows());shards.append(dict(report_path=str(jp),**origin(path)))
    if coverage!=set(range(total)):raise ValueError('genuine symmetry family is incomplete')
    for color in range(3,through+1):
        coverage=set()
        for jp in sorted(OUT.glob('actual_integrated_lower_symmetry_relations_*_n'+str(color)+'_to_n2.json')):
            report=json.loads(jp.read_text());path=Path(report['artifact']['path'])
            if origin(path)!=report['artifact']:raise ArithmeticError('immutable relayed symmetry shard fingerprint changed')
            payload=load(str(path));ids=set(range(report['start'],report['start']+report['count']))
            if coverage&ids:raise ValueError('color symmetry relay shards overlap')
            if payload['report']['input_artifacts']!=report['input_artifacts']:
                raise ArithmeticError('color symmetry coefficient/source provenance changed')
            coverage|=ids;new+=list(payload['relations'].rows());shards.append(dict(report_path=str(jp),**origin(path)))
        if coverage!=set(range(total)):raise ValueError('color symmetry relay family is incomplete')
    H=old['relation_matrix'].stack(matrix(F,new));piv=list(H.transpose().pivots());basis=H.matrix_from_rows(piv)
    cols=list(basis.pivots());inv=basis.matrix_from_columns(cols).inverse()
    if H!=H.matrix_from_columns(cols)*inv*basis:raise ArithmeticError('all original symmetry/old source rows fail exact pivot coverage')
    actual=source['actual_old1319']
    if any(H*actual):raise ArithmeticError('enlarged genuine source relations fail actual source')
    def reduce(row):
        weights=vector(F,[row[j] for j in cols])*inv;remainder=row-weights*basis
        if any(remainder[j] for j in cols):raise ArithmeticError('enlarged source pivot elimination failed')
        return dict(original=row,weights=weights,remainder=remainder)
    collections={};projected={}
    for size in [4,8]:
        path=OUT/('actual_integrated_raw_row_collection_n2_rows'+str(size)+'_at_2.sobj')
        if path.exists():
            collection=load(str(path));U=matrix(F,[reduce(collection['rows'][i])['remainder'] for i in collection['target_base_colors']])
            if any(U*actual):raise ArithmeticError('enlarged symmetry projection loses transported actual target zeros')
            projected[str(size)]=U;collections[str(size)]=dict(artifact=origin(path),
                prefix_ranks=[int(U.matrix_from_rows(list(range(j))).rank()) for j in range(1,U.nrows()+1)],
                projected_nonzero=[sum(bool(x) for x in row) for row in U.rows()])
    joined=load(str(OUT/'actual_integrated_joined_raw_target1319_n2.sobj'))['joined_raw_target']['fixed_raw_target_row1319']
    horner=load(str(OUT/'actual_integrated_raw_target_horner_n2_at_2.sobj'))['row1319']
    reductions={name:reduce(row) for name,row in [('joined',joined),('horner',horner),('difference',horner-joined)]}
    report=dict(status='genuine_lower_symmetry_augmented_source_projection_complete',
        field=dict(prime=1000003,v=4,n=2),source_blocks=[1068,174,55,11,11],
        old_relation_rows=int(old['relation_matrix'].nrows()),genuine_lower_double_box_symmetry_rows=total,
        actual_symmetry_colors=list(range(2,through+1)),relayed_symmetry_rows=total*(through-2),
        coupled_relation_rows=H.nrows(),exact_relation_rank=len(piv),independent_new_relations=len(piv)-309,
        remaining_augmented_coordinate_dimension=1319-len(piv),projected_target_collections=collections,
        projected_nonzero={name:sum(bool(x) for x in r['remainder']) for name,r in reductions.items()},
        target_representatives_equal_mod_genuine_relations=not any(reductions['difference']['remainder']),
        all_original_endpoints_and_child_sources_retained=True,characteristic_zero=False,
        kernel_source_instantiation_complete=False,stable_target_module_checked=False,ann_all_proved=False,
        input_artifacts=[origin(oldpath),origin(sourcepath)],shards=shards,seconds=time.perf_counter()-started)
    stem='actual_integrated_augmented_source_relation_projection_lower_symmetry'+('_through'+str(through) if through>2 else '')+'_n2';path=OUT/(stem+'.sobj')
    atomic_save(path,dict(relation_matrix=H,independent_relation_rows=piv,pivot_columns=cols,pivot_inverse=inv,
        reductions=reductions,transported_raw_collection_projections=projected,report=report))
    report.update(artifact=origin(path),atomic_literal_readback=True)
    (OUT/(stem+'.json')).write_text(json.dumps(report,indent=2)+'\n')
    print(json.dumps({k:v for k,v in report.items() if k not in ['input_artifacts','shards']}),flush=True)


if __name__=='__main__':main()

"""Bounded actual174 finite-source differences pulled through frozen Phi2.

Derive next-color third differences with both genuine endpoints, reduce the
upper174 into born3 box/lower/terminal sources, then apply the full checked
color transition. The enlarged relation space is a finite-field diagnostic.
"""
import argparse,hashlib,json,sys,time
from pathlib import Path
ROOT=Path(__file__).resolve().parents[2]
sys.path[:0]=[str(ROOT/'aj'),str(ROOT/'aj/bench')]
from sage.all import load,save,matrix,vector
from certificate_811_local import OUT
from certificate_811_integrated_augmented_pullback import OriginalData,ActualFiber


def origin(p):return dict(path=str(p),sha256=hashlib.sha256(p.read_bytes()).hexdigest(),bytes=p.stat().st_size)


def main():
    ap=argparse.ArgumentParser(description=__doc__);ap.add_argument('--family',choices=['zero','linear','frame','constant'],default='zero')
    ap.add_argument('--start',type=int,default=0);ap.add_argument('--count',type=int,default=32)
    args=ap.parse_args();started=time.perf_counter()
    if args.start<0 or not 1<=args.count<=64:raise ValueError('each third-relation relay child derives at most64 rows')
    data=OriginalData();f=ActualFiber(data,3);F,K,Z=f.F,f.K,f.Z;b=f.born
    sourcepath=OUT/'actual_integrated_augmented_color1319_n2.sobj';source=load(str(sourcepath))
    Phi=source['color1319'];old=source['actual_old1319'];new=source['actual_new1319']
    if Phi*old!=new:raise ArithmeticError('full actual source/color transition readback changed')
    if args.family=='zero':basis=matrix.identity(F,174);shape=1/Z-1/f.x0
    elif args.family=='linear':
        def infinity(g):
            a,d=g.numerator(),g.denominator()
            if a.degree()>d.degree():raise ArithmeticError('actual174 index connection has an unretained positive infinity degree')
            return F(a.leading_coefficient()/d.leading_coefficient()) if a.degree()==d.degree() else F(0)
        A=f.q*f.M.apply_map(infinity).change_ring(F)-matrix.identity(F,174);basis=A.left_kernel().basis_matrix();shape=Z-f.x0
    elif args.family=='frame':
        A=f.M.apply_map(lambda g:f.at(g,f.u/f.q)).change_ring(F);basis=A.left_kernel().basis_matrix();shape=1/(Z-f.u)-1/(f.x0-f.u)
    else:
        A=f.M.apply_map(lambda g:f.at(g*(Z-f.e),f.e)).change_ring(F);basis=A.left_kernel().basis_matrix();shape=K(1)
    count=min(args.count,basis.nrows()-args.start)
    if count<=0:raise ValueError('requested actual174 finite-difference family rows do not exist')
    El=f.El.apply_map(lambda g:b.at(g,F(1))).change_ring(F);Eu=f.Eu.apply_map(lambda g:b.at(g,f.e)).change_ring(F)
    incoming=[];records=[]
    for i in range(args.start,args.start+count):
        primitive=basis.row(i).change_ring(K)*shape;literal=f.delta(primitive)
        coeff,correction,_,_=f.reduce(literal);primitive-=correction
        if f.delta(primitive)!=f.weighted(coeff):raise ArithmeticError('actual next174 finite-difference coefficient row replay fails')
        lower=primitive.apply_map(lambda g:f.at(g,F(1))).change_ring(F)
        upper=(primitive.apply_map(f.shift)*f.M).apply_map(lambda g:f.at(g,f.e)).change_ring(F)
        born_box=upper[:130].change_ring(b.K)*f.B*f.E;bc,bp,bl,bu=b.reduce(born_box)
        born_lower=upper[130:162]*El+bl;born_upper=upper[162:]*Eu+bu
        row=vector(F,list(coeff)+list(lower)+list(-bc)+list(-born_lower)+list(-born_upper))
        if row.dot_product(new):raise ArithmeticError('genuine next174 finite difference fails the independently defined actual n3 source')
        incoming.append(row);records.append(dict(original_family=args.family,original_row=i,third_primitive174=primitive,
            third_coefficient1068=coeff,lower174=lower,canonical_upper174=upper,genuine_born3_box11=born_box,
            genuine_born3_primitive11=bp,genuine_born3_coefficient55=bc,genuine_born3_lower11=born_lower,genuine_born3_terminal11=born_upper))
    incoming=matrix(F,incoming);pulled=incoming*Phi
    if any(incoming*new) or any(pulled*old):raise ArithmeticError('actual full color relay loses the finite-source zero contractions')
    priorpath=OUT/'actual_integrated_genuine_relation_color_relay_n3_to_n2.sobj';prior=load(str(priorpath))
    H=matrix(F,list(prior['relation_matrix'].rows())+list(pulled.rows()));ids=list(H.transpose().pivots());B=H.matrix_from_rows(ids)
    cols=list(B.pivots());inverse=B.matrix_from_columns(cols).inverse()
    if H!=H.matrix_from_columns(cols)*inverse*B:raise ArithmeticError('all transported source relations fail literal independent coverage')
    def reduce(row):
        weights=vector(F,[row[j] for j in cols])*inverse;remaining=row-weights*B
        if any(remaining[j] for j in cols):raise ArithmeticError('third relation relay pivot elimination fails')
        return dict(original=row,weights=weights,remainder=remaining)
    projected={name:reduce(rec['original']) for name,rec in prior['raw_projections'].items()}
    cp=OUT/'actual_integrated_raw_row_collection_n2_rows4_at_2.sobj';collection=load(str(cp))
    U=matrix(F,[collection['rows'][j] for j in collection['target_base_colors']]);Up=matrix(F,[reduce(r)['remainder'] for r in U.rows()])
    if any(H*old) or any(Up*old):raise ArithmeticError('enlarged third relation projection loses actual source contractions')
    report=dict(status='actual_next_third_finite_relation_color_relay_complete',family=args.family,start=args.start,count=count,total_family_rows=basis.nrows(),
        field=dict(v=4,prime=1000003,old_n=2,new_n=3),source_blocks=[1068,174,55,11,11],
        incoming_relation_rank=incoming.rank(),transported_relation_rank=pulled.rank(),previous_relation_rank=len(prior['independent_relation_rows']),
        enlarged_relation_rows=H.nrows(),enlarged_relation_rank=B.nrows(),new_independent_source_relations=B.nrows()-len(prior['independent_relation_rows']),
        projected_nonzero={name:sum(bool(a) for a in rec['remainder']) for name,rec in projected.items()},
        transported_raw_target_prefix_ranks=[int(Up.matrix_from_rows(list(range(i))).rank()) for i in range(1,5)],
        transported_raw_target_projected_nonzero=[sum(bool(a) for a in row) for row in Up.rows()],
        all_original_endpoints_and_true_born3_box_retained=True,complete_actual_color_transition_read_back=True,
        characteristic_zero=False,kernel_finite_source_and_transition_instantiation_complete=False,
        stable_fixed_raw_target_collection_proved=False,ann_all_proved=False,seconds=time.perf_counter()-started,
        original_source_artifacts=data.fingerprints,original_finite_artifacts=[origin(p) for p in [sourcepath,priorpath,cp]])
    stem='actual_integrated_third_relation_color_relay_'+args.family+'_'+str(args.start)+'_'+str(count)+'_n3_to_n2'
    path=OUT/(stem+'.sobj');tmp=OUT/(stem+'_writing.sobj')
    if path.exists():raise ValueError('preserve immutable bounded third relation relay shard')
    payload=dict(incoming_relations=incoming,incoming_source_recipes=records,transported_relations=pulled,relation_matrix=H,
        independent_relation_rows=ids,pivot_columns=cols,pivot_inverse=inverse,raw_projections=projected,
        transported_raw_collection_projection=Up,report=report)
    save(payload,str(tmp))
    if load(str(tmp))!=payload:raise ArithmeticError('bounded third relation relay atomic readback fails')
    tmp.replace(path);report.update(artifact=origin(path),atomic_literal_readback=True)
    (OUT/(stem+'.json')).write_text(json.dumps(report,indent=2,default=int)+'\n')
    print(json.dumps({k:v for k,v in report.items() if k not in ['original_source_artifacts','original_finite_artifacts']},default=int),flush=True)


if __name__=='__main__':main()

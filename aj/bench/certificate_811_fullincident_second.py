"""Coupled second-axis reduction of the ACTUAL complete firstincident source.

Retain every reachable quotient state and all first-axis physical corrections.
This fiber stage searches pole classes over GF(p)(X2,X3), not numeric windows.
Original stored Ahat is fixed; no projected sector is silently discarded.
"""
import argparse,hashlib,json,sys,time
from pathlib import Path
ROOT=Path(__file__).resolve().parents[2];sys.path[:0]=[str(ROOT/'aj'),str(ROOT/'aj/bench')]
from sage.all import GF,PolynomialRing,load,save,matrix,vector,DiGraph
from certificate_811_local import OUT

def main():
    ap=argparse.ArgumentParser(description=__doc__);ap.add_argument('--colors',type=int,default=14);ap.add_argument('--source-only',action='store_true');ap.add_argument('--chart',choices=['regular12','boundary13'],default='boundary13');args=ap.parse_args();stem='fullincident_'+args.chart;start=time.perf_counter()
    chart=load(str(OUT/(stem+'_quotient_formal.sobj')));initial=load(str(OUT/(stem+'_firstaxis_fiber_colors14.sobj')));network=load(str(OUT/'network_flat_state.sobj'))
    geometry=json.loads((OUT/(stem+'_geometry.json')).read_text());keep=geometry['actual_readout_reachable_indices'];dim=len(keep);physicaldim=chart['physical_full16_basis'].nrows()
    F=GF(1000003);v=F(2);N=F(3);B=PolynomialRing(F,'X3');K=B.fraction_field();Z=K(B.gen());R=PolynomialRing(K,'X2');Y=R.gen();L=R.fraction_field()
    def formal(f,offset=0):
        def pol(p):
            out=R(0)
            for (a,b,c,d),z in p.dict().items():out+=F(z)*v**(a+offset*b)*N**b*Y**c*Z**d
            return out
        return L(pol(f.numerator()))/pol(f.denominator())
    def coefficient(f):
        return L(R({int(i):K(z) for i,z in f.numerator().dict().items()}))/R({int(i):K(z) for i,z in f.denominator().dict().items()})
    def network_coeff(f,offset=0):
        def pol(p):
            out=R(0)
            for (a,b,c,d,e),z in p.dict().items():
                if c or d%2 or e%2:raise ArithmeticError('tail source unexpected first/odd index')
                out+=F(z)*v**(a+offset*b)*N**b*Y**(d//2)*Z**(e//2)
            return out
        return L(pol(f.numerator()))/pol(f.denominator())
    T2=chart['transports'][0].matrix_from_rows_and_columns(keep,keep).apply_map(formal).change_ring(L)
    for A in chart['transports']:
        if any(A[i,j] for i in keep for j in range(physicaldim) if j not in keep):raise ArithmeticError('readout quotient is not actually invariant')
    tail=matrix.identity(L,4);fr2=L(1);fr3=K(1);sources=[]
    raw=json.loads((ROOT/'out/qholo/8_11_ahat.json').read_text());operator=[F(0)]*14
    pv={e:v**(-2*e) for e in {row[2] for row in raw['coefficients']}};pn={j:N**(-2*j) for j in {row[1] for row in raw['coefficients']}}
    for b,j,e,c in raw['coefficients']:operator[b]+=F(c)*pv[e]*pn[j]
    for rec in initial['records'][:args.colors]:
        r=rec['color']
        if r:
            A=network['vertex_transports'][2][-1].apply_map(lambda f:network_coeff(f,r-1)).change_ring(L)
            C=network['vertex_transports'][3][-1].apply_map(lambda f:network_coeff(f,r-1)).change_ring(L)
            tail=A.tensor_product(C)*tail
            fr2*=L(v**(2*r)*N**2-Y)/(v**(2*r+2)*N**2*Y-1);fr3*=K(v**(2*r)*N**2-Z)/(v**(2*r+2)*N**2*Z-1)
        gamma=N**(-4*r)*v**(-2*r*r)*(v**2*N**2-1)/(v**(2*r+2)*N**2-1)
        row=vector(L,[coefficient(a)*b for a in rec['remainder_coefficients'] for b in tail.row(0)])*gamma*fr2*fr3
        if any(row[j] for j in range(physicaldim) if j not in keep):raise ArithmeticError('actual original source reaches claimed unused state')
        src=vector(L,[row[i] for i in keep]);sources.append(dict(color=r,source=src,tail_ordered_source_prefix=tail.row(0),remaining_scalar_weight=gamma*fr2*fr3))
    report=dict(actual_full16_source_retained=True,physical_firstaxis_chart_dimension=physicaldim,actual_readout_invariant_dimension=dim,actual_readout_original_indices=keep,
        colors=len(sources),original_fixed_Ahat_sha256=hashlib.sha256((ROOT/'out/qholo/8_11_ahat.json').read_bytes()).hexdigest(),characteristic_zero=False,formal_indices=['X2','X3'],prime=1000003,v=2,N=3,ann_all_proved=False,seconds=time.perf_counter()-start)
    save(dict(field=K,connection=T2,sources=sources,operator_coefficients=operator,report=report),str(OUT/(stem+'_second_source_fiber.sobj')))
    (OUT/(stem+'_second_source_fiber.json')).write_text(json.dumps(report,indent=2)+'\n');print(json.dumps(dict(phase='complete_source44_assembled',**report)),flush=True)
    if args.source_only:return
    def at(f,z):return f.numerator()(z)/f.denominator()(z)
    def shift(f):return L(f.numerator()(v**2*Y))/f.denominator()(v**2*Y)
    def delta(b):return b.apply_map(shift)*T2-b
    graph=DiGraph([list(range(dim)),[(i,j) for i in range(dim) for j in range(dim) if T2[i,j]]],format='vertices_and_edges',loops=True)
    components=graph.strongly_connected_components();which={i:j for j,c in enumerate(components) for i in c}
    dag=DiGraph([list(range(len(components))),list({(which[i],which[j]) for i,j in graph.edges(labels=False) if which[i]!=which[j]})],format='vertices_and_edges')
    order=[sorted(components[j]) for j in dag.topological_sort()]
    inverse_cache={};reduction_records=[];x0=v**2*N**2
    def row_solve(rhs,a):
        if a not in inverse_cache:
            A=T2.apply_map(lambda f:at(f,a)).change_ring(K);inverses=[]
            for block in order:
                sub=A.matrix_from_rows_and_columns(block,block);inv=sub.inverse()
                if inv*sub!=matrix.identity(K,len(block)):raise ArithmeticError('source block inverse mismatch')
                inverses.append(inv)
            inverse_cache[a]=(A,inverses)
        A,inverses=inverse_cache[a];out=vector(K,dim);done=[]
        for block,inv in zip(order,inverses):
            forcing=vector(K,[rhs[j]-sum(out[i]*A[i,j] for i in done) for j in block]);sol=forcing*inv
            for i,c in zip(block,sol):out[i]=c
            done+=block
        if out*A!=rhs:raise ArithmeticError('full44 source residue inverse replay')
        return out
    def leading_pole(f,a):
        D=f.denominator();m=0
        while not D(a):
            D,rem=D.quo_rem(Y-a)
            if rem:raise ArithmeticError('pole division failed')
            m+=1
        return m,K(f.numerator()(a)/D(a)) if m else K(0)
    for rec in sources:
        r=rec['color'];original=rec['source'];t=vector(L,original);flux=vector(L,dim);pieces=[]
        for kind in ['negative','positive']:
            for j in range(r+1,2 if kind=='negative' else 1,-1):
                a=1/(v**(2*j)*N**2) if kind=='negative' else v**(2*j)*N**2
                while any(not f.denominator()(a) for f in t):
                    local=[leading_pole(f,a) for f in t];m=max(z[0] for z in local);lead=vector(K,[z[1] if z[0]==m else 0 for z in local])
                    C=v**(2*m)*row_solve(lead,a) if kind=='negative' else -lead;alpha=v**2*a if kind=='negative' else a
                    piece=C.change_ring(L)*(L(1)/(Y-alpha)**m-1/(x0-alpha)**m);difference=delta(piece);t-=difference;flux+=piece
                    pieces.append(dict(kind=kind,index=j,multiplicity=m,coefficient=C,flux_pole=alpha,exact_local_rewrite=True))
                    if max(leading_pole(f,a)[0] for f in t)>=m:raise ArithmeticError('full44 moving pole not eliminated')
        if original!=delta(flux)+t:raise ArithmeticError('actual44 complete source replay fails')
        if any(f.numerator()(x0) for f in flux):raise ArithmeticError('full44 upper normalization failed')
        denoms=[]
        for f in t:
            denoms.append(dict(factors=[dict(polynomial=list(map(str,p.list())),multiplicity=int(m)) for p,m in f.denominator().factor()],numerator_degree=int(f.numerator().degree()),denominator_degree=int(f.denominator().degree())))
        reduction_records.append(dict(color=r,source=original,flux=flux,remainder=t,pieces=pieces,remainder_profiles=denoms,exact_original_source44_replay=True))
        save(dict(field=K,connection=T2,records=reduction_records,operator_coefficients=operator,block_order=order,report=report),str(OUT/(stem+'_second_moving_prefix.sobj')))
        print(json.dumps(dict(phase='complete_source44_second_moving_reduced',color=r,moving_pieces=len(pieces),residual_nonzero_coordinates=sum(bool(f) for f in t),max_residual_den_degree=max(int(f.denominator().degree()) for f in t),seconds=time.perf_counter()-start)),flush=True)
    report.update(exact_original_full44_moving_replays=len(reduction_records),remaining_zero_self_base_infinity_solver_open=True,second_axis_fully_eliminated=False,seconds=time.perf_counter()-start)
    (OUT/(stem+'_second_moving.json')).write_text(json.dumps(report,indent=2)+'\n');print(json.dumps(report),flush=True)
if __name__=='__main__':main()

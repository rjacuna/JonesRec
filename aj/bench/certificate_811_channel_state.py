"""Construct a finite flat shift state for a two-index Newton channel.

Five elementary source coordinates (four contiguous channel values and the
added top summand) obey source-derived transport laws. Compatibility defects
give independently derived source relations; their shift closure reduces the
state. This is rational algebra until each local source law and every support
transition is proved in Lean. Never assume an output annihilator.
"""
import argparse
from functools import lru_cache
import json
from math import prod
from pathlib import Path
import sys
import time
ROOT=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(ROOT/'aj'))
from sage.all import QQ,PolynomialRing,matrix,lcm,gcd,load,save
from certificate_811_channels import setup
from certificate_811_local import OUT
from rational_identity import flatten_terms
from certificate_811_artifact import rational


def source_replay(alpha,K,embedding,transports,max_color):
    v=QQ(2);qi=lambda m:(v**m-v**(-m))/(v-v**(-1))
    @lru_cache(None)
    def fact(m):return prod((qi(j) for j in range(1,m+1)),start=QQ(1))
    @lru_cache(None)
    def term(j,k,l):
        if j<max(k,l):return QQ(0)
        return (-1 if alpha%2 and j%2 else 1)*v**(alpha*j*(j+1))*qi(2*j+1)*\
            fact(j+k)*fact(j+l)/(fact(j-k)*fact(j-l))
    @lru_cache(None)
    def channel(n,k,l):return sum((term(j,k,l) for j in range(n+1)),QQ(0))
    def state(n,k,l):
        return matrix(QQ,2,1,[channel(n,k,l),term(n+1,k,l)])
    checks=0
    for n in range(max_color+1):
        for k in range(n+1):
            for l in range(n+1):
                def entry(f):
                    return QQ(f.numerator()(v,v**n,v**k,v**l))/f.denominator()(v,v**n,v**k,v**l)
                s=state(n,k,l)
                expected=matrix(QQ,5,1,[channel(n,k,l),channel(n,k+1,l),channel(n,k,l+1),
                                         channel(n,k+1,l+1),term(n+1,k,l)])
                if embedding.apply_map(entry).change_ring(QQ)*s!=expected:
                    raise ArithmeticError(('source embedding replay failed',alpha,n,k,l))
                for M,destination in zip(transports,[(n,k+1,l),(n,k,l+1),(n+1,k,l)]):
                    if M.apply_map(entry).change_ring(QQ)*s!=state(*destination):
                        raise ArithmeticError(('source transport replay failed',alpha,n,k,l,destination))
                    checks+=1
    return checks


def setup_state(alpha):
    p,_=setup(alpha)
    cert=load(str(OUT/f'channel_{alpha}_order2_degree12.sobj'))
    if not p.verify(cert['coefficients'],cert['certificates']):
        raise ArithmeticError('component certificate does not replay')
    T=p.K.ring();K=p.K
    v,N,V,W=map(K,T.gens())
    qi=lambda x:(x-1/x)/(v-1/v)
    c=list(map(K,cert['coefficients']))
    def shift(f,i):
        xs=list(map(K,T.gens()));xs[i]*=v
        f=K(f)
        return K(f.numerator()(*xs))/f.denominator()(*xs)
    sk=lambda f:shift(f,2)
    sl=lambda f:shift(f,3)
    sn=lambda f:shift(f,1)
    swap=lambda f:K(f.numerator()(v,N,W,V))/f.denominator()(v,N,W,V)
    z=[-c[0]/c[2],-c[1]/c[2]]
    zs=list(map(sl,z));w=list(map(swap,z));ws=list(map(sk,w))
    Mk=matrix(K,[[0,1,0,0,0],z+[0,0,0],[0,0,0,1,0],
                  [0,0]+zs+[0],[0,0,0,0,qi(v**2*N*V)*qi(v*N/V)]])
    Ml=matrix(K,[[0,0,1,0,0],[0,0,0,1,0],
                  [w[0],0,w[1],0,0],[0,ws[0],0,ws[1],0],
                  [0,0,0,0,qi(v**2*N*W)*qi(v*N/W)]])
    rk=Mk[4,4];rl=Ml[4,4]
    D=v*N
    rn=(-1 if alpha%2 else 1)*v**(2*alpha)*D**(2*alpha)*qi(v**3*D**2)/qi(v*D**2)
    for X in [V,W]: rn*=qi(v*D*X)/qi(v*D/X)
    Mn=matrix.identity(K,5)
    for i,x in enumerate([1,rk,rl,rk*rl]): Mn[i,4]=x
    Mn[4,4]=rn
    return K,[Mk,Ml,Mn],[sk,sl,sn]


def normalize_row(row):
    if not any(row):return None
    K=row.base_ring();T=K.ring()
    d=lcm([x.denominator() for x in row])
    numerators=[T(d*x) for x in row]
    c=gcd(numerators)
    return [K(x//c) for x in numerators]


def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--alpha',type=int,choices=[-1,2],default=-1)
    ap.add_argument('--max-color',type=int,default=4)
    args=ap.parse_args();start=time.perf_counter()
    K,transports,shifts=setup_state(args.alpha)
    rows=[]
    for i in range(3):
        for j in range(i):
            H=transports[i].apply_map(shifts[j])*transports[j]-transports[j].apply_map(shifts[i])*transports[i]
            for row in H.rows():
                normalized=normalize_row(row)
                if normalized:rows.append(normalized)
    C=matrix(K,rows).row_space().basis_matrix()
    history=[int(C.rank())]
    print(json.dumps(dict(alpha=args.alpha,phase='compatibility',constraint_rank=history[-1],
                          source_dimension=5,seconds=time.perf_counter()-start)),flush=True)
    for iteration in range(5):
        candidates=list(C.rows())
        for M,s in zip(transports,shifts):
            moved=C.apply_map(s)*M
            for row in moved.rows():
                normalized=normalize_row(row)
                if normalized:candidates.append(normalized)
        next_C=matrix(K,candidates).row_space().basis_matrix()
        history.append(int(next_C.rank()))
        print(json.dumps(dict(alpha=args.alpha,phase='constraint_closure',iteration=iteration,
                              rank=history[-1],seconds=time.perf_counter()-start)),flush=True)
        if next_C.row_space()==C.row_space():
            C=next_C;break
        C=next_C
    else:raise RuntimeError('bounded constraint closure did not stabilize')
    pivots=C.pivots();free=[i for i in range(5) if i not in pivots]
    if not free:raise ArithmeticError('compatibility constraints killed the nonzero source')
    # Canonical source embedding: selected free coordinates are unchanged.
    embed=matrix(K,5,len(free))
    for j,i in enumerate(free):embed[i,j]=1
    for i,row in zip(pivots,C.rows()):
        for j,f in enumerate(free):embed[i,j]=-row[f]
    reduced=[]
    for M,s in zip(transports,shifts):
        m=(M*embed).matrix_from_rows(free)
        if M*embed!=embed.apply_map(s)*m:
            raise ArithmeticError('source quotient transport does not close')
        reduced.append(m)
    for i in range(3):
        for j in range(i):
            if reduced[i].apply_map(shifts[j])*reduced[j]!=reduced[j].apply_map(shifts[i])*reduced[i]:
                raise ArithmeticError('reduced transports are not flat')
    # Use [Z(n,k,l), added_top_term] as the practical source coordinates.
    # The canonical free chart [Z(k+1,l+1),top] obscures the readout and
    # creates unnecessary shifted rational coefficients in fixed targets.
    source_chart=embed.matrix_from_rows([0,4])
    inverse_chart=source_chart.inverse()
    source_embedding=embed*inverse_chart
    source_transports=[source_chart.apply_map(s)*m*inverse_chart
                       for m,s in zip(reduced,shifts)]
    for M,m,s in zip(transports,source_transports,shifts):
        if M*source_embedding!=source_embedding.apply_map(s)*m:
            raise ArithmeticError('source-coordinate chart transport failed')
    replay_checks=source_replay(args.alpha,K,source_embedding,source_transports,args.max_color)
    result=dict(alpha=args.alpha,constraints=C,embedding=embed,free_coordinates=free,
                transports=reduced,original_transports=transports,
                source_coordinate_row=list(embed.row(0)),constraint_rank_history=history,
                source_chart_embedding=source_embedding,source_chart_transports=source_transports,
                source_chart_coordinate_names=['Z(n,k,l)','summand(n+1,k,l)'],
                exact_flatness_verified=True,source_laws_proved_in_Lean=False,
                support_transitions_proved=False,boundaries_certified=False)
    save(result,str(OUT/f'channel_{args.alpha}_flat_state.sobj'))
    report=dict(alpha=args.alpha,original_source_dimension=5,reduced_dimension=len(free),
                free_coordinates=free,constraint_rank_history=history,
                exact_embedding_transport_checks=3,exact_flatness_checks=3,
                exact_rational_source_transport_checks=replay_checks,
                seconds=time.perf_counter()-start,source_laws_proved_in_Lean=False,
                support_transitions_proved=False,fixed_Ahat_certified=False)
    (OUT/f'channel_{args.alpha}_flat_state.json').write_text(json.dumps(report,indent=2)+'\n')
    portable=dict(alpha=args.alpha,variables=list(K.ring().variable_names()),
                  coordinates=['Z(n,k,l)','summand(n+1,k,l)'],
                  embedding=[rational(x) for x in source_embedding.list()],
                  embedding_shape=[5,2],transports=[dict(shape=[2,2],entries=[rational(x) for x in M.list()])
                                                   for M in source_transports],
                  transport_order=['k','l','n'],source_replay_checks=replay_checks,
                  chart_genericity_proved_in_Lean=False,source_laws_proved_in_Lean=False)
    (OUT/f'channel_{args.alpha}_flat_state_portable.json').write_text(json.dumps(portable,separators=(',',':'))+'\n')
    print(json.dumps(report),flush=True)


if __name__=='__main__':main()

"""H-guided Newton-system unboiling at a finite-field skein parameter.

Consume geometric U, keep stored H fixed, and seek a rational embedding.
Check the whole rational s identity and the zero-extension boundaries.
Finite-field data are reconstruction inputs, never an all-q proof.
"""
import argparse
import hashlib
import json
import os
import time
from pathlib import Path

from sage.all import GF,PolynomialRing,matrix,vector
from newton_trace_intertwiner import NewtonTraceSystem
from skein_store import Store,digest
from trefoil_pipeline import ROOT,DEFAULT_DB
from figure_eight_pipeline import immutable_export


def boundaries(system,F,initial,seeds):
    """Check finite boundaries only; finite-field q has finite order."""
    K=system.K;base=system.base;q=base(system.q);s=system.s;d=system.order
    at_scalar=lambda c,k:base(K(c)(s=q**k))
    values=list(map(base,seeds));m=len(system.Uj)-1
    if len(values)!=d:raise ValueError('wrong independent scalar seed count')
    for k in range(m):
        values.append(-sum(at_scalar(system.H[j],k)*values[k+j] for j in range(d))/at_scalar(system.H[d],k))
    zero=vector(base,system.rank)
    def at(k):
        return matrix(base,F(s=q**k))*vector(base,values[k:k+d]) if k>=0 else zero
    if at(0)!=vector(base,initial):raise ValueError('independent initial vector mismatch')
    cache={}
    def zpower(j,k):
        if k<0:return zero
        key=j,k
        if key not in cache:
            cache[key]=at(k) if j==0 else at_scalar(system.a,k)*zpower(j-1,k)+zpower(j-1,k-1)
        return cache[key]
    for k in range(m):
        lhs=at_scalar(system.lam,k)*at(k)+at_scalar(system.beta,k)*at(k+1)
        rhs=sum((matrix(base,U)*zpower(j,k) for j,U in enumerate(system.Uj)),zero)
        if lhs!=rhs:raise ValueError('zero-extension boundary mismatch at %s'%k)
    return list(range(m))


def run(trace_task,max_degree=12,wait_pid=None):
    store=Store(DEFAULT_DB);source=hashlib.sha256(Path(__file__).read_bytes()).hexdigest()
    print('WAITING for geometric trace',trace_task,flush=True)
    while True:
        trace=store.get(trace_task,'result',0)
        if trace is not None:break
        if wait_pid is None:raise ValueError('geometric trace has not completed')
        try:os.kill(wait_pid,0)
        except ProcessLookupError:raise RuntimeError('geometric worker ended before completing trace; retain its saved nodes')
        time.sleep(30)
    started=time.time();prime=trace['design']['prime'];field=GF(prime)
    P=PolynomialRing(field,'s');K=P.fraction_field();s=K.gen()
    Z=PolynomialRing(field,'z');U=matrix(Z,trace['U']);q=field(trace['q']);v=field(trace['v'])
    H=[sum(field(c)*s**j for i,j,c in trace['H_coefficients'] if i==r) for r in range(5)]
    degree_U=max(c.degree() for c in U.list())
    Uj=[matrix(K,7,7,lambda i,j:U[j,i][h]) for h in range(degree_U+1)]
    system=NewtonTraceSystem(Uj,H,q,v,s)
    seed_path=ROOT/'aj/data/six_three_unboil_8e74e05bc0437ba5.json'
    seed_data=json.loads(seed_path.read_text())
    if seed_data['input_C_candidate']['revision']!=trace['H_revision']:raise ValueError('H revision mismatch')
    QQq=PolynomialRing(__import__('sage.all',fromlist=['QQ']).QQ,'q').fraction_field()
    def seed_value(c):
        f=QQq(c)
        return sum(field(a)*q**i for i,a in f.numerator().dict().items())/sum(field(a)*q**i for i,a in f.denominator().dict().items())
    seeds=list(map(seed_value,seed_data['initial_C']))
    A=field(trace['design']['parameter']);delta=-A**2-A**-2
    initial=[delta**j for j in range(7)]
    design={'schema':'six-three-modular-rational-Newton-v1','trace_task':trace_task,'trace_sha256':digest(trace),
            'source_sha256':source,'seed_sha256':digest(seed_data),'max_degree':max_degree,
            'Newton_source':hashlib.sha256(Path(__file__).with_name('newton_trace_intertwiner.py').read_bytes()).hexdigest()}
    task=digest(design);store.put(task,'input',0,design)
    old=store.get(task,'result',0)
    if old is not None:print('REUSED',task,flush=True);return old
    # Finite rational families, including the nonmonomial singular factors
    # of H at shifts -1,0,1. A failed family is not nonexistence.
    denominators=[K(1),K(H[0]),K(H[-1]),K(H[0]*H[-1])]
    denominators.extend([K(H[j](s=q*s)*H[j](s=s/q)) for j in (0,4)])
    seen=set();found=None
    for denominator in denominators:
        label=str(denominator)
        if label in seen:continue
        seen.add(label);print('SEARCH denominator',label,flush=True)
        F=system.find(max_degree=max_degree,denominator=denominator)
        if F is None:
            store.put(task,'search',len(seen),{'denominator':label,'found':False});continue
        assert system.residual(F)==0
        try:checked=boundaries(system,F,initial,seeds)
        except (ValueError,ZeroDivisionError) as error:
            store.put(task,'search',len(seen),{'denominator':label,'found':True,'boundary_passed':False,'reason':str(error)})
            continue
        found=F;break
    result={'design':design,'task':task,'embedding_found':found is not None,
            'generic_quantum_peripheral_membership_proved':False,'actual_C_annihilation_proved':False,
            'finite_field_q_has_finite_order':True,'elapsed_seconds':time.time()-started}
    if found is not None:
        result.update({'embedding':[[str(c) for c in row] for row in found.rows()],
                       'exact_rational_s_identity':True,'checked_zero_extension_boundaries':checked,
                       'independent_scalar_seeds':list(map(int,seeds)),
                       'independent_ambient_initial':list(map(int,initial))})
    store.put(task,'result',0,result)
    print('SAVED',immutable_export('six_three_modular_Newton',result),flush=True)
    return result


if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__);parser.add_argument('--trace-task',required=True)
    parser.add_argument('--max-degree',type=int,default=12);parser.add_argument('--wait-pid',type=int)
    args=parser.parse_args();run(**vars(args))

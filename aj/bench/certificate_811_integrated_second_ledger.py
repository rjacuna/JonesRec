"""Actual second finite-sum ledger for the fixed raw Ahat.

Replays an actual lattice fiber of the rational quotient with original source
finite sums. The terminal row is the cancelled transported row evaluated at
k2=n, never the singular transport or a fictitious flux at k2=n+1. Distinct
creation strata retain their actual remaining-dimensional summation boxes.
"""
import argparse,json,sys,time
from functools import lru_cache
from itertools import product
from math import prod
from pathlib import Path
ROOT=Path(__file__).resolve().parents[2];sys.path[:0]=[str(ROOT/'aj'),str(ROOT/'aj/bench')]
from sage.all import GF,load,save,vector
from certificate_811_local import OUT
from certificate_811_network import evaluator

def main():
    ap=argparse.ArgumentParser(description=__doc__);ap.add_argument('--n',type=int,default=2);ap.add_argument('--suffix',default='_n2');args=ap.parse_args();start=time.perf_counter();n=args.n
    data=load(str(OUT/('actual_integrated44_second_quotient'+args.suffix+'.sobj')));target=load(str(OUT/('actual_integrated52_target_symbolic_modular'+args.suffix+'.sobj')));original=load(str(OUT/'actual_integrated_first_affine56.sobj'));report=data['report'];F=GF(report['prime']);v=F(report['v']);N=F(report['N'])
    if N!=v**n:raise ArithmeticError('fiber does not represent the actual requested color')
    source={ (r['k2'],r['k3']):vector(F,list(r['state'][:40])+list(r['state'][52:56])) for r in original['actual_source_states'] if r['n']==n }
    if len(source)!=(n+1)**2:raise ArithmeticError('actual first-integrated source snapshot lacks requested color')
    # Snapshot was independently produced at v=4; never silently reuse it at a
    # different source specialization.
    if v!=F(4):raise ArithmeticError('actual source snapshot requires v=4')
    M=data['connection'];L=M.base_ring();K=L.ring().base_ring();Y=L.ring().gen();Z=K.ring().gen();flux=data['complete_second_flux'];B=data['retained_physical44_basis'];cs=data['target_remainder']
    def shift(f):return L(f.numerator()(v**2*Y))/f.denominator()(v**2*Y)
    terminal=flux.apply_map(shift)*M
    def evK(f,z):
        f=K(f);den=f.denominator()(z)
        if not den:raise ArithmeticError('actual residual coefficient original denominator vanishes')
        return F(f.numerator()(z))/den
    def ev(f,y,z):
        den=f.denominator()(y)
        if not den:raise ArithmeticError('actual physical quotient coefficient denominator vanishes')
        return evK(K(f.numerator()(y))/den,z)
    def ep(p,y,z):return F(p(y,z))
    weights=target['raw_weights'];direct,Zsource,_=evaluator(v,include_channels=True)
    @lru_cache(None)
    def qi(m):return (v**m-v**(-m))/(v-v**(-1))
    @lru_cache(None)
    def fac(m):return prod((qi(j) for j in range(1,m+1)),start=F(1))
    def h(m,k):return F(-1)**k*fac(m-k)/(fac(k)**2*fac(m+k+1))
    def scale(m):return v**(-2*m*(m+2))/qi(m+1)
    @lru_cache(None)
    def point(m,k1,k2,k3):return scale(m)*h(m,k1)*h(m,k2)*h(m,k3)*Zsource(2,m,(k1,))*Zsource(-1,m,(k1,k2))*Zsource(2,m,(k2,k3))*Zsource(-3,m,(k3,))
    ledgers=[];oldvolume=F(0);quotsum=F(0);uppersum=F(0);lowersum=F(0);actual_source_point_checks=0;states=[]
    for k3 in range(n+1):
        z=v**(2*k3);second=vector(F,B.nrows());old=F(0)
        for k2 in range(n+1):
            y=v**(2*k2);state=source[k2,k3];second+=B.apply_map(lambda f:ev(f,y,z)).change_ring(F)*state
            value=sum((ep(target['target_numerator'][i],y,z)*state[j] for j,i in enumerate(list(range(40))+list(range(48,52)))),F(0))/ep(target['target_denominator'],y,z)
            independently=sum((weights[r]*sum((point(n+r,k1,k2,k3) for k1 in range(n+r+1)),F(0)) for r in range(14)),F(0))
            if value!=independently:raise ArithmeticError('raw ordered target is not actual full k1 sum at old k2/k3')
            actual_source_point_checks+=1;old+=value
        quotient=vector(F,[evK(f,z) for f in cs]).dot_product(second)
        lower=vector(F,[ev(f,F(1),z) for f in flux]).dot_product(source[0,k3])
        upper=vector(F,[ev(f,N**2,z) for f in terminal]).dot_product(source[n,k3])
        if old!=quotient+upper-lower:raise ArithmeticError('actual second finite-range quotient/face assembly mismatch')
        oldvolume+=old;quotsum+=quotient;uppersum+=upper;lowersum+=lower
        ledgers.append(dict(k3=k3,actual_old_target=int(old),quotient_target=int(quotient),cancelled_transport_terminal=int(upper),lower_flux=int(lower)));states.append(dict(k3=k3,state=second,lower_source=source[0,k3],upper_source=source[n,k3]))
    strata=[];bornsum=F(0)
    for S in [(1,),(2,),(1,2)]:
        value=F(0);points=0
        for r in range(1,14):
            for k2 in range(n+1,n+r+1) if 1 in S else range(n+1):
                for k3 in range(n+1,n+r+1) if 2 in S else range(n+1):
                    value+=weights[r]*sum((point(n+r,k1,k2,k3) for k1 in range(n+r+1)),F(0));points+=1
        strata.append(dict(born_axes=list(S),unborn_axes=[i for i in [1,2] if i not in S],raw_target=int(value),actual_complete_k1_point_count=points));bornsum+=value
    alltarget=sum((weights[r]*direct(n+r) for r in range(14)),F(0))
    if oldvolume+bornsum!=alltarget or alltarget:raise ArithmeticError('second finite-sum and disjoint creation strata fail raw operator replay')
    result=dict(status='actual_second_finite_sum_and_creation_ledger_replayed',n=n,v=int(v),N=int(N),prime=int(F.characteristic()),raw_rows=457100,no_content_division=True,actual_first_integrated_point_checks=actual_source_point_checks,old_k2_k3_box_target=int(oldvolume),second_quotient_target=int(quotsum),terminal_cancelled_transport_target=int(uppersum),lower_flux_target=int(lowersum),actual_created_strata=strata,assembled_full_raw_target=int(alltarget),terminal_evaluation='canonical b(v2*X2)*M2(X2) evaluated at X2=N2; no singular M2 or flux(n+1) evaluated',actual_second_integrated_source_states=B.nrows(),distinct_creation_domains_retained=True,characteristic_zero_certificate=False,kernel_source_binding_complete=False,ann_all_proved=False,seconds=time.perf_counter()-start,per_k3_ledger=ledgers)
    save(dict(second_integrated_source_states=states,retained_physical44_basis=B,complete_flux=flux,terminal_cancelled_transport=terminal,raw_weights=weights,report=result),str(OUT/('actual_second_finite_sum_ledger'+args.suffix+'.sobj')));(OUT/('actual_second_finite_sum_ledger'+args.suffix+'.json')).write_text(json.dumps(result,indent=2)+'\n');print(json.dumps(result),flush=True)
if __name__=='__main__':main()

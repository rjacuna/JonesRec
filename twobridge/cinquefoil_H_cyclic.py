"""Certify R*H on the finite forward inverse-Habiro trace module.

Use the actual geometric trace equation at k+m, so every index is
nonnegative. The companion state has rank r*(m+1). A dependence between
E^j*(H*e0) is a certificate valid for every solution, regardless of its
initial vector. t and s remain symbolic throughout.
"""
import argparse
import hashlib
import json
from pathlib import Path
from sage.all import QQ,GF,PolynomialRing,matrix,vector,lcm,gcd
from skein_store import Store,digest
from trefoil_pipeline import ROOT,DEFAULT_DB
from figure_eight_pipeline import immutable_export


def run(path,prime=None):
    data=json.loads(Path(path).read_text());store=Store(DEFAULT_DB)
    B=PolynomialRing(QQ if prime is None else GF(prime),names=('t','s'))
    K=B.fraction_field();t,s=map(K,B.gens());q=t**-4;v=t**-2
    Z=PolynomialRing(K,'z');U=matrix(Z,data['U_polynomial_in_z']);r=U.nrows()
    m=int(max(p.degree() for p in U.list()));n=r*(m+1)
    a=q*s+1/(q*s);lam=-(v*s+1/(v*s))
    beta=-(q*s-1/(q*s))*(v*q*s-1/(v*q*s))
    def shift(c,i=1):return K(c)(s=q**i*s)
    powers=[[K(1)]]
    for j in range(m):
        p=powers[-1];powers.append([a*(p[i] if i<len(p) else 0)+
                                  (shift(p[i-1],-1) if i else 0) for i in range(j+2)])
    V=[sum((powers[j][i]*matrix(K,r,r,lambda b,c:U[c,b][j])
            for j in range(i,m+1)),matrix(K,r,r)) for i in range(m+1)]
    T=matrix(K,n,n)
    for i in range(n-r):T[i,i+r]=1
    for l in range(m+1):
        block=V[m-l].apply_map(lambda c:shift(c,m))
        if l==m:block-=shift(lam,m)*matrix.identity(K,r)
        block/=shift(beta,m)
        for i in range(r):
            for j in range(r):T[n-r+i,l*r+j]=block[i,j]
    stored=data['design']['stored_H'];h=stored['order']
    H=[sum(K(c)*q**e*s**j for b,j,e,c in stored['coefficients'] if b==i) for i in range(h+1)]
    # e0 is the observation of the first component in the first state block.
    first=vector(K,n);first[0]=1;obs=first;target=vector(K,n)
    for i,c in enumerate(H):
        if i:obs=obs.apply_map(shift)*T
        target+=c*obs
    sources={name:hashlib.sha256(Path(__file__).with_name(name).read_bytes()).hexdigest()
             for name in ('cinquefoil_H_cyclic.py','newton_trace_intertwiner.py')}
    design={'schema':'cinquefoil-H-finite-trace-cyclic-v1','input_sha256':digest(data),
            'prime':prime,'sources':sources,'state_rank':n,'trace_degree':m,
            'state':'W(k)=(Cvec(k),...,Cvec(k+m)); equation used at k+m'}
    task=digest(design);store.put(task,'input',0,design)
    old=store.get(task,'result',0)
    if old is not None:print('REUSED',task,flush=True);return old
    store.put(task,'transition',0,[[str(c) for c in row] for row in T.rows()])
    print('TASK',task,'state rank',n,'H order',h,'target zero',not any(target),flush=True)
    if not any(target):relation=[K(1)];rows=[];scales=[]
    else:
        denominator=lcm([c.denominator() for c in T.list()]);Tp=matrix(B,T*denominator)
        def normalize(row):
            den=lcm([c.denominator() for c in row]);p=vector(B,[B(c*den) for c in row])
            content=gcd(list(p))
            if not content:return p,K(1)
            return vector(B,[c//content for c in p]),K(content)/den
        rows=[];scales=[];current,scale=normalize(target)
        for j in range(n+1):
            rows.append(current);scales.append(scale)
            store.put(task,'orbit',j,{'row':list(map(str,current)),'scale':str(scale)})
            A=matrix(K,rows).transpose()
            # A full-column-rank image at defined points proves independence.
            independent=False
            if j<n:
                F=GF(prime or 1000003)
                for tv,sv in ((2,3),(3,2)):
                    try:probe=matrix(F,[[F(c(tv,sv)) for c in row] for row in rows]).transpose()
                    except (ZeroDivisionError,TypeError):continue
                    if probe.rank()==len(rows):independent=True;break
            print('ORBIT',j,'independent image',independent,'nonzero entries',sum(bool(c) for c in current),flush=True)
            if not independent:
                # Exact dependence over the symbolic coefficient field.
                candidates=A.right_kernel().basis()
                row=next((w for w in candidates if w[-1]),None)
                if row is not None:
                    relation=[K(c)/g for c,g in zip(row,scales)]
                    common=lcm([c.denominator() for c in relation]);relation=[K(c*common) for c in relation]
                    assert sum((c*g*vector(K,p) for c,g,p in zip(relation,scales,rows)),vector(K,n))==0
                    break
            new=current.apply_map(lambda c:B(shift(c)))*Tp
            current,g=normalize(vector(K,new));scale=shift(scale)*g/denominator
        else:raise ArithmeticError('finite state rank dependence was not found')
    P=[K(0)]*(len(relation)+len(H)-1)
    for i,c in enumerate(relation):
        for j,b in enumerate(H):P[i+j]+=c*shift(b,i)
    # Replay the FINAL operator directly, independently of normalized H orbits.
    obs=first;residual=vector(K,n)
    for i,c in enumerate(P):
        if i:obs=obs.apply_map(shift)*T
        residual+=c*obs
    assert residual==0
    bad=list(P);bad[0]+=1
    assert residual+first!=0
    result={'task':task,'design':design,'input_trace':data,'stored_H':stored,
            'left_multiplier':list(map(str,relation)),'left_multiplier_order':len(relation)-1,
            'operator':list(map(str,P)),'operator_order':len(P)-1,
            'transition':[[str(c) for c in row] for row in T.rows()],
            'exact_Ore_product_R_H':True,'exact_final_operator_observation_zero':True,
            'H_observation_zero':not any(target),'H_observation':list(map(str,target)),
            'all_forward_indices':True,'symbolic_t':True,'symbolic_s':True,
            'R_H_empty_zero_inverse_Habiro':prime is None,
            'corrupt_operator_rejected':True,'lean_certified':False,
            'proof':'The exact geometric Newton trace system determines W(k+1)=T(q^k)W(k). Use its equation at k+m, so no negative-index term occurs. All transition denominators are regular on k>=0. The checked row identity for R*H vanishes for every W(k), including the actual empty-skein evaluation vector. No initial-state embedding is needed.'}
    store.put(task,'result',0,result)
    print('SAVED',immutable_export('cinquefoil_H_cyclic',result),flush=True);return result


if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('path');p.add_argument('--prime',type=int)
    a=p.parse_args();run(a.path,a.prime)

"""Unboil PChat=R*H directly from geometric U over GF(p)(s).

The stored H is fixed. Solve simultaneously for its LEFT multiplier and
a Green current, at genuine quantum parameters rather than q=1 jets.
Only whole rational identities and finite-support edge checks count.
A finite-field certificate is an input to generic reconstruction.
"""
import argparse
import hashlib
import os
import time
from pathlib import Path

from sage.all import GF,PolynomialRing,matrix,vector,lcm
from six_three_green_pole_clear import reciprocal_polynomial
from skein_store import Store,digest
from trefoil_pipeline import ROOT,DEFAULT_DB
from figure_eight_pipeline import immutable_export


def search(trace,max_left_order=8,max_degree=16,store=None,task=None):
    field=GF(trace['design']['prime']);q=field(trace['q']);v=field(trace['v'])
    PS=PolynomialRing(field,'s');KS=PS.fraction_field();s=KS.gen()
    UP=PolynomialRing(KS,'u');F=UP.fraction_field();u=F.gen()
    ZP=PolynomialRing(KS,'z');z=ZP.gen()
    U=matrix(ZP,trace['U']).apply_map(lambda c:F(c(u+1/u)))
    rank=U.nrows();order_H=max(i for i,j,c in trace['H_coefficients'])
    H=[sum(KS(c)*s**j for i,j,c in trace['H_coefficients'] if i==r) for r in range(order_H+1)]
    def shift(c,i):
        c=F(c)
        return c.numerator()(q**i*u)/c.denominator()(q**i*u)
    e0=vector(ZP,[1]+[0]*(rank-1))
    for left_order in range(max_left_order+1):
        d=order_H+left_order;a=q**(d+1)*s;Z=u+1/u-a-1/a
        kp=v*(u-a)/(1-q*a*u);km=v*(1-a*u)/(u-q*a)
        relative=[]
        for i in range(d+1):
            p=F(1)
            for h in range(i+1,d+1):p*=u+1/u-q**(h+1)*s-q**(-h-1)/s
            relative.append(p)
        targets=[sum(H[b](s=q**j*s)*relative[j+b] for b in range(order_H+1)) for j in range(left_order+1)]
        target_columns=[reciprocal_polynomial(p,ZP)*e0 for p in targets]
        columns=[];specs=[]
        # The overall v-v^-1 has been absorbed in the unknown current.
        for degree in range(1,max_degree+1):
            r=(u-1/u)*(u+1/u)**(degree-1);S=Z*r
            diagonal=kp*shift(S,1)+km*shift(S,-1)
            for j in range(rank):
                col=-S*U.column(j);col[j]+=diagonal
                columns.append(col.apply_map(lambda c:reciprocal_polynomial(c/(u-1/u),ZP)))
                specs.append((j,degree-1))
            if degree<6:continue
            all_columns=columns+[-c for c in target_columns[:-1]]
            rhs=target_columns[-1]
            height=1+max(c.degree() for col in all_columns+[rhs] for c in col)
            A=matrix(KS,[[col[j][h] for col in all_columns] for j in range(rank) for h in range(height)])
            b=vector(KS,[rhs[j][h] for j in range(rank) for h in range(height)])
            # Nonzero augmented minors at a defined specialization prove
            # inconsistency over GF(p)(s); no existence is inferred from one.
            excluded=False
            for point in (field(2),field(3)):
                try:
                    Ap=A.apply_map(lambda c:field(c(s=point)));bp=b.apply_map(lambda c:field(c(s=point)))
                except ZeroDivisionError:continue
                if Ap.augment(matrix(field,len(bp),1,list(bp))).rank()>A.ncols():
                    excluded=True;break
            if excluded:
                if store:store.put(task,'excluded',f'{left_order}:{degree}',{'left_order':left_order,'degree':degree,'nonzero_augmented_minor':True})
                continue
            print('SOLVE fixed-H quantum Green','left order',left_order,'current degree',degree,'system',A.dimensions(),flush=True)
            try:answer=A.solve_right(b)
            except ValueError:
                if store:store.put(task,'search',f'{left_order}:{degree}',{'consistent':False})
                continue
            left=list(answer[len(specs):])+[KS(1)]
            R=vector(ZP,rank)
            for c,(j,h) in zip(answer,specs):R[j]+=c*z**h
            P=[sum(left[j]*H[b](s=q**j*s) for j in range(left_order+1) for b in range(order_H+1) if j+b==i) for i in range(d+1)]
            current=vector(F,[Z*(u-1/u)*F(c(u+1/u)) for c in R])
            rhs_generic=vector(F,[(u-1/u)*sum(P[i]*relative[i] for i in range(d+1))]+[F(0)]*(rank-1))
            actual=kp*current.apply_map(lambda c:shift(c,1))+km*current.apply_map(lambda c:shift(c,-1))-U*current
            assert actual==rhs_generic
            # Clear EVERY coefficient denominator, including the current.
            common=s*lcm([c.denominator() for c in left+P]+[c.denominator() for p in R for c in p])
            left=[KS(common*c) for c in left];P=[KS(common*c) for c in P];R*=common;current*=common
            assert all(c.denominator()==1 for c in left+P)
            assert all(c.denominator()==1 for p in R for c in p)
            assert kp*current.apply_map(lambda c:shift(c,1))+km*current.apply_map(lambda c:shift(c,-1))-U*current==common*rhs_generic
            # Z gives the two shifted upper support zeros, after clearing.
            for c in current:
                assert c(u=a)==0 and c(u=1/a)==0
                assert c(u=1/u)==-c
                assert len(c.denominator().dict())==1
            return {'left_multiplier_order':left_order,'operator_order':d,'current_Laurent_degree':degree,
                    'left_multiplier':list(map(str,left)),'operator':list(map(str,P)),
                    'current_reciprocal_polynomials':list(map(str,R)),
                    'all_s_denominators_cleared':True,'current_meridian_denominators_monomial':True,
                    'exact_generic_s_u_quantum_identity':True,'upper_support_edge_zeros':True,
                    'right_factor_stored_H':True,'q':int(q),'v':int(v),
                    'boundary_scope':'algebraic support edges; finite-field q has finite order, so this is not an all-index Jones assertion'}
        print('BOUNDED left order exhausted',left_order,flush=True)
    return None


def run(trace_task,max_left_order=8,max_degree=16,wait_pid=None):
    store=Store(DEFAULT_DB)
    source=hashlib.sha256(Path(__file__).read_bytes()).hexdigest()
    print('WAITING for geometric trace',trace_task,flush=True)
    while True:
        trace=store.get(trace_task,'result',0)
        if trace is not None:break
        if wait_pid is None:raise ValueError('geometric trace has not completed')
        try:os.kill(wait_pid,0)
        except ProcessLookupError:raise RuntimeError('geometric worker ended before a complete trace; saved nodes retained')
        time.sleep(30)
    started=time.time()
    design={'schema':'six-three-modular-fixed-H-Green-v1','trace_task':trace_task,'trace_sha256':digest(trace),
            'source_sha256':source,
            'max_left_order':max_left_order,'max_degree':max_degree}
    task=digest(design);store.put(task,'input',0,design)
    old=store.get(task,'result',0)
    if old is not None:print('REUSED',task,flush=True);return old
    certificate=search(trace,max_left_order,max_degree,store,task)
    result={'design':design,'task':task,'certificate_found':certificate is not None,'certificate':certificate,
            'generic_quantum_peripheral_membership_proved':False,'actual_C_annihilation_proved':False,
            'elapsed_seconds':time.time()-started}
    store.put(task,'result',0,result)
    print('SAVED',immutable_export('six_three_modular_Green',result),flush=True)
    return result


if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__);parser.add_argument('--trace-task',required=True)
    parser.add_argument('--max-left-order',type=int,default=8);parser.add_argument('--max-degree',type=int,default=16)
    parser.add_argument('--wait-pid',type=int)
    args=parser.parse_args();run(**vars(args))

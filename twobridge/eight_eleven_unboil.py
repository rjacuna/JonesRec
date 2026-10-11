"""Run stored H_8_11 through the Habiro adjoint; test P=R*Astored.

Durable, idempotent coefficient checkpoints. --prime/--q-value restricts
the result to F_p(x); the default computes over Q(q,x). Cached Jones
initials are construction inputs, not an independent all-index knot proof.
"""
import argparse,hashlib,json,sqlite3,time
from pathlib import Path
from math import prod
from sage.all import GF,PolynomialRing
from figure_eight_unboil import ROOT,K as EXACT,q as Q,x as X
from kernel_pole_unboil import PoleUnboiler
from skein_store import Store,digest
from trefoil_pipeline import DEFAULT_DB
from figure_eight_pipeline import immutable_export


def read(kind):
    with sqlite3.connect((ROOT/'out/jonesrec_ops.sqlite').as_uri()+'?mode=ro',uri=True) as db:
        row=db.execute('SELECT id,ord,coeffs FROM ops WHERE knot=? AND kind=? '
                       'ORDER BY valid DESC,ord,terms,id DESC LIMIT 1',('8_11',kind)).fetchone()
    return {'revision':row[0],'order':row[1],'coefficients':json.loads(row[2])}


def run(prime=None,q_value=2,stage='all'):
    started=time.time();store=Store(DEFAULT_DB);h=read('C')
    if prime:
        field=GF(prime);ring=PolynomialRing(field,'x');K=ring.fraction_field();x=K.gen();q=K(field(q_value))
        if not q or any(q**i==1 for i in range(1,1000)):raise ValueError('q has small order')
    else:K,q,x=EXACT,Q,X
    design={'schema':'eight-eleven-pole-unboil-v1','H_revision':h['revision'],
            'H_sha256':digest(h),'prime':prime,'q_value':q_value if prime else None,
            'source_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
            'pole_source_sha256':hashlib.sha256(Path(__file__).with_name('kernel_pole_unboil.py').read_bytes()).hexdigest()}
    task=digest(design);store.put(task,'input',0,design)
    print('TASK',task,'field',K,flush=True)
    u=PoleUnboiler(K,q,x,h['coefficients'],h['order'])
    print('certificate a,m',u.a,u.m,'shifts',-u.negative,u.positive,flush=True)
    coefficients=u.decompose(load=lambda j:store.get(task,'coefficient',j),
        save=lambda j,c:store.put(task,'coefficient',j,c),
        progress=lambda j,c:print('saved coefficient',j,'seconds',round(time.time()-started,2),flush=True))
    print('checking all residues',flush=True);assert u.verify(coefficients)
    store.put(task,'check','adjoint',{'all_simple_residues_match':True,'at_one_matches':True,
                                   'regular_at_zero':True,'bounded_at_infinity':True,
                                   'generic_q':prime is None})
    if stage=='coefficients':return task
    def shift(c,j):
        return K(c(x=q**j*x)) if prime else K(c(q=q,x=q**j*x))
    def product(a,b):
        out=[K(0)]*(len(a)+len(b)-1)
        for i,c in enumerate(a):
            for j,d in enumerate(b):out[i+j]+=c*shift(d,i)
        return out
    def cached_polynomial(expression):
        if prime:
            # Evaluate before coercion to x so the symbolic q is not confused
            # with x, the sole generator of F_p[x].
            T=PolynomialRing(GF(prime),'q').fraction_field()
            return K(T(expression)(q=GF(prime)(q_value)))
        return K(expression)
    cached=ROOT/'out/ladder/8_11_cjones.json';raw=json.loads(cached.read_text())
    seeds=[];initial=[]
    for N in range(1,u.d+1):
        value=cached_polynomial(raw['values'][str(N)]['J_normalised_q']);initial.append(value)
        bk=K(1);total=seeds[0] if seeds else K(0)
        for k in range(1,N-1):
            bk*=q**N+q**(-N)-q**k-q**(-k);total+=bk*seeds[k]
        if N>1:bk*=q**N+q**(-N)-q**(N-1)-q**(1-N)
        seeds.append((value-total)/bk)
    def H_scalar(i,k):return sum(K(c)*q**(e+k*j) for j,e,c in u.terms[i])
    forcing=K(0);bk=K(1)
    for k,c in enumerate(seeds):
        if k:bk*=x+1/x-q**k-q**(-k)
        back=K(1)
        for i in range(u.d+1):
            if i:back*=x+1/x-q**(k-i+1)-q**(-k+i-1)
            if i>k:
                s=q**(k-i)
                r=s**(-u.a)/prod((s-q**b*x for b in range(u.m)),start=K(1))
                forcing+=H_scalar(i,k-i)*r*bk*c/back
        print('forcing endpoint',k,'seconds',round(time.time()-started,2),flush=True)
    store.put(task,'forcing',0,str(forcing))
    forward=[shift(c,u.negative) for c in coefficients];f=shift(forcing,u.negative)
    operator=product([-shift(f,1)/f,K(1)],forward) if f else forward
    operator=[c/operator[-1] for c in operator]
    store.put(task,'operator',0,list(map(str,operator)))
    # A is read only after the operator has been constructed from H and seeds.
    stored=read('A');A=[K(0)]*(stored['order']+1)
    if prime:
        grouped=[{} for _ in A]
        for i,j,e,c in stored['coefficients']:
            grouped[i][j]=grouped[i].get(j,GF(prime)(0))+GF(prime)(c)*GF(prime)(q_value)**(e-j)
        A=[K(ring(row)) for row in grouped]
    else:
        for i in range(len(A)):
            row=[(j,e-j,c) for b,j,e,c in stored['coefficients'] if b==i]
            lo=min(e for j,e,c in row)
            A[i]=K(K.ring()({(e-lo,j):c for j,e,c in row}))*q**lo
    A=[c/A[-1] for c in A]
    remainder=list(operator);quotient=[K(0)]*max(0,len(operator)-len(A)+1)
    while remainder and not remainder[-1]:remainder.pop()
    while len(remainder)>=len(A):
        i=len(remainder)-len(A);c=remainder[-1]/shift(A[-1],i);quotient[i]+=c
        for j,a in enumerate(A):remainder[i+j]-=c*shift(a,i)
        while remainder and not remainder[-1]:remainder.pop()
        store.put(task,'division',i,{'quotient_coefficient':str(c),'remainder':list(map(str,remainder))})
        print('division step',i,'remaining order',len(remainder)-1,flush=True)
    if not remainder:assert product(quotient,A)==operator
    record={'design':design,'task':task,'certificate':{'s_power':u.a,'finite_poles':u.m},
            'P_order':len(operator)-1,'A_revision':stored['revision'],'A_order':len(A)-1,
            'R_order':len(quotient)-1,'right_division_remainder':list(map(str,remainder)),
            'P_equals_R_A':not remainder,'generic_q_identity':prime is None and not remainder,
            'cached_initial_source':str(cached),'cached_initial_sha256':hashlib.sha256(cached.read_bytes()).hexdigest(),
            'initial_values_independently_certified_here':False,
            'actual_J_annihilation_proved':False,'actual_C_annihilation_proved':False,
            'geometric_peripheral_certificate':False,'coefficients_saved_in_store':True}
    store.put(task,'result',0,record)
    print('SAVED',immutable_export('eight_eleven_unboil',record),flush=True)
    print('P=R*A',not remainder,'P order',len(operator)-1,'R order',len(quotient)-1,flush=True)
    return task


if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--prime',type=int);parser.add_argument('--q-value',type=int,default=2)
    parser.add_argument('--stage',choices=['all','coefficients'],default='all')
    args=parser.parse_args();run(args.prime,args.q_value,args.stage)

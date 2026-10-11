"""Race generic 8_11 Ore division using primes with q,x both symbolic.

Consumes the already certified generic Habiro adjoint and endpoint forcing.
No expensive generic Ore division is performed. Every modular division layer,
individual quotient image and CRT prefix is immutable and resumable.
"""
import argparse,hashlib,time
from pathlib import Path
from sage.all import GF,PolynomialRing,is_prime
from skein_store import Store,digest
from trefoil_pipeline import DEFAULT_DB
from eight_eleven_unboil import read
from ore_crt_division import (parse_integer_fraction,encode,decode,pack,unpack,
                              shift,product,divide,lift_fraction,decode_qq)
from figure_eight_unboil import K as EXACT
from figure_eight_pipeline import immutable_export

PARENT='597a24279642dbfc29ddf7eb905dd99e864b8c9c47215e6605703d618451d20d'


def worker(prime):
    if not is_prime(prime):raise ValueError('modulus is not prime')
    started=time.time();store=Store(DEFAULT_DB);stored=read('A')
    check=store.get(PARENT,'check','adjoint')
    if not check or not check['generic_q']:raise ValueError('generic adjoint is not certified')
    forcing=store.get(PARENT,'forcing',0)
    if forcing is None:raise ValueError('generic endpoint forcing is not ready')
    design={'schema':'eight-eleven-symbolic-q-division-v1','parent':PARENT,'prime':prime,
            'A_revision':stored['revision'],'A_sha256':digest(stored),'forcing_sha256':digest(forcing),
            'sources':{name:hashlib.sha256(Path(__file__).with_name(name).read_bytes()).hexdigest()
                       for name in ('eight_eleven_symbolic_crt.py','ore_crt_division.py')}}
    task=digest(design);store.put(task,'input',0,design)
    print('TASK',task,'prime',prime,'q and x symbolic',flush=True)
    if store.get(task,'result',0):print('REUSED complete modular division',flush=True);return task
    ring=PolynomialRing(GF(prime),names=('q','x'));field=ring.fraction_field();q,x=map(field,ring.gens())
    operator=[]
    saved=store.slots(task,'operator')
    if len(saved)==42:
        operator=[decode(unpack(store.get(task,'operator',j)),field) for j in range(42)]
    else:
        coefficients=[]
        for j in range(-16,25):
            old=store.get(task,'inhomogeneous',j)
            if old is not None:c=decode(unpack(old),field)
            else:
                raw=store.get(PARENT,'coefficient',j)
                if raw is None:raise ValueError('missing generic coefficient')
                c=parse_integer_fraction(raw,field);store.put(task,'inhomogeneous',j,pack(encode(c)))
            coefficients.append(shift(c,16))
            print('loaded coefficient',j,'seconds',round(time.time()-started,2),flush=True)
        f=shift(parse_integer_fraction(forcing,field),16)
        if not f:raise ValueError('exceptional prime: forcing vanished')
        operator=product([-shift(f,1)/f,field(1)],coefficients)
        if not operator[-1]:raise ValueError('exceptional prime: leading P coefficient vanished')
        operator=[c/operator[-1] for c in operator]
        for j,c in enumerate(operator):store.put(task,'operator',j,pack(encode(c)))
        print('modular P ready seconds',round(time.time()-started,2),flush=True)
    A=[]
    for i in range(stored['order']+1):
        terms=[(j,e-j,c) for k,j,e,c in stored['coefficients'] if k==i]
        lo=min(e for j,e,c in terms)
        A.append(field(ring({(e-lo,j):c for j,e,c in terms}))*q**lo)
    if not A[-1]:raise ValueError('exceptional prime: leading A coefficient vanished')
    A=[c/A[-1] for c in A]
    def load():
        slots=store.slots(task,'division')
        return None if not slots else unpack(store.get(task,'division',min(map(int,slots))))
    def save(i,state):
        store.put(task,'quotient',i,pack(state['quotient'][i]))
        store.put(task,'division',i,pack(state))
    R,S=divide(operator,A,load,save,
        lambda i,c:print('division',i,'seconds',round(time.time()-started,2),flush=True))
    # Multiplication is a separate certificate from the division trace.
    computed=product(R,A)
    for i,c in enumerate(S):computed[i]+=c
    if computed!=operator:raise ValueError('modular product identity failed')
    store.put(task,'remainder',0,pack(list(map(encode,S))))
    result={'design':design,'task':task,'P_order':len(operator)-1,'R_order':len(R)-1,
            'remainder_zero':not any(S),'product_verified':True,'q_symbolic':True,
            'elapsed_seconds':time.time()-started,'generic_factorization_proved':False}
    store.put(task,'result',0,result)
    print('SAVED',immutable_export('eight_eleven_symbolic_q_division',result),flush=True)
    return task


def reconstruct(tasks,verify=False):
    store=Store(DEFAULT_DB);designs=[store.get(t,'input',0) for t in tasks]
    if any(d is None or d['schema']!='eight-eleven-symbolic-q-division-v1' for d in designs):
        raise ValueError('not symbolic-q division tasks')
    if len({(d['parent'],d['A_sha256'],d['forcing_sha256']) for d in designs})!=1:
        raise ValueError('incompatible modular inputs')
    primes=[d['prime'] for d in designs]
    if len(set(primes))!=len(primes):raise ValueError('duplicate prime')
    task=digest({'schema':'eight-eleven-symbolic-q-CRT-v1','tasks':tasks})
    store.put(task,'input',0,{'tasks':tasks,'primes':primes})
    candidates=[]
    for i in range(29):
        images=[store.get(t,'quotient',i) for t in tasks]
        if any(c is None for c in images):print('WAIT quotient',i,flush=True);continue
        lifted=lift_fraction([unpack(c) for c in images],primes)
        if lifted is None:print('MORE PRIMES quotient',i,flush=True);continue
        store.put(task,'candidate',i,pack(lifted));candidates.append(i)
        print('CANDIDATE quotient',i,'modulus bits',int(lifted['modulus']).bit_length(),flush=True)
    if verify:
        if len(candidates)!=29:raise ValueError('not all quotient coefficients reconstructed')
        if any(store.get(t,'result',0) is None for t in tasks):raise ValueError('modular workers incomplete')
        if any(not store.get(t,'result',0)['remainder_zero'] for t in tasks):
            raise ValueError('nonzero modular remainder; reconstruct S as well')
        generic=store.get(PARENT,'operator',0)
        if generic is None:raise ValueError('generic P not yet ready for exact product check')
        P=[parse_integer_fraction(c,EXACT) for c in generic]
        R=[decode_qq(unpack(store.get(task,'candidate',i)),EXACT) for i in range(29)]
        stored=read('A');q,x=map(EXACT,EXACT.ring().gens());A=[]
        if digest(stored)!=designs[0]['A_sha256']:raise ValueError('stored A changed')
        for i in range(stored['order']+1):
            terms=[(j,e-j,c) for k,j,e,c in stored['coefficients'] if k==i];lo=min(e for j,e,c in terms)
            A.append(EXACT(EXACT.ring()({(e-lo,j):c for j,e,c in terms}))*q**lo)
        A=[c/A[-1] for c in A]
        if product(R,A)!=P:raise ValueError('candidate exact product failed; add primes or reject exceptional images')
        result={'task':task,'modular_tasks':tasks,'exact_P_equals_R_A':True,
                'generic_Ore_division_used':False,'actual_J_annihilation_proved':False,
                'actual_C_annihilation_proved':False,'geometric_peripheral_certificate':False}
        store.put(task,'result',0,result)
        print('SAVED',immutable_export('eight_eleven_symbolic_q_CRT',result),flush=True)
    return task


if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__);sub=parser.add_subparsers(dest='command',required=True)
    w=sub.add_parser('worker');w.add_argument('--prime',type=int,required=True)
    r=sub.add_parser('reconstruct');r.add_argument('--tasks',nargs='+',required=True);r.add_argument('--verify',action='store_true')
    args=parser.parse_args()
    if args.command=='worker':worker(args.prime)
    else:reconstruct(args.tasks,args.verify)

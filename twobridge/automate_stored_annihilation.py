"""Automatically construct/resume residual orbits and reconstruct R by CRT.

The final proof is always the independent exact checker in
certify_stored_annihilation.py. This driver supplies a witness, not a flag.
"""
import argparse
from pathlib import Path
from sage.all import GF,matrix,vector,lcm,gcd,previous_prime
from annihilation_trace import ForwardTrace
from annihilation_inputs import load,stored_operator
from annihilation_orbit_crt import worker,reconstruct
from certify_stored_annihilation import run as certify,source_hashes
from skein_store import Store,digest
from trefoil_pipeline import DEFAULT_DB


def run(knot,presentation=None,braid=None,manifest=None,witness=None,max_states=100000):
    if witness:return certify(knot,presentation,braid,manifest,witness,max_states)
    store=Store(DEFAULT_DB);trace=load(knot,presentation,braid,manifest,max_states)
    Hstored=stored_operator(knot,'C');Astored=stored_operator(knot,'A')
    design={'schema':'stored-A-geometric-residual-certificate-v1','knot':knot,
            'trace':trace,'stored_H':Hstored,'stored_A':Astored,'sources':source_hashes()}
    task=digest(design);store.put(task,'input',0,design)
    if store.get(task,'result',0) is not None or store.get(task,'left_multiple',0) is not None:
        return certify(knot,presentation,braid,manifest,None,max_states)
    S=ForwardTrace(trace['U_polynomial_in_z'],trace['initial'])
    H=[sum(S.K(c)*S.q**e*S.s**j for b,j,e,c in Hstored['coefficients'] if b==i)
       for i in range(Hstored['order']+1)]
    target=S.observe(H)
    if not any(target):
        store.put(task,'left_multiple',0,['1'])
        return certify(knot,presentation,braid,manifest,None,max_states)
    denominator=lcm([c.denominator() for c in S.T.list()]);Tp=matrix(S.B,S.T*denominator)
    def normalize(row):
        den=lcm([c.denominator() for c in row]);p=vector(S.B,[S.B(c*den) for c in row])
        content=gcd(list(p))
        if not content:return p,S.K(1)
        return vector(S.B,[c//content for c in p]),S.K(content)/den
    current,scale=normalize(target);rows=[]
    for j in range(S.n+1):
        old=store.get(task,'orbit',j)
        if old is None:store.put(task,'orbit',j,{'row':list(map(str,current)),'scale':str(scale)})
        else:current=vector(S.B,old['row']);scale=S.K(old['scale'])
        if not any(current):
            store.put(task,'left_multiple',0,['0']*j+['1'])
            return certify(knot,presentation,braid,manifest,None,max_states)
        rows.append(current);F=GF(1000003);independent=False
        for tv,sv in ((2,3),(3,2)):
            probe=matrix(F,[[c(tv,sv) for c in row] for row in rows]).transpose()
            if probe.rank()==len(rows):independent=True;break
        print('AUTO ORBIT',knot,j,'independent',independent,flush=True)
        if not independent:
            prime=536870909;tasks=[]
            while True:
                try:tasks.append(worker(task,j,prime))
                except ValueError as error:
                    store.event(task,'modular_solver_rejection',order=j,prime=prime,reason=str(error))
                    if str(error)=='modular orbit is independent':break
                    prime=int(previous_prime(prime));continue
                try:candidate=reconstruct(tasks)
                except ValueError as error:
                    store.event(task,'CRT_profile_rejection',order=j,prime=prime,reason=str(error))
                    tasks.pop();prime=int(previous_prime(prime));continue
                if candidate is not None:
                    store.put(task,'left_multiple',0,candidate['left_multiplier'])
                    return certify(knot,presentation,braid,manifest,None,max_states)
                prime=int(previous_prime(prime))
        next_saved=store.get(task,'orbit',j+1)
        if next_saved is None:
            current,g=normalize(vector(S.K,vector(S.K,[S.shift(c) for c in current])*Tp))
            scale=S.shift(scale)*g/denominator
    raise ArithmeticError('finite-state dependence was not found')


if __name__=='__main__':
    ap=argparse.ArgumentParser(description=__doc__);ap.add_argument('--knot',required=True)
    ap.add_argument('--trace',dest='manifest');ap.add_argument('--presentation',type=int,nargs=2)
    ap.add_argument('--braid',type=int,nargs='+');ap.add_argument('--witness')
    ap.add_argument('--max-states',type=int,default=100000)
    run(**vars(ap.parse_args()))

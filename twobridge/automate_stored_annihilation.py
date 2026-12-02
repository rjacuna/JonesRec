"""Automatically construct/resume residual orbits and reconstruct R by CRT.

The final proof is always the independent exact checker in
certify_stored_annihilation.py. This driver supplies a witness, not a flag.
"""
import argparse
from parallel_backend import ordered_map, width, parallel, database
from pathlib import Path
from sage.all import GF,matrix,vector,lcm,gcd,previous_prime
from annihilation_trace import ForwardTrace
from annihilation_inputs import load,stored_operator
from annihilation_orbit_crt import worker,reconstruct
from annihilation_division_crt import compatible_cohorts
from ore_crt_division import unpack
from annihilation_witness_history import historical_witnesses
from certify_stored_annihilation import run as certify,source_hashes,CERTIFICATE_SCHEMA
from skein_store import Store,digest
from trefoil_pipeline import DEFAULT_DB
from figure_eight_pipeline import immutable_export


from certification_progress import attempt, report, stage


def _run(knot,presentation=None,braid=None,manifest=None,witness=None,max_states=None):
    if witness:return certify(knot,presentation,braid,manifest,witness,max_states)
    store=Store(DEFAULT_DB);trace=load(knot,presentation,braid,manifest,max_states)
    Hstored=stored_operator(knot,'C');Astored=stored_operator(knot,'A')
    def certify_pinned(candidate=None):
        # A long discovery must certify the operators that defined its task,
        # even if another process publishes a new preferred revision meanwhile.
        return certify(knot,presentation,braid,manifest,candidate,max_states,
                       H_revision=Hstored['revision'],A_revision=Astored['revision'])
    design={'schema':CERTIFICATE_SCHEMA,'knot':knot,
            'trace':trace,'stored_H':Hstored,'stored_A':Astored,'sources':source_hashes()}
    task=digest(design);store.put(task,'input',0,design)
    checked=store.slots(task,'checked_result')
    if checked:return store.get(task,'checked_result',checked[0])
    if store.get(task,'result',0) is not None or store.get(task,'left_multiple',0) is not None:
        return certify_pinned()
    for previous in historical_witnesses(store,trace,Hstored):
        path=immutable_export('historical_orbit_witness',previous)
        try:result=certify_pinned(path)
        except ValueError as error:
            store.event(task,'historical_witness_rejected',witness=digest(previous),reason=str(error))
        else:
            store.put(task,'checked_result',digest(previous),result)
            return result
    S=ForwardTrace(trace['U_polynomial_in_z'],trace['initial'])
    H=[sum(S.K(c)*S.q**e*S.s**j for b,j,e,c in Hstored['coefficients'] if b==i)
       for i in range(Hstored['order']+1)]
    target=S.observe(H)
    if not any(target):
        store.put(task,'left_multiple',0,['1'])
        return certify_pinned()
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
            return certify_pinned()
        rows.append(current);F=GF(1000003);independent=False
        for tv,sv in ((2,3),(3,2)):
            try:probe=matrix(F,[[c(tv,sv) for c in row] for row in rows]).transpose()
            except (ZeroDivisionError,ValueError):continue
            if probe.rank()==len(rows):independent=True;break
        report('residual_orbit_row', task=task, row=j, independent=independent)
        print('AUTO ORBIT',knot,j,'independent',independent,flush=True)
        if not independent:
            prime=536870909;tasks=[]
            while True:
                batch=[]
                for _ in range(width('primes')):
                    batch.append(prime);prime=int(previous_prime(prime))
                def image(p):
                    report('residual_CRT_prime_started',task=task,order=j,prime=p)
                    try: result=worker(task,j,p,store=store)
                    except (ValueError,ZeroDivisionError) as error: return None,str(error)
                    report('residual_CRT_prime_completed',task=task,order=j,prime=p)
                    return result,None
                independent_image=False
                for p,(result,error) in zip(batch,ordered_map('primes',image,batch,key={'task':task,'order':j})):
                    if error:
                        store.event(task,'modular_solver_rejection',order=j,prime=p,reason=error)
                        independent_image |= error=='modular orbit is independent'
                    else: tasks.append(result)
                if independent_image: break
                items=[(t,[unpack(store.get(t,'coefficient',i)) for i in range(j+1)]) for t in tasks]
                for cohort in compatible_cohorts(items):
                    candidate=reconstruct(cohort,store)
                    if candidate is not None:
                        # Candidate binding is separate from verified mathematical output.
                        candidate_path=immutable_export('orbit_CRT_exact_left_multiple',candidate)
                        result=certify_pinned(candidate_path)
                        store.put(task,'checked_result',digest(candidate),result)
                        return result
        next_saved=store.get(task,'orbit',j+1)
        if next_saved is None:
            current,g=normalize(S.advance(current,Tp))
            scale=S.shift(scale)*g/denominator
    raise ArithmeticError('finite-state dependence was not found')


def run(knot,presentation=None,braid=None,manifest=None,witness=None,max_states=None,verbose=False):
    with attempt(Store(DEFAULT_DB), verbose, knot=knot):
        with stage('automatic_residual_certificate'):
            return _run(knot,presentation,braid,manifest,witness,max_states)


if __name__=='__main__':
    ap=argparse.ArgumentParser(description=__doc__);ap.add_argument('--knot',required=True)
    from computation_resources import add_resource_arguments, resources_from_args, resources, Resources
    add_resource_arguments(ap)
    ap.add_argument('--trace',dest='manifest');ap.add_argument('--presentation',type=int,nargs=2)
    ap.add_argument('--braid',type=int,nargs='+');ap.add_argument('--witness')
    ap.add_argument('--max-states',type=int,default=None)
    ap.add_argument('--verbose',action='store_true')
    ap.add_argument('--db',default=str(DEFAULT_DB))
    ap.add_argument('--workers',type=int,default=1)
    ap.add_argument('--parallel-stages',nargs='+')
    parsed=ap.parse_args();limits=resources_from_args(parsed);args=vars(parsed)
    for name in Resources.__dataclass_fields__:args.pop(name)
    workers=args.pop('workers');stages=args.pop('parallel_stages');db=args.pop('db')
    with resources(limits), database(db), parallel(workers,stages): run(**args)

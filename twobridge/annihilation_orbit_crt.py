"""Symbolic-parameter modular orbit kernels and CRT/Wang reconstruction.

No t, u or s is evaluated in the kernel solve. Defined images only select
independent coordinates. Reconstruction is a candidate until exact replay.
"""
import argparse
import hashlib
import sys
from pathlib import Path
from parallel_backend import ordered_map
from sage.all import QQ,GF,PolynomialRing,matrix,vector,lcm,gcd,is_prime
from skein_store import Store,digest
from trefoil_pipeline import ROOT,DEFAULT_DB
from figure_eight_pipeline import immutable_export
from ore_crt_division import encode,decode,pack,unpack,lift_fraction,decode_qq


def prepare(parent,order,store=None):
    store=store or Store(DEFAULT_DB);original=store.get(parent,'input',0)
    if original is None:raise ValueError('missing parent task')
    sources={n:hashlib.sha256(Path(__file__).with_name(n).read_bytes()).hexdigest()
             for n in ('annihilation_orbit_crt.py','ore_crt_division.py')}
    design={'schema':'exact-orbit-CRT-input-v1','parent':parent,'order':order,'sources':sources}
    task=digest(design);store.put(task,'input',0,design)
    cached=store.get(task,'prepared',0)
    if cached is not None:return task,cached
    rank=len(original['trace']['initial'])
    B=PolynomialRing(QQ,names=('t','s'));C=PolynomialRing(QQ,names=('u','s'))
    saved=[store.get(parent,'orbit',j) for j in range(order+1)]
    if any(c is None for c in saved):raise ValueError('required orbit not saved')
    rows=[];factors=[];power=4
    shifted_rows=[]
    for saved_row in saved:
        row=list(map(B,saved_row['row']))
        shifted=[{(i+2*(col%rank),j):a for (i,j),a in c.dict().items()} for col,c in enumerate(row)]
        powers=[i for c in shifted for i,j in c];low=min(powers)
        if any((i-low)%4 for i in powers):power=1
        shifted_rows.append(shifted)
    if power==1:
        shifted_rows=[[B(c).dict() for c in row['row']] for row in saved]
    for saved_row,shifted in zip(saved,shifted_rows):
        low=min(i for c in shifted for i,j in c)
        normalized=vector(C,[C({((i-low)//power,j):a for (i,j),a in c.items()}) for c in shifted])
        content=gcd(list(normalized));rows.append([str(c//content) for c in normalized])
        factors.append({'t_power':int(low),'content':str(content),'orbit_scale':saved_row['scale']})
    prepared={'parent':parent,'order':order,'stored_H':original['stored_H'],
              'rows':rows,'factors':factors,'gauge_rank':rank,'descent_power':power,
              'saved_orbit_sha256':[digest(c) for c in saved]}
    store.put(task,'prepared',0,prepared)
    return task,prepared


def worker(parent,order,prime,method='field',store=None):
    if not is_prime(prime) or prime>2**29:raise ValueError('prime <=2^29 required by multivariate GCD backend')
    store=store or Store(DEFAULT_DB);input_task,data=prepare(parent,order,store)
    design={'schema':'symbolic-orbit-kernel-image-v1','input_task':input_task,
            'prepared_sha256':digest(data),'prime':prime,'method':method}
    task=digest(design);store.put(task,'input',0,design)
    print('MODULAR TASK',task,'prime',prime,'u=t^%s and s symbolic'%data['descent_power'],flush=True)
    if store.get(task,'result',0) is not None:return task
    B=PolynomialRing(GF(prime),names=('u','s'));K=B.fraction_field()
    rows=[vector(B,row) for row in data['rows']];A=matrix(K,rows).transpose()
    pivots=()
    for uv,sv in ((16,3),(3,2),(5,7)):
        probe=matrix(GF(prime),[[c(uv,sv) for c in row] for row in rows]).transpose()
        found=probe.transpose().pivots()
        if len(found)>len(pivots):pivots=found
    if len(pivots)<order or (order==0 and not pivots):
        # Fixed probes can ALL lie on rank-drop loci for every prime.
        # Select rows symbolically in this finite field rather than retrying
        # the same unlucky parameter values indefinitely.
        pivots=A.transpose().pivots()
    if len(pivots)>order:raise ValueError('modular orbit is independent')
    if len(pivots)!=order:raise ValueError('exceptional rank image; choose another prime or probe')
    small=A.matrix_from_rows(pivots)
    store.put(task,'selected_rows',0,list(map(int,pivots)))
    print('SOLVE',small.dimensions(),method,flush=True)
    if method=='bareiss':
        sys.path.insert(0,str(ROOT/'aj'));from multitelescoping import fraction_free_kernel
        candidates=fraction_free_kernel(small)
    else:candidates=small.right_kernel().basis()
    w=next((w for w in candidates if w[-1]),None)
    if w is None:raise ValueError('no relation of required order')
    w=vector(K,[c/w[-1] for c in w])
    if A*w!=0:
        # Selected rows have rank=order and a one-dimensional kernel.
        # A nonzero full residual proves full column rank=order+1.
        raise ValueError('modular orbit is independent')
    for i,c in enumerate(w):store.put(task,'coefficient',i,pack(encode(c)))
    result={'task':task,'design':design,'order':order,'full_symbolic_modular_identity':True,
            'normalization':'last coefficient = 1','characteristic_zero_claimed':False}
    store.put(task,'result',0,result)
    print('SAVED',immutable_export('orbit_symbolic_kernel_image',result),flush=True)
    return task


def reconstruct(tasks,store=None):
    tasks=sorted(tasks)
    store=store or Store(DEFAULT_DB);designs=[store.get(t,'input',0) for t in tasks]
    if any(d is None or d['schema']!='symbolic-orbit-kernel-image-v1' for d in designs):raise ValueError('not modular orbit tasks')
    if len({d['input_task'] for d in designs})!=1:raise ValueError('incompatible orbit input versions')
    primes=[d['prime'] for d in designs]
    if len(set(primes))!=len(primes):raise ValueError('duplicate primes')
    data=store.get(designs[0]['input_task'],'prepared',0);order=data['order']
    design={'schema':'symbolic-orbit-kernel-CRT-v1','tasks':tasks,'primes':primes}
    task=digest(design);store.put(task,'input',0,design)
    old=store.get(task,'result',0)
    if old is not None:return old
    if store.get(task,'needs_more_primes',0) is not None:return None
    C=PolynomialRing(QQ,names=('u','s'));F=C.fraction_field();w=[]
    for i in range(order+1):
        images=[store.get(t,'coefficient',i) for t in tasks]
        if any(c is None for c in images):print('WAIT coefficient',i,flush=True);return None
        candidate=store.get(task,'candidate',i)
        if candidate is not None:candidate=unpack(candidate)
        else:candidate=lift_fraction([unpack(c) for c in images],primes)
        if candidate is None:
            store.put(task,'needs_more_primes',0,{'coefficient':i})
            print('MORE PRIMES coefficient',i,flush=True);return None
        store.put(task,'candidate',i,pack(candidate));w.append(decode_qq(candidate,F))
    if any(store.get(t,'result',0) is None for t in tasks):raise ValueError('modular identity checks incomplete')
    # Clear denominators once, then verify polynomial identities exactly.
    common=lcm([c.denominator() for c in w]);p=[C(common*c) for c in w]
    rows=[vector(C,row) for row in data['rows']]
    if not all(ordered_map('exact-checks',lambda j:not sum((c*row[j] for c,row in zip(p,rows)),C(0)),range(len(rows[0])),key=task)):
        store.put(task,'needs_more_primes',0,{'exact_dependence_failed':True})
        print('MORE PRIMES: exact characteristic-zero dependence failed',flush=True);return None
    B=PolynomialRing(QQ,names=('t','s'));K=B.fraction_field();t,s=map(K,B.gens())
    def lift(c):
        c=F(c)
        def sub(poly):return sum(K(a)*t**(data['descent_power']*i)*s**j for (i,j),a in poly.dict().items())
        return sub(c.numerator())/sub(c.denominator())
    R=[lift(c)*t**(-f['t_power'])/lift(f['content'])/K(f['orbit_scale']) for c,f in zip(w,data['factors'])]
    common=lcm([c.denominator() for c in R]);poly=[B(common*c) for c in R]
    content=gcd(poly);R=[K(c//content) for c in poly]
    saved=[store.get(data['parent'],'orbit',j) for j in range(order+1)]
    if [digest(c) for c in saved]!=data['saved_orbit_sha256']:raise ValueError('original orbit binding differs')
    # Replay original coordinates after clearing all orbit-scale denominators.
    scaled=[c*K(row['scale']) for c,row in zip(R,saved)]
    den=lcm([c.denominator() for c in scaled]);poly=[B(c*den) for c in scaled]
    original_rows=[vector(B,row['row']) for row in saved]
    if not all(ordered_map('exact-checks',lambda j:not sum((c*row[j] for c,row in zip(poly,original_rows)),B(0)),range(len(saved[0]['row'])),key=task)):
        raise ValueError('candidate fails original t,s identity')
    result={'schema':'CRT-exact-orbit-left-multiple-witness-v1','parent':data['parent'],
            'stored_H':data['stored_H'],'left_multiplier':list(map(str,R)),
            'left_multiplier_order':order,'modular_tasks':tasks,'primes':primes,
            'exact_original_coordinate_dependence':True,'t_and_s_symbolic':True,'orbit_witness':saved,
            'CRT_candidates_accepted_only_after_exact_identity':True}
    store.put(task,'result',0,result)
    print('SAVED',immutable_export('orbit_CRT_exact_left_multiple',result),flush=True)
    return result


if __name__=='__main__':
    ap=argparse.ArgumentParser(description=__doc__);sub=ap.add_subparsers(dest='command',required=True)
    w=sub.add_parser('worker');w.add_argument('parent');w.add_argument('order',type=int);w.add_argument('prime',type=int)
    w.add_argument('--method',choices=['field','bareiss'],default='field')
    r=sub.add_parser('reconstruct');r.add_argument('tasks',nargs='+')
    a=vars(ap.parse_args());command=a.pop('command')
    worker(**a) if command=='worker' else reconstruct(**a)

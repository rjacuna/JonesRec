"""Small symbolic-prime Casoratian reconstruction, preserving both q and Q.

Run with sage -python. This reconstructs universal dependences, not factors.
The evaluated-grid benchmark driver and its receipt are left unchanged.
"""
import hashlib,json,platform,sys,tempfile,time
from itertools import combinations
from math import comb
from pathlib import Path
ROOT=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(ROOT));sys.path.insert(0,str(ROOT/'twobridge'))
from sage.all import QQ,GF,PolynomialRing,matrix,vector,previous_prime,version
from minimality import algebra as a
from ore_crt_division import shift,encode,lift_fraction,decode_qq
from annihilation_division_crt import map_fraction
from skein_store import Store,digest
from benchmark_crt import exact_casoratian,MemoryStore,timed

def generic_dependence(P,k):
    """Universal rows and all minors over the supplied symbolic rational field."""
    K=P[0].parent();r=len(P)-1;dim=comb(r,k)
    rows=[vector(K,[int(i==j) for j in range(r)]) for i in range(r)]
    for t in range(r,dim+k):
        n=t-r
        rows.append(-sum((shift(P[i],n)*rows[n+i] for i in range(r)),vector(K,r))/shift(P[r],n))
    subsets=list(combinations(range(r),k))
    V=[vector(K,[matrix(K,[[rows[t+j][i] for i in I] for j in range(k)]).det()
                  for I in subsets]) for t in range(dim+1)]
    for s in range(1,dim+1):
        A=matrix(K,V[:s+1]).transpose()
        w=next((v for v in A.right_kernel().basis() if v[-1]),None)
        if w is not None:
            w=vector(K,[x/w[-1] for x in w])
            assert A*w==0 # ALL universal coordinates, not selected probes
            return list(w)
    raise AssertionError('no universal dependence')

def symbolic_crt(P,k,store,task):
    primes=[];images=[];prime=536870909
    for _ in range(16): # Explicit small benchmark diagnostic, not production bound
        if primes:prime=int(previous_prime(prime))
        K=PolynomialRing(GF(prime),names=('q','Q')).fraction_field()
        key=str(prime);record=store.get(task,'symbolic_image',key)
        if record is None:
            W=generic_dependence([map_fraction(x,K) for x in P],k)
            record={'prime':prime,'images':list(map(encode,W)),
                    'all_symbolic_modular_coordinates_verified':True}
            store.put(task,'symbolic_image',key,record)
        assert record['all_symbolic_modular_coordinates_verified']
        if images and len(record['images'])!=len(images[0]):continue
        primes.append(prime);images.append(record['images'])
        candidates=[lift_fraction([image[i] for image in images],primes) for i in range(len(record['images']))]
        if any(x is None for x in candidates):continue
        W=[decode_qq(x,a.F) for x in candidates]
        try:a.verify_universal(P,k,W)
        except (ValueError,ZeroDivisionError):continue
        result={'operator':a.encode_op(W),'primes':primes,'q_and_Q_symbolic':True,
                'exact_universal_identity_verified':True}
        store.put(task,'checked_result',0,result);return result
    raise RuntimeError('explicit benchmark prime diagnostic exhausted; no exclusion inferred')

def run():
    outputs=[]
    cases=[('constant-order3-k2',[a.F(-30),a.F(31),a.F(-10),a.F(1)]),
        ('q-dependent-intermediate-order3-k2',list(map(a.F,[-30*a.q**3*a.Q**3,31*a.q**3*a.Q**2,-10*a.q**2*a.Q,1])))]
    with tempfile.TemporaryDirectory(prefix='small-symbolic-crt-') as temporary:
        for name,P in cases:
            task=digest({'P':a.encode_op(P),'k':2});entry={'case':name,'input':a.encode_op(P),'k':2,'trials':[]}
            for trial in range(3):
                exact_seconds,W=timed(lambda:exact_casoratian(P,2))
                def optimized():
                    out=generic_dependence(P,2);a.verify_universal(P,2,out);return out
                optimized_seconds,fast=timed(optimized);assert fast==W
                durable=Store(Path(temporary)/f'{name}-{trial}.sqlite')
                durable_seconds,result=timed(lambda:symbolic_crt(P,2,durable,task))
                memory_seconds,memory=timed(lambda:symbolic_crt(P,2,MemoryStore(),task))
                assert result==memory and a.decode_op(result['operator'])==W
                resume_seconds,resumed=timed(lambda:symbolic_crt(P,2,durable,task));assert resumed==result
                entry['trials'].append({'exact_baseline_verified_seconds':exact_seconds,
                    'exact_monomial_verified_seconds':optimized_seconds,
                    'symbolic_crt_durable_cold_verified_seconds':durable_seconds,
                    'symbolic_crt_memory_cold_verified_seconds':memory_seconds,
                    'symbolic_crt_modular_cache_resume_verified_seconds':resume_seconds,
                    'accepted_prime_count':len(result['primes']),'result':result})
            outputs.append(entry)
    files=[Path(__file__),Path(__file__).with_name('benchmark_crt.py'),ROOT/'minimality/algebra.py',
           ROOT/'twobridge/ore_crt_division.py',ROOT/'twobridge/annihilation_division_crt.py',
           ROOT/'twobridge/annihilation_orbit_crt.py',ROOT/'twobridge/skein_store.py']
    receipt={'schema':'small-symbolic-prime-Casoratian-benchmark-v1','host':platform.platform(),
        'sage_version':str(version()),'python_version':sys.version,'workers':1,'repetitions':3,
        'source_hashes':{str(p):hashlib.sha256(p.read_bytes()).hexdigest() for p in files},
        'benchmarks':outputs,'scope':'Candidate universal dependence reconstruction, not unknown Ore factor discovery',
        'timing_boundary':'Initialized Sage and inputs; all timings include independent characteristic-zero universal check; durable routes also save immutable image/result facts',
        'modular_boundary':'GF(p)(q,Q), both parameters symbolic; every universal minor coordinate checked',
        'diagnostic_prime_budget':16,'notation':'E shift; Q q^n multiplication; EQ=qQE'}
    raw=json.dumps(receipt,sort_keys=True,indent=2)+'\n';h=hashlib.sha256(raw.encode()).hexdigest()
    path=Path(__file__).parent/f'symbolic_crt_receipt_{h[:16]}.json'
    with path.open('x') as f:f.write(raw)
    print('RECEIPT',path,flush=True)

if __name__=='__main__':run()

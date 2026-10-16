"""Small matched exact/CRT benchmarks; production sources remain unchanged.

Run: sage -python research/minimality_improvements_20261014/benchmark_crt.py
All times include mandatory exact candidate verification; warm resume is
reported separately. CRT division knows its divisor and does not discover it.
"""
import hashlib, json, platform, sys, tempfile, time
from copy import deepcopy
from pathlib import Path
ROOT=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(ROOT));sys.path.insert(0,str(ROOT/'twobridge'))
from sage.all import QQ, PolynomialRing, matrix, vector, version
from minimality import algebra as a
from minimality import casoratian as c
from ore_crt_division import product, divide
from annihilation_division_crt import reconstruct_division, exact_product_with_remainder
from skein_store import Store,digest
from ore_algebra import OreAlgebra

def timed(fn):
    start=time.perf_counter();value=fn()
    return time.perf_counter()-start,value

def source_hash(path):return hashlib.sha256(Path(path).read_bytes()).hexdigest()

class MemoryStore:
    """Immutable in-memory arithmetic cache; never used as a durable receipt."""
    def __init__(self):self.data={}
    def get(self,task,kind,slot):return deepcopy(self.data.get((task,kind,str(slot))))
    def put(self,task,kind,slot,value):
        key=(task,kind,str(slot))
        if key in self.data and self.data[key]!=value:raise ValueError('immutable memory binding conflict')
        self.data[key]=deepcopy(value)
    def slots(self,task,kind):return [slot for t,k,slot in self.data if t==task and k==kind]

def exact_casoratian(P,k):
    from math import comb
    dim=comb(len(P)-1,k);V=a.casoratian_vectors(P,k,dim+1)
    for s in range(1,dim+1):
        for v in matrix(a.F,V[:s+1]).transpose().right_kernel().basis():
            if v[-1]:
                W=[x/v[-1] for x in v]
                a.verify_universal(P,k,W);return W
    raise AssertionError('no universal dependence')

def run():
    K=PolynomialRing(QQ,names=('q','x')).fraction_field();q,x=K.ring().gens()
    U=PolynomialRing(QQ,'q').fraction_field();uq=U.gen()
    T=PolynomialRing(U,'x');tx=T.gen();OA=OreAlgebra(T,'Qx',q=uq);E=OA.gen()
    def ore(P):
        def coefficient(f):
            def polynomial(p):return sum((U(v)*uq**i*tx**j for (i,j),v in p.dict().items()),T(0))
            return T.fraction_field()(polynomial(f.numerator()))/polynomial(f.denominator())
        return sum((coefficient(f)*E**i for i,f in enumerate(P)),OA(0))
    rows=[]
    specs=[('polynomial-zero-remainder',1,False,False),
           ('rational-nonzero-remainder',1,True,True),
           ('rational-high-height',10**18+3,True,False)]
    with tempfile.TemporaryDirectory(prefix='small-crt-review-') as temporary:
        for name,height,rational,nonzero in specs:
            A=[K((x+q)/(1+x*q)) if rational else K(x+q),K(1)]
            R=[K(height*(q*x+1)/(x+q)) if rational else K(q*x),K(1/(x*q+1)) if rational else K(x+1),K(1)]
            P=product(R,A)
            if nonzero:P[0]+=K((q+x)/(x+1))
            P_a=[a.F(f(q=a.q,x=a.Q)) for f in P]
            A_a=[a.F(f(q=a.q,x=a.Q)) for f in A]
            P_o,A_o=ore(P),ore(A)
            entry={'operation':'known-right-divisor-division','case':name,
                   'input':{'P':list(map(str,P)),'A':list(map(str,A))},'trials':[]}
            for trial in range(3):
                def exact():
                    Q,rem=divide(P,A);assert exact_product_with_remainder(P,A,Q,rem);return Q,rem
                exact_seconds,expected=timed(exact)
                exact_division_only_seconds,_=timed(lambda:divide(P,A))
                def minimal():
                    Q,rem=a.divide(P_a,A_a)
                    assert a.product(Q,A_a)==a.trim([f-(rem[i] if i<len(rem) else 0) for i,f in enumerate(P_a)])
                    return Q,rem
                minimal_seconds,_=timed(minimal)
                minimal_division_only_seconds,_=timed(lambda:a.divide(P_a,A_a))
                def ore_division():
                    Q,rem=P_o.quo_rem(A_o);assert Q*A_o+rem==P_o;return Q,rem
                ore_seconds,_=timed(ore_division)
                store=Store(Path(temporary)/f'{name}-{trial}.sqlite');task=digest(entry['input'])
                crt_seconds,result=timed(lambda:reconstruct_division(P,A,store,task))
                assert result==expected
                memory=MemoryStore()
                crt_memory_seconds,memory_result=timed(lambda:reconstruct_division(P,A,memory,task))
                assert memory_result==expected
                # A cached-result loader trusts prior checked_result; benchmark
                # deliberately adds a fresh exact replay for comparable assurance.
                def resume():
                    Q,rem=reconstruct_division(P,A,store,task)
                    assert exact_product_with_remainder(P,A,Q,rem);return Q,rem
                resume_seconds,resumed=timed(resume);assert resumed==expected
                with store.connect() as db:
                    evidence=[json.loads(z[0]) for z in db.execute("SELECT o.payload FROM skein_bindings b JOIN skein_objects o ON b.object_hash=o.hash WHERE b.kind='division_evidence'")]
                entry['trials'].append({'exact_shift_optimized_seconds':exact_seconds,
                    'minimality_exact_seconds':minimal_seconds,'ore_algebra_quo_rem_seconds':ore_seconds,
                    'crt_cold_seconds':crt_seconds,'crt_resume_reverified_seconds':resume_seconds,
                    'crt_memory_cold_verified_seconds':crt_memory_seconds,
                    'exact_division_only_seconds':exact_division_only_seconds,
                    'minimality_division_only_seconds':minimal_division_only_seconds,
                    'accepted_prime_count':len(evidence[0]['prime_tasks']),
                    'quotient':list(map(str,result[0])),'remainder':list(map(str,result[1])),
                    'exact_product_with_remainder_verified':True})
            rows.append(entry)
        for name,P,k,start,repetitions in [('constant-order3-k2',[a.F(-30),a.F(31),a.F(-10),a.F(1)],2,1,3),
                               ('q-dependent-order2-k2',a.product([-2*a.Q,1],[-3*a.Q,1]),2,2,3),
                               ('q-dependent-order3-k2',[-30*a.q**3*a.Q**3,31*a.q**3*a.Q**2,-10*a.q**2*a.Q,1],2,9,1)]:
            entry={'operation':'universal-Casoratian-construction','case':name,'input':a.encode_op(P),'k':k,'repetitions':repetitions,'trials':[]}
            for trial in range(repetitions):
                exact_seconds,W=timed(lambda:exact_casoratian(P,k))
                store=Store(Path(temporary)/f'{name}-{trial}.sqlite');task=digest({'P':a.encode_op(P),'k':k})
                crt_seconds,result=timed(lambda:c.build(P,k,store,task,start_degree=start,max_degree=max(4,start)))
                assert result.get('verification')=='exact-universal-identity'
                assert a.decode_op(result['operator'])==W
                memory=MemoryStore()
                memory_seconds,memory_result=timed(lambda:c.build(P,k,memory,task,start_degree=start,max_degree=max(4,start)))
                assert memory_result==result
                resume_seconds,repeated=timed(lambda:c.build(P,k,store,task,start_degree=start,max_degree=max(4,start)))
                assert repeated==result
                entry['trials'].append({'exact_dependence_verified_seconds':exact_seconds,
                    'crt_cold_verified_seconds':crt_seconds,'crt_sample_resume_verified_seconds':resume_seconds,
                    'crt_memory_cold_verified_seconds':memory_seconds,
                    'accepted_prime_count':len(result['primes']),'support_degree':result['support_degree'],
                    'result':result,'exact_universal_verified':True})
            rows.append(entry)
    # Capability inspection: genuine unknown first-order factor discovery.
    # This is not compared as if it were known-divisor reconstruction.
    import ore_algebra, importlib
    factor_source=Path(importlib.import_module('ore_algebra.ore_operator_1_1').__file__)
    from aj import ore_patch
    ore_patch.install()
    V=PolynomialRing(QQ,'x');vx=V.gen();numeric=OreAlgebra(V,'Qx',q=2);En=numeric.gen()
    L=(En-vx).lclm(vx*En-2*(vx+5))
    factor_trials=[]
    for _ in range(3):
        def discover_and_verify():
            families=L.right_factors(order=1)
            for family in families:
                for factor in family:assert L.quo_rem(factor)[1]==0
            flat=[factor for family in families for factor in family]
            assert flat
            covered=flat[0].lclm(*flat[1:]) if len(flat)>1 else flat[0]
            assert covered.order()==L.order() and L.quo_rem(covered)[1]==0
            return families
        seconds,families=timed(discover_and_verify)
        factor_trials.append({'seconds':seconds,'families':[[str(f) for f in family] for family in families],
                              'every_basis_factor_verified':True,'known_constructed_factor_space_covered':True})
    files=[Path(__file__),ROOT/'minimality/algebra.py',ROOT/'minimality/casoratian.py',
        ROOT/'twobridge/ore_crt_division.py',ROOT/'twobridge/annihilation_division_crt.py',
        ROOT/'twobridge/parallel_backend.py',ROOT/'twobridge/eight_eleven_unboil.py',ROOT/'aj/ore_patch.py',factor_source]
    receipt={'schema':'small-exact-CRT-benchmark-v1','host':platform.platform(),'sage_version':str(version()),
        'python_version':sys.version,'workers':1,'repetitions':3,
        'timing_boundaries':{'runtime':'initialized Sage; inputs preconstructed',
            'exact_optimized':'divide plus cleared-denominator product/remainder check; no persistence',
            'minimality_exact':'divide plus rational running-sum product check; no persistence',
            'ore_algebra':'quo_rem plus native exact product check; no persistence',
            'crt_cold':'modular arithmetic/reconstruction/exact check plus durable SQLite facts and evidence',
            'crt_memory_cold':'same CRT algorithm with immutable in-memory cache; no durable SQLite',
            'division_only':'separate direct division invocation without product replay or persistence'},
        'source_hashes':{str(p):source_hash(p) for p in files},'benchmarks':rows,
        'numeric_q2_unknown_first_order_factor_search':factor_trials,
        'scope':'small synthetic operations; no real-knot searches; no assertion of generic factor-discovery speedup',
        'notation':'E is forward shift, Q is q^n multiplication; internal x maps to Q and Ore Qx maps to E'}
    raw=json.dumps(receipt,sort_keys=True,indent=2)+'\n';hash_=hashlib.sha256(raw.encode()).hexdigest()
    output=Path(__file__).parent/f'benchmark_receipt_{hash_[:16]}.json'
    with output.open('x') as f:f.write(raw)
    print('RECEIPT',output,flush=True)
    for entry in rows:print(entry['case'],entry['trials'],flush=True)

if __name__=='__main__':run()

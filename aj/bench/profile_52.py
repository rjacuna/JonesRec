"""Comparable 5_2 C-recurrence arithmetic timings (Sage), excluding startup.
Inputs are explicit sum values. Neither guessing route proves all-index
annihilation; compare separately with symbolic telescoper generation.
"""
import sys,time,json,resource,argparse,random
from pathlib import Path
ROOT=Path(__file__).resolve().parents[2]
sys.path[:0]=[str(ROOT/'aj'),str(ROOT/'skein')]
from sage.all import QQ,ZZ,PolynomialRing,q_binomial
import numpy as np

ap=argparse.ArgumentParser();ap.add_argument('backend',choices=['jonesrec','ore']);ap.add_argument('--repeat',type=int,default=3)
a=ap.parse_args()
R=PolynomialRing(ZZ,'q');q=R.gen()
t=time.perf_counter()
values=[(-1)**n*q**(n*(n+3)//2)*sum(q**(k*(k+1))*q_binomial(n,k,q=q) for k in range(n+1)) for n in range(32)]
preparation=time.perf_counter()-t
polys=[{int(e):int(c) for e,c in f.dict().items()} for f in values]
report={'backend':a.backend,'task':'guess C(5_2) from 32 exact sum values','preparation_seconds':preparation,'trials':[]}
if a.backend=='jonesrec':
    import qhsolve as qh
    def fn(p,npts):
        rng=random.Random(p);qs=np.array(rng.sample(range(2,p-1),max(2,npts)),dtype=np.int64)
        return qs,qh.eval_laurent(polys,qs,p)
    def run():
        seq=qh.ArraySequence(fn,terms=len(values),polys=polys)
        u,info=qh.solve(seq,qh.PRIMES[:2],procs=1,max_order=2,max_degree=3,verbose=False)
        assert u is not None
        expected={tuple(x[:3]):x[3] for x in json.loads((ROOT/'out/qholo/5_2_recC.json').read_text())['cells']}
        assert u==expected,(u,expected)
        return {'order':2,'terms':len(u),'matches_stored_operator':True}
else:
    from ore_algebra import OreAlgebra,guess
    B=PolynomialRing(QQ,'q').fraction_field();qb=B.gen();P=PolynomialRing(B,'Q');Q=P.gen()
    OA=OreAlgebra(P,('E',{Q:qb*Q},{}))
    data=[B(f) for f in values]
    E=OA.gen();expected=E**2+(qb**3*Q+qb**4*Q-qb**5*Q**2+qb**7*Q**3)*E+qb**6*Q**2-qb**7*Q**3
    def run():
        op=guess(data,OA,order=2,degree=3)
        assert op==op.leading_coefficient()*expected
        return {'order':int(op.order()),'matches_stored_operator':True}
for i in range(a.repeat):
    wall=time.perf_counter();cpu=time.process_time();result=run()
    report['trials'].append(dict(seconds=time.perf_counter()-wall,cpu_seconds=time.process_time()-cpu,**result))
    print(a.backend,i,report['trials'][-1],flush=True)
report['max_rss_bytes']=resource.getrusage(resource.RUSAGE_SELF).ru_maxrss
out=ROOT/'out/profiles/5_2'/f'{a.backend}.json';out.parent.mkdir(parents=True,exist_ok=True);out.write_text(json.dumps(report,indent=2)+'\n')

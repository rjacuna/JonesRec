"""Fresh exact 5_2 benchmarks; hashes exclude timings and worker count."""
import json
import time
from pathlib import Path
from parallel_backend import parallel
from skein_store import Store,digest
from u_optimized_pipeline import fused_trace,laurent_columns,moment_columns,curve_for
from u_laurent_engine import compile_diagram,evaluate,encode
from u_laurent_crt import reconstruct
from k811_longitude_first_jet import basis
from le_geometry import as_curve
from annihilation_division_crt import reconstruct_division,exact_product_with_remainder
from ore_crt_division import product,divide
from sage.all import QQ,PolynomialRing
from annihilation_checks import implementation_manifest
from trefoil_pipeline import ROOT

def run():
    root=ROOT/'out/parallel_52';root.mkdir(exist_ok=True)
    records=[];references={}
    def measure(name,workers,stages,fn):
        started=time.perf_counter()
        with parallel(workers,stages): result=fn()
        seconds=time.perf_counter()-started;h=digest(result)
        if name in references: assert h==references[name],(name,workers,h,references[name])
        else: references[name]=h
        row={'work':name,'workers':workers,'stages':stages,'seconds':seconds,'sha256':h,'exact_match':True}
        records.append(row);print('BENCH',json.dumps(row),flush=True)
        (root/'progress.json').write_text(json.dumps(records,indent=2))
    for workers,stages in ((1,[]),(2,None),(4,None),(2,['columns']),(2,['frontier'])):
        measure('full_U_and_slides',workers,stages,lambda:fused_trace(7,5,None,backend='laurent')[0])
    spec,_=compile_diagram([as_curve(curve_for(7,5,'U'))]+basis(3),r3=200,beam=50)
    for workers in (1,2,4):
        measure('frontier',workers,['frontier'],lambda:encode(evaluate(spec)[0]))
        measure('integer_CRT',workers,['primes'],lambda:encode(reconstruct(spec)[0]))
    # All dual-pairing nodes and reconstructed colors for actual 5_2 U.
    for workers in (1,2):
        measure('moment_nodes',workers,['moments','interpolation'],lambda:list(map(str,moment_columns(curve_for(7,5,'U'),3,None)[0])))
    B=PolynomialRing(QQ,names=('q','x'));K=B.fraction_field();q,x=map(K,B.gens())
    # Read the actual stored 5_2 A; construct a known left multiple so the
    # independent division check has an exact, nonzero-remainder oracle.
    from annihilation_inputs import stored_operator
    stored=stored_operator('5_2','A');A=[]
    for i in range(stored['order']+1):
        A.append(sum(K(c)*q**(e-j)*x**j for k,j,e,c in stored['coefficients'] if k==i))
    R=[q*x+1,(q+x)/(x+1),q**2*x**2+2];P=product(R,A);P[0]+=1
    expected=list(map(str,R))+['1']
    for workers in (1,2,4):
        def algebra():
            value=product(R,A);Q,rem=divide(P,A)
            assert Q==R and rem[0]==1 and not any(rem[1:])
            assert exact_product_with_remainder(P,A,Q,rem)
            assert not exact_product_with_remainder(P,A,Q,[K(0)]*len(rem))
            return list(map(str,value))+list(map(str,Q+rem))
        measure('Ore_product_division_exact_check',workers,None,algebra)
        path=root/('division-'+str(workers)+'.sqlite')
        # deterministic fresh database scope for the benchmark invocation
        if path.exists(): path=root/('division-'+str(workers)+'-'+str(len(list(root.glob('division-*'))))+'.sqlite')
        store=Store(path)
        measure('Wang_known_divisor',workers,['primes','exact-checks'],lambda:list(map(str,sum(reconstruct_division(P,A,store,'5_2-benchmark'),[]))))
    result={'schema':'parallel-52-benchmark-v1','measurements':records,'all_exact_matches':True,
            'implementation':implementation_manifest(),'timings_include_process_startup':True,
            'full_U_includes_compilation':True,'CRT_uses_symbolic_parameter':True}
    path=ROOT/'aj/data'/('parallel_52_benchmark_'+digest(result)[:16]+'.json')
    path.write_text(json.dumps(result,indent=2));print('RECEIPT',path,flush=True)
    return result

if __name__=='__main__':run()

"""Compare evaluated reconstruction backends using archived U, never rebuild U.

Run with PYTHONPATH=twobridge sage -python ... --backend firefly|finiteflow
--knot 4_1|5_2 --label UNUSED_LABEL. --test exercises the native solvers.
"""
import argparse,hashlib,resource,runpy,time
from pathlib import Path
from sage.all import QQ,PolynomialRing,vector
from trefoil_pipeline import ROOT
from figure_eight_pipeline import immutable_export
from skein_store import Store,digest

native=runpy.run_path(str(ROOT/'twobridge/native_reconstruction/backend.sage'))

def test(backend,label):
    C=PolynomialRing(QQ,names=('u','s'));u,s=C.gens();F=C.fraction_field()
    rows=[[u+1,0],[0,s+1],[-u,-s]]
    result,observation=native['run_kernel'](rows,backend,ROOT/'out/native-reconstruction/tests'/label)
    assert result==[F(u)/(u+1),F(s)/(s+1),F(1)]
    assert sum((c*vector(F,row) for c,row in zip(result,rows)),vector(F,2))==0
    bad=list(result);bad[0]+=1
    assert sum((c*vector(F,row) for c,row in zip(bad,rows)),vector(F,2))!=0
    print('PASS native rational kernel and rejected perturbed coefficient',backend,observation,flush=True)
    zero_rows=[[1,0],[0,s+1],[0,-s]]
    z,observation=native['run_kernel'](zero_rows,backend,ROOT/'out/native-reconstruction/tests'/(label+'-zero'))
    assert z==[F(0),F(s)/(s+1),F(1)]
    assert sum((c*vector(F,row) for c,row in zip(z,zero_rows)),vector(F,2))==0
    print('PASS omitted-zero reconstruction mapping',backend,observation,flush=True)

def benchmark(knot,backend,label):
    import automate_stored_annihilation as driver
    original=driver.run
    # The original benchmark pins the actual A/H revisions on driver and
    # checker; delegate native discovery's lookups to that same pinned reader.
    native['run'].__globals__['stored_operator']=lambda *a,**kw:driver.stored_operator(*a,**kw)
    driver.run=lambda *a,**kw:native['run'](*a,backend=backend,**kw)
    dependencies=native['versions'](backend)
    child0=resource.getrusage(resource.RUSAGE_CHILDREN)
    bench=runpy.run_path(str(ROOT/'aj/bench/benchmark_matrix_to_A.sage'))
    try:result=bench['case'](knot,'U',label)
    finally:driver.run=original
    child1=resource.getrusage(resource.RUSAGE_CHILDREN)
    child_cpu=(child1.ru_utime+child1.ru_stime)-(child0.ru_utime+child0.ru_stime)
    if dependencies!=native['versions'](backend):raise ValueError('native source changed during benchmark')
    own_source=Path(__file__).read_text()
    receipt={'schema':'native-matrix-to-A-benchmark-v1','backend':dependencies,'knot':knot,
             'result':result,'native_child_cpu_seconds':child_cpu,
             'total_cpu_seconds':child_cpu+result['total']['cpu_seconds'],
             'wrapper_source':own_source,'wrapper_source_sha256':hashlib.sha256(own_source.encode()).hexdigest(),
             'comparison_longitude_receipt':'benchmark_matrix_to_A_3eafc7219f929849.json',
             'matrix_generation_calls':result['matrix_generation_calls'],'stored_A_in_Ann_J':result['stored_A_in_Ann_J']}
    store=Store(ROOT/'out/benchmark_matrix_to_A'/label/'facts.sqlite')
    task=digest({'backend':dependencies,'knot':knot,'wrapper_source_sha256':receipt['wrapper_source_sha256']})
    store.put(task,'checked_native_benchmark',0,receipt)
    store.event(task,'native_child_cpu_measurement',seconds=child_cpu)
    print('NATIVE_BENCHMARK_RECEIPT',immutable_export('native_matrix_to_A_benchmark',receipt),flush=True)

if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__);p.add_argument('--backend',choices=['firefly','finiteflow'],required=True)
    p.add_argument('--knot',choices=['4_1','5_2'],default='5_2');p.add_argument('--label',required=True);p.add_argument('--test',action='store_true')
    a=p.parse_args();test(a.backend,a.label) if a.test else benchmark(a.knot,a.backend,a.label)

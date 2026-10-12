"""Independent fresh Sage process per 5_2 case, plus same-process warm repeat."""
import argparse,json,resource,subprocess,time,sys,tempfile
from pathlib import Path
ROOT=Path(__file__).resolve().parents[1]

def child(case,workers):
    from parallel_backend import parallel
    from skein_store import digest
    from annihilation_checks import implementation_manifest
    source_before=digest(implementation_manifest())
    from u_optimized_pipeline import fused_trace,curve_for,moment_columns
    from u_laurent_engine import compile_diagram,evaluate,encode
    from u_laurent_crt import reconstruct
    from k811_longitude_first_jet import basis
    from le_geometry import as_curve
    stages=None
    temporary=None
    if case=='full_U':fn=lambda:fused_trace(7,5,None,backend='laurent')[0]
    elif case=='full_U_store':
        from skein_store import Store
        temporary=tempfile.TemporaryDirectory();store=Store(Path(temporary.name)/'work.sqlite')
        fn=lambda:fused_trace(7,5,store,backend='laurent')[0]
    elif case=='moments':
        stages=['moments','interpolation'];fn=lambda:list(map(str,moment_columns(curve_for(7,5,'U'),3,None)[0]))
    else:
        spec,_=compile_diagram([as_curve(curve_for(7,5,'U'))]+basis(3),r3=200,beam=50)
        if case=='CRT':stages=['primes'];fn=lambda:encode(reconstruct(spec)[0])
        else:stages=['frontier'];fn=lambda:encode(evaluate(spec)[0])
    rows=[]
    for state in ('cold','warm'):
        begin=time.perf_counter()
        with parallel(workers,stages):value=fn()
        rows.append({'state':state,'seconds':time.perf_counter()-begin,'sha256':digest(value)})
    assert rows[0]['sha256']==rows[1]['sha256']
    assert digest(implementation_manifest())==source_before,'sources changed during benchmark'
    # macOS reports bytes, Linux KiB. RUSAGE_CHILDREN is max per child,
    # not aggregate simultaneous RSS; retain that explicit limitation.
    return {'case':case,'workers':workers,'measurements':rows,'implementation_sha256':source_before,
            'parent_maxrss':resource.getrusage(resource.RUSAGE_SELF).ru_maxrss,
            'child_maxrss':resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss,
            'rss_scope':'per-process high-water marks, not aggregate peak'}

def run():
    from skein_store import digest
    from annihilation_checks import implementation_manifest
    rows=[];reference={}
    for case in ('full_U','full_U_store','frontier','CRT','moments'):
        for workers in (1,2,4):
            started=time.perf_counter()
            result=subprocess.run([sys.executable,__file__,'--case',case,'--workers',str(workers)],capture_output=True,text=True)
            path=ROOT/'out'/('parallel_52_cold_'+case+'_'+str(workers)+'.log')
            path.write_text(result.stdout+result.stderr)
            if result.returncode:raise RuntimeError(str(path)+'\n'+result.stderr)
            row=json.loads(next(line.removeprefix('RESULT ') for line in result.stdout.splitlines() if line.startswith('RESULT ')))
            row['whole_process_seconds']=time.perf_counter()-started
            h=row['measurements'][0]['sha256']
            if case in reference:assert reference[case]==h
            else:reference[case]=h
            rows.append(row);print('COLD BENCH',json.dumps(row),flush=True)
    assert len({row['implementation_sha256'] for row in rows})==1,'mixed source versions'
    assert digest(implementation_manifest())==rows[0]['implementation_sha256']
    receipt={'schema':'parallel-52-isolated-benchmark-v1','rows':rows,'all_exact_comparisons_passed':True,
             'timing_scope':'fresh Sage subprocess for each case and worker count; warm repeat explicitly separate',
             'implementation':implementation_manifest()}
    path=ROOT/'aj/data'/('parallel_52_isolated_'+digest(receipt)[:16]+'.json')
    path.write_text(json.dumps(receipt,indent=2));print('RECEIPT',path,flush=True)

if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('--case');p.add_argument('--workers',type=int,default=1);a=p.parse_args()
    if a.case:print('RESULT '+json.dumps(child(a.case,a.workers)),flush=True)
    else:run()

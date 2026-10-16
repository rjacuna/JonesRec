"""Warm, memory-admitted local batch of frozen certifications. No network calls.

A fixed initializer pins inputs per process. Each job owns a separate output
store; no changing closures or shared SQLite writers. Nested worker budgets
are reserved per active job. Memory estimates are admission limits, not RSS caps.
"""
import argparse
from concurrent.futures import ProcessPoolExecutor,wait,FIRST_COMPLETED
import gzip,hashlib,json,multiprocessing,os,signal,time
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parents[2]/'twobridge'))

_BUNDLE=None
_EXPECTED=None

def initialize(path,expected):
    global _BUNDLE,_EXPECTED
    os.setsid()  # cancel the warm coordinator and its nested workers together
    raw=Path(path).read_bytes()
    if hashlib.sha256(raw).hexdigest()!=expected['input_sha256']:raise ValueError('input bundle changed')
    _EXPECTED=expected
    _BUNDLE=json.loads(gzip.decompress(raw))
    from run_frozen_benchmark import KNOTS
    if _BUNDLE['knots']!=list(KNOTS) or _BUNDLE['new_plan_search_allowed'] or _BUNDLE['Hhat_allowed']:
        raise ValueError('invalid frozen workload')

def verify_sources():
    from annihilation_checks import implementation_manifest
    from checkpoint_export import file_sha256
    import run_frozen_benchmark
    if implementation_manifest()!=_EXPECTED['implementation'] or file_sha256(run_frozen_benchmark.__file__)!=_EXPECTED['runner_sha256']:
        raise ValueError('warm worker sources changed; start a new pinned batch')


def execute(job):
    verify_sources()
    from run_frozen_benchmark import run_family
    from skein_store import digest
    family=next(f for f in _BUNDLE['families'] if f['knot']==job['knot'])
    result=run_family(family,digest(_BUNDLE),Path(job['directory']),job['workers'],replay=job.get('replay',False))
    verify_sources()
    return {'job':job,'worker_pid':os.getpid(),'result':result}

def validate(jobs,cores,memory):
    if cores<1 or memory<1:raise ValueError('positive batch budgets required')
    paths=[]
    for job in jobs:
        if job['workers']<1 or job['workers']+1>cores:raise ValueError('job exceeds core budget including coordinator')
        if job['memory_bytes']<1 or job['memory_bytes']>memory:raise ValueError('job exceeds declared memory budget')
        path=Path(job['directory']).resolve()
        if any(path.is_relative_to(p) or p.is_relative_to(path) for p in paths):raise ValueError('job stores must be disjoint')
        paths.append(path)

def run(inputs,jobs,cores,memory,*,max_jobs=4,deadline=None,worker_baseline_bytes=384*2**20,expected=None):
    from annihilation_checks import implementation_manifest
    from checkpoint_export import file_sha256
    import run_frozen_benchmark
    expected=expected or {'implementation':implementation_manifest(),'input_sha256':file_sha256(inputs),
                          'runner_sha256':file_sha256(run_frozen_benchmark.__file__)}
    validate(jobs,cores,memory)
    if max_jobs<1:raise ValueError('positive job concurrency required')
    pending=list(enumerate(jobs));active={};results=[None]*len(jobs)
    if worker_baseline_bytes<0 or any(j['memory_bytes']<worker_baseline_bytes for j in jobs):raise ValueError('job memory estimate must include resident worker baseline')
    count=min(max_jobs,len(jobs) or 1)
    while count>1 and any(count*worker_baseline_bytes+j['memory_bytes']-worker_baseline_bytes>memory for j in jobs):count-=1
    core_used=0;memory_used=count*worker_baseline_bytes;peak_memory=memory_used;peak_cores=0
    pool=ProcessPoolExecutor(max_workers=count,
        mp_context=multiprocessing.get_context('spawn'),initializer=initialize,initargs=(str(inputs),expected),max_tasks_per_child=16)
    failed=True;worker_groups=set()
    try:
        while pending or active:
            if deadline is not None and time.time()>=deadline:raise TimeoutError('batch deadline reached')
            for index,job in list(pending):
                cost=job['workers']+1
                if len(active)>=max_jobs or core_used+cost>cores or memory_used+job['memory_bytes']-worker_baseline_bytes>memory:continue
                active[pool.submit(execute,job)]=(index,job)
                pending.remove((index,job));core_used+=cost;memory_used+=job['memory_bytes']-worker_baseline_bytes
                peak_cores=max(peak_cores,core_used);peak_memory=max(peak_memory,memory_used)
            if pool._processes:
                worker_groups={p.pid for p in pool._processes.values() if p.pid}
            done,_=wait(active,timeout=min(1,max(0,deadline-time.time())) if deadline else 1,return_when=FIRST_COMPLETED)
            for future in done:
                index,job=active.pop(future);core_used-=job['workers']+1;memory_used-=job['memory_bytes']-worker_baseline_bytes
                results[index]=future.result()
        failed=False
    finally:
        if failed:
            for group in worker_groups:
                try:os.killpg(group,signal.SIGTERM)
                except ProcessLookupError:pass
            if hasattr(pool,'terminate_workers'):pool.terminate_workers()
            else:
                for p in list((pool._processes or {}).values()):p.terminate()
                pool.shutdown(wait=True,cancel_futures=True)
        else:pool.shutdown(wait=True)
    return {'schema':'warm-frozen-batch-v1','results':results,'peak_reserved_cores':peak_cores,
            'peak_reserved_memory_bytes':peak_memory,'memory_budget_is_estimated':True,'worker_baseline_bytes':worker_baseline_bytes,'pool_size':count}

def main():
    p=argparse.ArgumentParser(description=__doc__);p.add_argument('--manifest',type=Path,required=True)
    p.add_argument('--output',type=Path,required=True);a=p.parse_args()
    spec=json.loads(a.manifest.read_text())
    from skein_store import digest
    from checkpoint_export import file_sha256
    from annihilation_checks import implementation_manifest
    import run_frozen_benchmark
    expected={'implementation':implementation_manifest(),'input_sha256':file_sha256(spec['inputs']),
              'runner_sha256':file_sha256(run_frozen_benchmark.__file__)}
    binding=digest({'expected':expected,'spec':spec,'batch_runner_sha256':file_sha256(__file__)})
    if a.output.exists():
        saved=json.loads(a.output.read_text())
        if saved.get('binding')!=binding:raise ValueError('completed batch input mismatch')
        return
    result=run(spec['inputs'],spec['jobs'],spec['cores'],spec['memory_bytes'],
        max_jobs=spec.get('max_jobs',4),deadline=spec.get('deadline'),worker_baseline_bytes=spec.get('worker_baseline_bytes',384*2**20),expected=expected)
    result['binding']=binding
    from enhanced_certification import export
    export(a.output,result)

if __name__=='__main__':main()

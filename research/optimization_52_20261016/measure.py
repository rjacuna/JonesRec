"""Fresh-process measurement of one complete 20-input exact 5_2 family."""
import argparse,gc,gzip,hashlib,json,resource,statistics,sys,time,tracemalloc
from pathlib import Path
ROOT=Path(__file__).resolve().parents[2];HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(ROOT/'twobridge'))
import packed_polynomial_burden as K
import structural_burden as B
import engines as E

MODES=('baseline','compact','monomial','batched','sliced','tangle1','tangle','tangle3')

def main():
    ap=argparse.ArgumentParser();ap.add_argument('mode',choices=MODES);ap.add_argument('--repetitions',type=int,default=9)
    args=ap.parse_args()
    path=ROOT/'research/burden_expanded_52_20261015/final.json.gz';raw=path.read_bytes()
    rows=json.loads(gzip.decompress(raw))['records'];specs=[r['selected_spec'] for r in rows]
    expected=[B.U.decode(r['polynomial']) for r in rows]
    started=time.perf_counter()
    plans=([E.compile_plans(s) for s in specs] if args.mode in ('compact','tangle1','tangle','tangle3') else
           [E.slice_plans(s) for s in specs] if args.mode=='sliced' else None)
    preparation=time.perf_counter()-started
    def evaluate(i):
        spec=specs[i]
        if args.mode=='baseline':return E.step_audit(spec,K.step)
        if args.mode=='compact':return E.compact_audit(spec,plans[i])
        if args.mode=='monomial':return E.step_audit(spec,E.monomial_step)
        if args.mode=='batched':return E.step_audit(spec,E.batched_step)
        if args.mode=='sliced':return E.sliced_audit(spec,plans[i])
        return E.tangle_audit(spec,plans[i],blocksize={'tangle1':1,'tangle':2,'tangle3':3}[args.mode])
    def family():
        started=time.perf_counter();outputs=[evaluate(i) for i in range(len(rows))];seconds=time.perf_counter()-started
        for i,((out,stats),ref) in enumerate(zip(outputs,expected)):
            if out!=ref:raise ValueError(f"{args.mode} changed polynomial {rows[i]['diagram']}:{rows[i]['core_power']}")
        return seconds,outputs
    cold,outputs=family();times=[]
    for _ in range(args.repetitions):
        gc.collect();seconds,outputs=family();times.append(seconds)
    rss=resource.getrusage(resource.RUSAGE_SELF).ru_maxrss
    if args.mode.startswith('tangle'):E.open_operator.cache_clear()
    gc.collect();tracemalloc.start();family();current,peak=tracemalloc.get_traced_memory();tracemalloc.stop()
    # Mac reports bytes; Linux reports KiB.
    if sys.platform!='darwin':rss*=1024
    counters=[stats for out,stats in outputs]
    result={'mode':args.mode,'inputs':len(rows),'all_polynomials_equal':True,
            'dataset_sha256':hashlib.sha256(raw).hexdigest(),
            'sources':{p.name:hashlib.sha256(p.read_bytes()).hexdigest() for p in HERE.glob('*.py')},
            'preparation_seconds':preparation,'cold_family_seconds':cold,'warm_family_seconds':times,
            'warm_median_seconds':statistics.median(times),'process_peak_rss_bytes':rss,
            'family_peak_tracemalloc_bytes':peak,'packed_updates':sum(s['packed_updates'] for s in counters),
            'template_updates':sum(s['template_updates'] for s in counters),
            'operator_cache':E.open_operator.cache_info()._asdict() if args.mode.startswith('tangle') else None}
    print(json.dumps(result,sort_keys=True),flush=True)

if __name__=='__main__':main()

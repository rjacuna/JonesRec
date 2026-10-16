"""Compare unchanged packed and compact kernels on all 26 exact 6_1 inputs."""
import argparse,gc,gzip,hashlib,json,resource,statistics,subprocess,sys,time,tracemalloc
from pathlib import Path
ROOT=Path(__file__).resolve().parents[2];HERE=Path(__file__).resolve().parent
sys.path[:0]=[str(ROOT/'twobridge'),str(ROOT/'research/optimization_52_20261016')]
import engines as E
import packed_polynomial_burden as K
import structural_burden as B

def worker(mode):
    source=ROOT/'research/burden_minimum_20261015/6_1/polished.json.gz'
    rows=json.loads(gzip.decompress(source.read_bytes()))['records']
    plans=None;t=time.perf_counter()
    if mode=='compact':plans=[E.compile_plans(r['selected_spec']) for r in rows]
    setup=time.perf_counter()-t
    def family():
        t=time.perf_counter();results=[E.compact_audit(r['selected_spec'],plans[i]) if mode=='compact'
                                     else E.step_audit(r['selected_spec'],K.step) for i,r in enumerate(rows)]
        elapsed=time.perf_counter()-t
        for r,(poly,stats) in zip(rows,results):
            if B.U.encode(poly)!=r['merged_polynomial']:raise ValueError('6_1 exact output mismatch')
        return elapsed,results
    cold,result=family();times=[]
    for _ in range(5):gc.collect();elapsed,result=family();times.append(elapsed)
    rss=resource.getrusage(resource.RUSAGE_SELF).ru_maxrss
    gc.collect();tracemalloc.start();family();_,peak=tracemalloc.get_traced_memory();tracemalloc.stop()
    return {'mode':mode,'inputs':len(rows),'exact_outputs_equal':True,'setup_seconds':setup,
            'cold_seconds':cold,'times':times,'median_seconds':statistics.median(times),'rss_bytes':rss,
            'python_peak_bytes':peak,'dataset_sha256':hashlib.sha256(source.read_bytes()).hexdigest(),
            'packed_updates':sum(s['packed_updates'] for p,s in result),
            'template_updates':sum(s['template_updates'] for p,s in result)}

def main():
    ap=argparse.ArgumentParser();ap.add_argument('--mode',choices=['legacy','compact']);a=ap.parse_args()
    if a.mode:print(json.dumps(worker(a.mode)),flush=True);return
    d=HERE/('trials_'+str(time.time_ns()));d.mkdir();results=[]
    for i in range(3):
        for mode in (['legacy','compact'] if i%2==0 else ['compact','legacy']):
            print('START',i,mode,flush=True)
            p=subprocess.run([sys.executable,__file__,'--mode',mode],capture_output=True,text=True,check=True)
            r=json.loads(p.stdout);(d/f'{mode}_{i}.json').write_text(json.dumps(r,indent=2)+'\n');results.append(r)
            print('DONE',i,mode,r['median_seconds'],flush=True)
    summary={}
    for mode in ('legacy','compact'):
        rs=[r for r in results if r['mode']==mode]
        summary[mode]={'median_seconds':statistics.median(t for r in rs for t in r['times']),
                       'cold_including_setup_seconds':statistics.median(r['cold_seconds']+r['setup_seconds'] for r in rs),
                       'peak_python_bytes':statistics.median(r['python_peak_bytes'] for r in rs),
                       'rss_bytes':statistics.median(r['rss_bytes'] for r in rs),'inputs':26,
                       'exact_outputs_equal':all(r['exact_outputs_equal'] for r in rs)}
    summary['time_reduction_percent']=100*(1-summary['compact']['median_seconds']/summary['legacy']['median_seconds'])
    summary['python_memory_reduction_percent']=100*(1-summary['compact']['peak_python_bytes']/summary['legacy']['peak_python_bytes'])
    (d/'summary.json').write_text(json.dumps(summary,indent=2)+'\n');print('RESULT',d,json.dumps(summary),flush=True)
if __name__=='__main__':main()

"""Run experiments sequentially with durable independent-process receipts."""
import argparse,hashlib,json,statistics,subprocess,sys,time
from pathlib import Path
HERE=Path(__file__).resolve().parent
MODES=['baseline','compact','monomial','batched','sliced','tangle1','tangle','tangle3']

def write_new(path,value):
    raw=(json.dumps(value,sort_keys=True,indent=2)+'\n').encode()
    if path.exists():
        if path.read_bytes()!=raw:raise ValueError('immutable result conflict')
        return
    with path.open('xb') as f:f.write(raw)


def main():
    ap=argparse.ArgumentParser();ap.add_argument('--resume',type=Path);a=ap.parse_args()
    sources={p.name:hashlib.sha256(p.read_bytes()).hexdigest() for p in HERE.glob('*.py')}
    folder=a.resume or HERE/('trials_'+str(time.time_ns()));folder.mkdir(exist_ok=True)
    write_new(folder/'sources.json',sources)
    all_results=[]
    for trial in range(3):
        modes=MODES if trial%2==0 else list(reversed(MODES))
        for mode in modes:
            target=folder/f'{mode}_{trial}.json'
            if target.exists():result=json.loads(target.read_text())
            else:
                print('START',trial,mode,flush=True)
                process=subprocess.run([sys.executable,str(HERE/'measure.py'),mode,'--repetitions','5'],
                                       capture_output=True,text=True,check=True)
                result=json.loads(process.stdout);write_new(target,result)
            all_results.append(result)
            print('DONE',trial,mode,round(result['warm_median_seconds'],5),flush=True)
    summary={}
    for mode in MODES:
        rs=[r for r in all_results if r['mode']==mode]
        assert all(r['all_polynomials_equal'] and r['inputs']==20 for r in rs)
        summary[mode]={
            'warm_median_seconds':statistics.median(t for r in rs for t in r['warm_family_seconds']),
            'warm_process_medians':[r['warm_median_seconds'] for r in rs],
            'cold_plus_preparation_median_seconds':statistics.median(r['cold_family_seconds']+r['preparation_seconds'] for r in rs),
            'peak_python_allocation_bytes':statistics.median(r['family_peak_tracemalloc_bytes'] for r in rs),
            'peak_process_rss_bytes':statistics.median(r['process_peak_rss_bytes'] for r in rs),
            'packed_updates':rs[0]['packed_updates'],'template_updates':rs[0]['template_updates'],
            'all_20_exact_outputs_verified':True,
        }
    base=summary['baseline']
    for r in summary.values():
        r['warm_time_reduction_percent']=100*(1-r['warm_median_seconds']/base['warm_median_seconds'])
        r['cold_time_reduction_percent']=100*(1-r['cold_plus_preparation_median_seconds']/base['cold_plus_preparation_median_seconds'])
        r['python_allocation_reduction_percent']=100*(1-r['peak_python_allocation_bytes']/base['peak_python_allocation_bytes'])
    write_new(folder/'summary.json',summary);print('RESULTS',folder,flush=True)

if __name__=='__main__':main()

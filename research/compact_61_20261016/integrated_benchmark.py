"""Time both production representations, including immutable checkpoints."""
import argparse,gzip,json,statistics,subprocess,sys,tempfile,time
from pathlib import Path
ROOT=Path(__file__).resolve().parents[2];HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(ROOT/'twobridge'))
import prepare_packed as R
import prepare_shared as P
import packed_polynomial_burden as K
from skein_store import Store

def worker(mode):
    rows=json.loads(gzip.decompress((ROOT/'research/burden_minimum_20261015/6_1/polished.json.gz').read_bytes()))['records']
    sources=P.source_identity()
    with tempfile.TemporaryDirectory() as folder:
        store=Store(Path(folder)/'work.sqlite');start=time.perf_counter();updates=0;stored=logical=0
        for row in rows:
            poly,result=P.evaluate(row['selected_spec'],store,representation=mode,sources=sources,checkpoint_interval=20)
            if K.B.U.encode(poly)!=row['merged_polynomial']:raise ValueError('6_1 output differs')
            updates+=result['packed_updates']+result['template_updates']
            slots=store.slots(result['task'],'packed_commit')
            for slot in slots:
                m=store.get(result['task'],'packed_commit',slot)
                logical+=m['bins'];stored+=m.get('pool_bins',m['bins'])
        elapsed=time.perf_counter()-start
        size=sum(p.stat().st_size for p in Path(folder).glob('*') if p.is_file())
        start=time.perf_counter()
        for row in rows:P.evaluate(row['selected_spec'],store,representation=mode,sources=sources)
        cached=time.perf_counter()-start
    return {'mode':mode,'seconds':elapsed,'cache_hit_seconds':cached,'database_bytes':size,
            'updates':updates,'checkpoint_logical_bins':logical,'checkpoint_stored_bins':stored,
            'all_26_exact_outputs_equal':True}

def main():
    p=argparse.ArgumentParser();p.add_argument('--mode',choices=['compact','legacy']);a=p.parse_args()
    if a.mode:print(json.dumps(worker(a.mode)),flush=True);return
    directory=HERE/('integrated_'+str(time.time_ns()));directory.mkdir()
    records=[]
    for i in range(3):
        for mode in (['legacy','compact'] if i%2==0 else ['compact','legacy']):
            print('START',i,mode,flush=True)
            result=json.loads(subprocess.check_output([sys.executable,__file__,'--mode',mode],text=True))
            (directory/f'{mode}_{i}.json').write_text(json.dumps(result,indent=2)+'\n');records.append(result)
            print('DONE',i,mode,result['seconds'],flush=True)
    result={mode:{k:statistics.median(r[k] for r in records if r['mode']==mode)
                  for k in ['seconds','cache_hit_seconds','database_bytes','updates','checkpoint_logical_bins','checkpoint_stored_bins']}
            for mode in ['legacy','compact']}
    result['time_reduction_percent']=100*(1-result['compact']['seconds']/result['legacy']['seconds'])
    result['database_reduction_percent']=100*(1-result['compact']['database_bytes']/result['legacy']['database_bytes'])
    (directory/'summary.json').write_text(json.dumps(result,indent=2)+'\n');print('RESULT',directory,json.dumps(result),flush=True)
if __name__=='__main__':main()

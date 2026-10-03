"""Resume individually guarded sparse source-elimination checkpoints."""
import argparse,hashlib,json,subprocess,sys
from pathlib import Path
ROOT=Path(__file__).resolve().parents[2];OUT=ROOT/'out/holonomic_source/parallel_811'
SCRIPT=ROOT/'aj/bench/certificate_811_target_source_sparse_eliminate.py'


def main():
    ap=argparse.ArgumentParser(description=__doc__);ap.add_argument('--max-batches',type=int,default=1)
    args=ap.parse_args()
    if not 1<=args.max_batches<=15:raise ValueError('bounded1..15 batches required')
    fingerprint=hashlib.sha256(SCRIPT.read_bytes()).hexdigest()[:16]
    start=0;done=0
    while start<239:
        end=min(start+16,239);path=OUT/('actual_raw9_source_sparse_elimination_step'+str(end)+'.sobj')
        metadata=path.with_suffix('.json')
        if path.exists() and metadata.exists():
            report=json.loads(metadata.read_text())
            if report['start']!=start or report['end']!=end or report['artifact']['sha256']!=hashlib.sha256(path.read_bytes()).hexdigest():
                raise ArithmeticError('completed sparse checkpoint binding changed')
            start=end;continue
        log=OUT/('actual_raw9_source_sparse_step'+str(end)+'_'+fingerprint+'.log')
        if log.exists() or path.exists() or metadata.exists():
            raise ValueError('preserve interrupted/failed sparse checkpoint: '+str(log))
        with log.open('w') as stream:
            code=subprocess.call([sys.executable,str(ROOT/'aj/memory_guard.py'),'--cwd',str(ROOT),'--',
                '/usr/local/bin/sage','-python',str(SCRIPT),'--start',str(start),'--count',str(end-start)],
                stdout=stream,stderr=subprocess.STDOUT)
        print(json.dumps(dict(start=start,end=end,exit_code=code,log=str(log))),flush=True)
        if code:raise SystemExit(code)
        if not path.exists() or not metadata.exists():raise ArithmeticError('successful child omitted checkpoint')
        start=end;done+=1
        if done>=args.max_batches:return


if __name__=='__main__':main()

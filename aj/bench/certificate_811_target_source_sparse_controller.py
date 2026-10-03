"""Resume individually guarded sparse source-elimination checkpoints."""
import argparse,hashlib,json,subprocess,sys
from pathlib import Path
ROOT=Path(__file__).resolve().parents[2];OUT=ROOT/'out/holonomic_source/parallel_811'
SCRIPT=ROOT/'aj/bench/certificate_811_target_source_sparse_eliminate.py'


def main():
    ap=argparse.ArgumentParser(description=__doc__);ap.add_argument('--max-batches',type=int,default=1)
    ap.add_argument('--field',choices=['modular','rational'],default='modular')
    ap.add_argument('--literal-save-replay', action='store_true')
    ap.add_argument('--monic-units', action='store_true')
    ap.add_argument('--batch-size', type=int, default=16,
        help='maximum pivots per new checkpoint; completed smaller checkpoints are retained')
    args=ap.parse_args()
    if not 1<=args.max_batches<=15:raise ValueError('bounded1..15 batches required')
    if not 1<=args.batch_size<=16:raise ValueError('batch size must be1..16')
    if args.literal_save_replay and args.field != 'rational':
        raise ValueError('literal representation replay applies only to the rational source producer')
    if args.monic_units and args.field != 'rational':
        raise ValueError('monic scalar normalization applies only to the rational source producer')
    script=SCRIPT if args.field=='modular' else ROOT/'aj/bench/certificate_811_target_source_sparse_char0.py'
    prefix='actual_raw9_source_sparse_elimination_step' if args.field=='modular' else 'actual_raw9_source_sparse_char0_step'
    expected_field='GF(1000003)(N)' if args.field=='modular' else 'QQ(v,N)'
    fingerprint=hashlib.sha256(script.read_bytes()+
        repr((args.batch_size,args.literal_save_replay,args.monic_units)).encode()).hexdigest()[:16]
    checkpoints={}
    for metadata in OUT.glob(prefix+'*.json'):
        suffix=metadata.stem.removeprefix(prefix)
        if not suffix.isdigit():continue
        report=json.loads(metadata.read_text());path=metadata.with_suffix('.sobj')
        if (report['end']!=int(suffix) or report['coefficient_field']!=expected_field
                or report['artifact']['sha256']!=hashlib.sha256(path.read_bytes()).hexdigest()):
            raise ArithmeticError('completed sparse checkpoint binding changed')
        if not 0<=report['start']<report['end']<=239:
            raise ArithmeticError('invalid completed sparse checkpoint range')
        if report['start'] in checkpoints:
            raise ArithmeticError('ambiguous completed sparse checkpoint successors')
        checkpoints[report['start']]=report['end']
    start=0;done=0
    while start<239:
        if start in checkpoints:
            start=checkpoints[start];continue
        end=min(start+args.batch_size,239);path=OUT/(prefix+str(end)+'.sobj')
        metadata=path.with_suffix('.json')
        if path.exists() and metadata.exists():
            report=json.loads(metadata.read_text())
            if report['start']!=start or report['end']!=end or report['coefficient_field']!=expected_field or report['artifact']['sha256']!=hashlib.sha256(path.read_bytes()).hexdigest():
                raise ArithmeticError('completed sparse checkpoint binding changed')
            start=end;continue
        log_prefix='actual_raw9_source_sparse_step' if args.field=='modular' else 'actual_raw9_source_sparse_rational_step'
        log=OUT/(log_prefix+str(end)+'_'+fingerprint+'.log')
        if log.exists() or path.exists() or metadata.exists():
            raise ValueError('preserve interrupted/failed sparse checkpoint: '+str(log))
        with log.open('w') as stream:
            code=subprocess.call([sys.executable,str(ROOT/'aj/memory_guard.py'),'--cwd',str(ROOT),'--',
                '/usr/local/bin/sage','-python',str(script),'--start',str(start),'--count',str(end-start)] +
                (['--literal-save-replay'] if args.literal_save_replay else [])+
                (['--monic-units'] if args.monic_units else []),
                stdout=stream,stderr=subprocess.STDOUT)
        print(json.dumps(dict(start=start,end=end,field=args.field,exit_code=code,log=str(log))),flush=True)
        if code:raise SystemExit(code)
        if not path.exists() or not metadata.exists():raise ArithmeticError('successful child omitted checkpoint')
        start=end;done+=1
        if done>=args.max_batches:return


if __name__=='__main__':main()

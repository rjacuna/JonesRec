"""Resume bounded characteristic-zero source-relation row production."""
import argparse,json,subprocess,sys
from pathlib import Path
ROOT=Path(__file__).resolve().parents[2]
OUT=ROOT/'out/holonomic_source/parallel_811'


def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--max-batches',type=int,default=4)
    args=ap.parse_args()
    if not 1<=args.max_batches<=64:raise ValueError('bounded controller requires1..64 batches')
    dims={'zero':104,'frame':12,'linear':87,'constant_regular_terminal':12};completed=0
    for chart,total in dims.items():
        for start in range(1,total,4):
            count=min(4,total-start)
            stem='actual_raw9_symbolic_source_'+chart+'_'+str(start)+'_'+str(count)+'_char0'
            if (OUT/(stem+'.json')).exists():continue
            if (OUT/(stem+'.sobj')).exists():raise ValueError('orphan immutable source batch requires inspection')
            log=OUT/(stem+'_build.log')
            if log.exists():raise ValueError('preserve failed/incomplete source batch log before repairing or retrying')
            with log.open('w') as stream:
                code=subprocess.call([sys.executable,str(ROOT/'aj/memory_guard.py'),'--cwd',str(ROOT),'--',
                    '/usr/local/bin/sage','-python','aj/bench/certificate_811_target_symbolic_source_rows.py',
                    '--chart',chart,'--start',str(start),'--count',str(count)],stdout=stream,stderr=subprocess.STDOUT)
            print(json.dumps(dict(chart=chart,start=start,count=count,exit_code=code,log=str(log))),flush=True)
            if code:raise SystemExit(code)
            completed+=1
            if completed>=args.max_batches:return


if __name__=='__main__':main()

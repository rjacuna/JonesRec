"""Resume selected symbolic-color physical readouts, one guarded step each."""
import argparse,json,subprocess,sys
from pathlib import Path
ROOT=Path(__file__).resolve().parents[2];OUT=ROOT/'out/holonomic_source/parallel_811'


def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--max-steps',type=int,default=3);args=ap.parse_args()
    if not 1<=args.max_steps<=22:raise ValueError('bounded controller requires1..22 steps')
    done=0
    for step in range(1,23):
        stem='actual_raw9_physical_pullback_symbolic_N_v4'+('' if step==1 else '_offset'+str(step))
        if (OUT/(stem+'.json')).exists():continue
        if (OUT/(stem+'.sobj')).exists():raise ValueError('orphan immutable physical row requires inspection')
        log=OUT/(stem+'_build.log')
        if log.exists():raise ValueError('preserve failed/incomplete physical row log before retrying')
        with log.open('w') as stream:
            code=subprocess.call([sys.executable,str(ROOT/'aj/memory_guard.py'),'--cwd',str(ROOT),'--',
                '/usr/local/bin/sage','-python','aj/bench/certificate_811_target_parameter_pullback.py','--step',str(step)],
                stdout=stream,stderr=subprocess.STDOUT)
        print(json.dumps(dict(step=step,exit_code=code,log=str(log))),flush=True)
        if code:raise SystemExit(code)
        done+=1
        if done>=args.max_steps:return


if __name__=='__main__':main()

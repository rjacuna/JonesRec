"""Build bounded raw readouts as their guarded physical inputs land."""
import argparse,json,subprocess,sys,time
from pathlib import Path
ROOT=Path(__file__).resolve().parents[2];OUT=ROOT/'out/holonomic_source/parallel_811'


def main():
    ap=argparse.ArgumentParser(description=__doc__);ap.add_argument('--max-rows',type=int,default=2)
    ap.add_argument('--wait-seconds',type=int,default=0);args=ap.parse_args()
    if not 1<=args.max_rows<=10 or not 0<=args.wait_seconds<=1800:raise ValueError('invalid bounded controller')
    deadline=time.monotonic()+args.wait_seconds;done=0
    for i in range(10):
        stem='actual_raw9_raw_target_symbolic_N_v4_offset'+str(i)
        if (OUT/(stem+'.json')).exists():continue
        if (OUT/(stem+'.sobj')).exists():raise ValueError('orphan raw readout requires inspection')
        inputstem='actual_raw9_physical_pullback_symbolic_N_v4_offset'+str(i+13)
        while not (OUT/(inputstem+'.json')).exists():
            if time.monotonic()>=deadline:return
            time.sleep(5)
        log=OUT/(stem+'_build.log')
        if log.exists():raise ValueError('preserve failed/incomplete raw readout log before retrying')
        with log.open('w') as stream:
            code=subprocess.call([sys.executable,str(ROOT/'aj/memory_guard.py'),'--cwd',str(ROOT),'--',
                '/usr/local/bin/sage','-python','aj/bench/certificate_811_target_parameter_raw_rows.py','--offset',str(i)],
                stdout=stream,stderr=subprocess.STDOUT)
        print(json.dumps(dict(offset=i,exit_code=code,log=str(log))),flush=True)
        if code:raise SystemExit(code)
        done+=1
        if done>=args.max_rows:return


if __name__=='__main__':main()

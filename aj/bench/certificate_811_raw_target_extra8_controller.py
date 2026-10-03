"""Lightweight bounded controller; release the shared lane after every child."""
import argparse
import json
import subprocess
import sys
from pathlib import Path

ROOT=Path(__file__).resolve().parents[2]
OUT=ROOT/'out/holonomic_source/parallel_811'
MANIFEST=OUT/'actual_integrated_raw_target_extra8_n2_latest.json'


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--max-steps',type=int,default=4)
    args=parser.parse_args()
    if not 1<=args.max_steps<=4:
        raise ValueError('controller stops after at most4 atomic guarded color children')
    if not MANIFEST.exists():
        raise ValueError('profile and validate the first durable color child before the controller')
    command=[sys.executable,str(ROOT/'aj/memory_guard.py'),'--cwd',str(ROOT),'--',
             '/usr/local/bin/sage','-python',str(ROOT/'aj/bench/certificate_811_raw_target_extra8.py'),'--resume']
    for _ in range(args.max_steps):
        current=json.loads(MANIFEST.read_text())['field']['current_color']
        if current==2:
            print(json.dumps(dict(status='durable_raw16_collection_complete',manifest=str(MANIFEST))),flush=True)
            return
        log=OUT/('actual_integrated_raw_target_extra8_color_'+str(current-1)+'_guard.log')
        if log.exists():
            raise ValueError('preserve earlier guard log; inspect any failed child before retrying')
        print(json.dumps(dict(status='launch_one_guarded_color_child',old_color=current,next_color=current-1,
                              guard_log=str(log))),flush=True)
        with log.open('w') as handle:
            completed=subprocess.run(command,cwd=ROOT,stdout=handle,stderr=subprocess.STDOUT)
        if completed.returncode:
            print(json.dumps(dict(status='guarded_child_stopped',exit_code=completed.returncode,
                                  preserved_manifest=str(MANIFEST),guard_log=str(log))),flush=True)
            sys.exit(completed.returncode)
        report=json.loads(MANIFEST.read_text())
        if report['field']['current_color']!=current-1 or not report['atomic_literal_readback']:
            raise ValueError('guard child did not publish its exact next atomic color')
        print(json.dumps(dict(status='durable_guarded_color_child_complete',color=current-1,
            active_rows=report['new_active_rows'],remaining_color_steps=report['remaining_color_steps'],
            seconds=report['seconds'],artifact=report['artifact'])),flush=True)
    print(json.dumps(dict(status='orderly_stop_at_atomic_shard_boundary',manifest=str(MANIFEST))),flush=True)


if __name__=='__main__':main()

"""Bounded shared-watchdog checks for the selected original M source wrapper.

Each row pair owns a separate default-guard child and releases the shared lane.
Completed entries are read back from their durable log and status before reuse.
"""
import argparse
import hashlib
import json
import re
import subprocess
import time
from pathlib import Path

ROOT=Path(__file__).resolve().parents[2]
OUT=ROOT/'out/holonomic_source/parallel_811'
DEST=ROOT/'lean/JonesRec/Holonomic/PhysicalSecondSelectedM811'
ROWS=[2,3,6,7,8,9,10,11,12,13,14,15,18,19,22,23,26,27,28,29,30,31,32,33,34,35,38,39,40,41,42,43]


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--limit',type=int,default=16,help='number of row pairs in this invocation')
    args=ap.parse_args()
    checkpoint=OUT/'actual_physical_e0_second_selected_M_bounded_kernel_checks.json'
    data=json.loads(checkpoint.read_text()) if checkpoint.exists() else dict(schema='physical.second.selected.M.bounded.kernel.checks.v1',entries=[])
    common_pins={name:sha(DEST/(name+'.lean')) for name in ['Data','Polynomial','Guards','Bindings']}
    groups=[[f'R{r:02d}' for r in ROWS[i:i+2]] for i in range(0,len(ROWS),2)]+[['Assembly']]
    done=0
    for modules in groups:
        pins={name:sha(DEST/(name+'.lean')) for name in modules}
        previous=next((e for e in data['entries'] if e['modules']==modules and e['source_pins']==pins),None)
        if previous and previous['returncode']==0 and previous.get('common_source_pins')==common_pins:
            log=Path(previous['log']['path']);status=Path(previous['guard_status']['path'])
            if sha(log)!=previous['log']['sha256'] or sha(status)!=previous['guard_status']['sha256']:
                raise ValueError('durable kernel checkpoint readback changed')
            if json.loads(status.read_text())['state']!='finished' or 'Build completed successfully' not in log.read_text():
                raise ValueError('durable kernel checkpoint lacks terminal success')
            continue
        if done>=args.limit:break
        attempt=hashlib.sha256(json.dumps(pins,sort_keys=True).encode()).hexdigest()[:12]
        log=OUT/('actual_physical_e0_second_selected_M_'+ '_'.join(modules)+'_'+attempt+'_build.log')
        command=['python3',str(ROOT/'aj/memory_guard.py'),'--cwd',str(ROOT/'lean'),'--','lake','build']
        command+=['JonesRec.Holonomic.PhysicalSecondSelectedM811.'+name for name in modules]
        start=time.time()
        with log.open('w') as stream:
            result=subprocess.run(command,cwd=ROOT,stdout=stream,stderr=subprocess.STDOUT)
        raw=log.read_text();match=re.search(r'status (\S+)',raw)
        status=Path(match[1]) if match else None
        entry=dict(modules=modules,source_pins=pins,common_source_pins=common_pins,returncode=result.returncode,elapsed_seconds=time.time()-start,
                   log=dict(path=str(log),sha256=sha(log)),
                   guard_status=dict(path=str(status),sha256=sha(status),value=json.loads(status.read_text())) if status else None)
        data.setdefault('superseded_entries',[]).extend(e for e in data['entries'] if e['modules']==modules)
        data['entries']=[e for e in data['entries'] if e['modules']!=modules]+[entry]
        temp=checkpoint.with_suffix('.tmp');temp.write_text(json.dumps(data,indent=2)+'\n');temp.replace(checkpoint)
        print(json.dumps(dict(modules=modules,returncode=result.returncode,elapsed_seconds=entry['elapsed_seconds'],
            guard_status=entry['guard_status']['value'] if status else None)),flush=True)
        if result.returncode:raise SystemExit(result.returncode)
        if not status or entry['guard_status']['value']['state']!='finished' or 'Build completed successfully' not in raw:
            raise ValueError('kernel job did not finish with checked success')
        done+=1


if __name__=='__main__':main()

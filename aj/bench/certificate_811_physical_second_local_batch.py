"""At most four separately guarded coordinate producers and integer readers."""
import argparse
import hashlib
import json
import re
import subprocess
import sys
from pathlib import Path

ROOT=Path(__file__).resolve().parents[2]
OUT=ROOT/'out/holonomic_source/parallel_811'


def pin(path):
    raw=path.read_bytes()
    return dict(path=str(path),sha256=hashlib.sha256(raw).hexdigest(),bytes=len(raw))


def child(arguments):
    result=subprocess.run([sys.executable,str(ROOT/'aj/memory_guard.py'),'--cwd',str(ROOT),'--',*arguments],
                          cwd=ROOT,text=True,capture_output=True)
    print(result.stdout,end='',flush=True)
    print(result.stderr,end='',file=sys.stderr,flush=True)
    records=re.findall(r'memory guard:.*status ([^\n]+)',result.stdout+'\n'+result.stderr)
    status={}
    if records:
        p=Path(records[-1].strip())
        if p.exists():
            status=dict(path=str(p),**json.loads(p.read_text()))
    return result.returncode,status


def main():
    ap=argparse.ArgumentParser(description=__doc__);ap.add_argument('--coordinates',required=True)
    args=ap.parse_args();columns=[int(x) for x in args.coordinates.split(',')]
    if not 1<=len(columns)<=4 or len(set(columns))!=len(columns) or any(not 0<=c<44 for c in columns):
        raise ValueError('one bounded batch must contain one to four distinct coordinates')
    completed=[]
    for col in columns:
        output=OUT/f'actual_physical_e0_second_local_coordinate{col:02d}.json'
        producer_status=None
        if not output.exists():
            rc,producer_status=child(['/usr/local/bin/sage','-python',
                str(ROOT/'aj/bench/certificate_811_physical_second_local_coordinate.py'),'--coordinate',str(col)])
            if rc:
                raise SystemExit(rc)
        # Existing output is not called durable until its independent source,
        # circuit, signed products and final numerator sum have replayed.
        rc,reader_status=child([sys.executable,str(ROOT/'aj/bench/certificate_811_physical_second_local_readback.py'),
                               '--coordinate',str(col)])
        if rc:
            raise SystemExit(rc)
        readback=output.with_name(output.stem+'_independent_readback.json')
        record=dict(coordinate=col,certificate=pin(output),independent_readback=pin(readback),
                    producer_guard=producer_status,reader_guard=reader_status,readback_verified=True)
        record_path=OUT/f'actual_physical_e0_second_local_coordinate{col:02d}_guard_record.json'
        if record_path.exists():
            old=json.loads(record_path.read_text())
            if old['certificate']!=record['certificate'] or old['independent_readback']!=record['independent_readback']:
                raise ValueError('completed coordinate guard/source pin changed')
        else:
            record_path.write_text(json.dumps(record,indent=2)+'\n')
        completed.append(record)
        print(json.dumps(dict(stage='durable_generic_coordinate',coordinate=col,
            producer_peak=(producer_status or {}).get('peak_footprint_bytes'),reader_peak=reader_status.get('peak_footprint_bytes'))),flush=True)
    print(json.dumps(dict(completed_coordinates=columns,all_atomic_certificates_and_independent_readbacks=True,
                          guard_released_between_every_child=True,ann_all_proved=False)),flush=True)


if __name__=='__main__':
    main()

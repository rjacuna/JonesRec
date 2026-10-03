"""Run source inventory, projection selection and closure probes as inputs land.

Every computational child uses the shared repository watchdog. Existing
failure logs are preserved rather than retried by this controller.
"""
import argparse,json,subprocess,sys,time
from pathlib import Path
ROOT=Path(__file__).resolve().parents[2];OUT=ROOT/'out/holonomic_source/parallel_811'
DIMS={'zero':104,'frame':12,'linear':87,'constant_regular_terminal':12}


def source_ready():
    for kind,count in DIMS.items():
        covered=set()
        for p in OUT.glob('actual_raw9_symbolic_source_'+kind+'_*_char0.json'):
            d=json.loads(p.read_text());covered.update(range(d['start'],d['start']+d['count']))
        if covered!=set(range(count)):return False
    return True


def main():
    ap=argparse.ArgumentParser(description=__doc__);ap.add_argument('--wait-seconds',type=int,default=0)
    args=ap.parse_args()
    if not 0<=args.wait_seconds<=1800:raise ValueError('bounded input wait requires0..1800 seconds')
    deadline=time.monotonic()+args.wait_seconds
    stages=[('source_denominators','certificate_811_target_source_denominators.py','actual_raw9_complete_source_denominator_inventory.json',False),
            ('source_basis','certificate_811_target_symbolic_source_basis.py','actual_raw9_symbolic_source_projection_minor_char0.json',False),
            ('fresh_color_probe','certificate_811_target_symbolic_closure_probe.py','actual_raw9_fresh_color_closure_probe_16_17_19.json',True)]
    for name,script,result,needs_physical in stages:
        if (OUT/result).exists():continue
        while not source_ready() or (needs_physical and not (OUT/'actual_raw9_physical_pullback_symbolic_N_v4_offset22.json').exists()):
            if time.monotonic()>=deadline:return
            time.sleep(5)
        log=OUT/('actual_raw9_'+name+'_stage_build.log')
        if log.exists():raise ValueError('preserve incomplete or failed stage log: '+str(log))
        with log.open('w') as stream:
            code=subprocess.call([sys.executable,str(ROOT/'aj/memory_guard.py'),'--cwd',str(ROOT),'--',
                '/usr/local/bin/sage','-python','aj/bench/'+script],stdout=stream,stderr=subprocess.STDOUT)
        print(json.dumps(dict(stage=name,exit_code=code,log=str(log))),flush=True)
        if code:raise SystemExit(code)


if __name__=='__main__':main()

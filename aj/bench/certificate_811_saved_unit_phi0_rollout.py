"""Fair serial coordinator: each small kernel batch releases the shared guard."""
import argparse,subprocess,time
from pathlib import Path
ROOT=Path(__file__).resolve().parents[2]
def main():
    ap=argparse.ArgumentParser();ap.add_argument('--manifest',type=Path);ap.add_argument('--checks',type=Path);args=ap.parse_args()
    if bool(args.manifest)!=bool(args.checks):raise ValueError('manifest and checks required together')
    out=(args.checks or ROOT/'out/holonomic_source/parallel_811/saved_unit_phi0_all_checks').resolve();out.mkdir(exist_ok=True)
    while not (out/'complete.json').exists():
        count=len(list(out.glob('[0-9][0-9][0-9].json')));log=out/f'coordinator_from_{count:03d}.log'
        if log.exists():raise FileExistsError('preserve interrupted coordinator batch')
        cmd=['python3',str(ROOT/'aj/memory_guard.py'),'--cwd',str(ROOT),'--','python3',str(ROOT/'aj/bench/certificate_811_saved_unit_phi0_all_check.py'),'--limit','12']
        if args.manifest:cmd+=['--manifest',str(args.manifest.resolve()),'--checks',str(out)]
        with log.open('x') as f:code=subprocess.run(cmd,stdout=f,stderr=subprocess.STDOUT).returncode
        if code:raise SystemExit(code)
        print('Completed receipts',len(list(out.glob('[0-9][0-9][0-9].json'))),flush=True)
        time.sleep(0.5)
    print('All modules complete',flush=True)
if __name__=='__main__':main()

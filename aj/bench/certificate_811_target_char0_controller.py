"""Bounded guarded continuation after an observed char0 initialization job.

This coordinator waits on an exact live PID/start/command identity. It never
repeats a failed or interrupted step, and cannot infer completion from a lock.
"""
import argparse
import json
import subprocess
import sys
import time
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
OUT = ROOT / 'out/holonomic_source/parallel_811'
sys.path[:0] = [str(ROOT / 'aj/bench')]
from certificate_811_target_source_sparse_finish import process_identity, artifact_hash


def receipt_checked(path, expected_offset=None):
    data = json.loads(path.read_text())
    if data['coefficient_field'] != 'QQ(v,N)' or data['ann_all_proved']:
        raise ArithmeticError('unexpected characteristic-zero receipt claim')
    if expected_offset is not None and data['physical_offset'] != expected_offset:
        raise ArithmeticError('wrong physical offset in receipt')
    for item in [data['artifact'], *data['inputs']]:
        artifact = Path(item['path'])
        if artifact_hash(artifact) != item['sha256'] or artifact.stat().st_size != item['bytes']:
            raise ArithmeticError('changed receipt input: '+str(artifact))
    return data


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--wait-for-pid', type=int)
    ap.add_argument('--max-steps', type=int, default=2)
    ap.add_argument('--flat-gcd', action='store_true', help='use the opt-in flattened coefficient gcd backend')
    ap.add_argument('--flat-matrix-action', action='store_true',
        help='use flattened row arithmetic with monic scalar-unit normalization')
    args = ap.parse_args()
    if not 1 <= args.max_steps <= 22:
        raise ValueError('bounded step count must be 1..22')
    if args.wait_for_pid:
        identity = process_identity(args.wait_for_pid)
        if identity is None or 'certificate_811_target_char0_pullback.py --initialize' not in identity:
            raise ValueError('initialization process is not live with the expected command')
        print(json.dumps(dict(stage='waiting_for_observed_char0_initializer',
            pid=args.wait_for_pid, identity=identity)), flush=True)
        while process_identity(args.wait_for_pid) == identity:
            time.sleep(5)
    cache_receipt = OUT / 'actual_raw9_parameter_fiber_char0_v_N.json'
    if not cache_receipt.exists():
        raise ArithmeticError('initializer stopped without a receipt; preserve log and do not restart')
    receipt_checked(cache_receipt)
    script = ROOT / 'aj/bench/certificate_811_target_char0_pullback.py'
    fingerprint = artifact_hash(script)[:16]
    completed = 0
    for step in range(1, 23):
        stem = 'actual_raw9_physical_pullback_char0_offset'+str(step)
        artifact = OUT / (stem+'.sobj')
        receipt = artifact.with_suffix('.json')
        if receipt.exists():
            receipt_checked(receipt, step)
            continue
        if artifact.exists():
            raise ValueError('preserve orphan char0 readout: '+str(artifact))
        # No retry under another script fingerprint after a failed attempt.
        previous_logs = list(OUT.glob(stem+'_build_*.log'))
        if previous_logs:
            raise ValueError('preserve previous readout attempt: '+str(previous_logs[0]))
        log = OUT / (stem+'_build_'+fingerprint+'.log')
        with log.open('x') as stream:
            code = subprocess.call([sys.executable, str(ROOT/'aj/memory_guard.py'),
                '--cwd', str(ROOT), '--', '/usr/local/bin/sage', '-python',
                str(script), '--step', str(step)] + (['--flat-gcd'] if args.flat_gcd else [])+
                (['--flat-matrix-action'] if args.flat_matrix_action else []),
                stdout=stream, stderr=subprocess.STDOUT)
        print(json.dumps(dict(step=step, exit_code=code, log=str(log))), flush=True)
        if code:
            raise SystemExit(code)
        if not receipt.exists():
            raise ArithmeticError('successful char0 readout omitted receipt')
        receipt_checked(receipt, step)
        completed += 1
        if completed >= args.max_steps:
            return


if __name__ == '__main__':
    main()

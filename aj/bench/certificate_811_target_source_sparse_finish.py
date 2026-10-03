"""Run the guarded target solves after a specific live elimination controller.

This lightweight coordinator never repeats failed jobs. Its optional wait is
bound to the observed controller PID, start time and command, not a lock or a
stale output file. Every Sage child uses the repository's shared memory lane.
"""
import argparse
import hashlib
import json
import subprocess
import sys
import time
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
OUT = ROOT / 'out/holonomic_source/parallel_811'


def process_identity(pid):
    result = subprocess.run(['ps', '-p', str(pid), '-o', 'lstart=', '-o', 'command='],
        text=True, capture_output=True, check=False)
    if result.returncode:
        return None
    return result.stdout.strip() or None


def artifact_hash(path):
    with path.open('rb') as stream:
        return hashlib.file_digest(stream, 'sha256').hexdigest()


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--wait-for-pid', type=int)
    args = ap.parse_args()
    if args.wait_for_pid:
        identity = process_identity(args.wait_for_pid)
        if identity is None or 'certificate_811_target_source_sparse_controller.py' not in identity:
            raise ValueError('specified elimination controller is not live')
        print(json.dumps(dict(stage='waiting_for_observed_controller', pid=args.wait_for_pid,
            identity=identity)), flush=True)
        while process_identity(args.wait_for_pid) == identity:
            time.sleep(5)
    final_step = OUT / 'actual_raw9_source_sparse_elimination_step239.sobj'
    final_report = final_step.with_suffix('.json')
    if not final_step.exists() or not final_report.exists():
        raise ArithmeticError('elimination controller stopped without its final checkpoint; do not restart')
    report = json.loads(final_report.read_text())
    if report['end'] != 239 or report['artifact']['sha256'] != artifact_hash(final_step):
        raise ArithmeticError('final elimination checkpoint binding is invalid')
    tasks = [
        ('solve' + str(i), 'certificate_811_target_source_sparse_solve.py', ['--offset', str(i)],
         'actual_raw9_source_sparse_solved_offset' + str(i) + '.json') for i in [7, 8, 9]
    ] + [
        ('closure', 'certificate_811_target_source_sparse_closure.py', [],
         'actual_raw9_source_sparse_target_closure.json'),
        ('readback', 'certificate_811_target_source_sparse_readback.py', [],
         'actual_raw9_source_sparse_target_closure_readback.json'),
    ]
    for stage, script_name, arguments, receipt_name in tasks:
        script = ROOT / 'aj/bench' / script_name
        receipt = OUT / receipt_name
        fingerprint = artifact_hash(script)[:16]
        log = OUT / ('actual_raw9_sparse_finish_' + stage + '_' + fingerprint + '.log')
        if receipt.exists():
            data = json.loads(receipt.read_text())
            if 'artifact' in data:
                artifact = Path(data['artifact']['path'])
                if artifact_hash(artifact) != data['artifact']['sha256']:
                    raise ArithmeticError('completed stage artifact changed')
            for item in data['inputs']:
                if artifact_hash(Path(item['path'])) != item['sha256']:
                    raise ArithmeticError('completed stage input changed')
            print(json.dumps(dict(stage=stage, completed_receipt_verified=True)), flush=True)
            continue
        if log.exists():
            raise ValueError('preserve interrupted/failed job: ' + str(log))
        with log.open('w') as stream:
            code = subprocess.call([sys.executable, str(ROOT / 'aj/memory_guard.py'),
                '--cwd', str(ROOT), '--', '/usr/local/bin/sage', '-python', str(script)] + arguments,
                stdout=stream, stderr=subprocess.STDOUT)
        print(json.dumps(dict(stage=stage, exit_code=code, log=str(log))), flush=True)
        if code:
            raise SystemExit(code)
        if not receipt.exists():
            raise ArithmeticError('successful child omitted its receipt')


if __name__ == '__main__':
    main()

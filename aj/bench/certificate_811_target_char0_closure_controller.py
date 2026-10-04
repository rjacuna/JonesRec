"""Produce and replay the exact target closure after the required W1..W22.

This lightweight coordinator owns no memory lane. Each exact Sage stage is
separately guarded and stops on failure; completed or failed outputs are never
overwritten. A coefficient closure does not certify its source semantics.
"""
import argparse
import json
import subprocess
import sys
import time
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
OUT = ROOT / 'out/holonomic_source/parallel_811'
sys.path.insert(0, str(ROOT / 'aj/bench'))
from certificate_811_target_char0_controller import completed_readout, require_actual_w2_semantics
from certificate_811_target_source_sparse_finish import process_identity, artifact_hash


def checked_report(path):
    data = json.loads(path.read_text())
    if data.get('coefficient_field') != 'QQ(v,N)':
        raise ArithmeticError('wrong closure coefficient field: '+str(path))
    if data.get('ann_all_proved') or data.get('lean_ann_proved'):
        raise ArithmeticError('coefficient producer must not claim Lean annihilation')
    for item in ([data['artifact']] if 'artifact' in data else []) + data['inputs']:
        p = Path(item['path'])
        if artifact_hash(p) != item['sha256'] or p.stat().st_size != item['bytes']:
            raise ArithmeticError('changed coefficient certificate input: '+str(p))
    return data


def stages():
    for i in range(10):
        yield ('raw'+str(i), 'certificate_811_target_char0_raw_rows.py',
               ['--offset', str(i)], 'actual_raw9_raw_target_char0_offset'+str(i)+'.json')
    for i in [7, 8, 9]:
        yield ('projection'+str(i), 'certificate_811_target_char0_projection.py',
               ['--offset', str(i)], 'actual_raw9_source_projected_target_char0_offset'+str(i)+'.json')
    for i in [7, 8, 9]:
        yield ('solve'+str(i), 'certificate_811_target_char0_source_finish.py',
               ['--solve', str(i)], 'actual_raw9_source_sparse_solved_char0_offset'+str(i)+'.json')
    yield ('closure', 'certificate_811_target_char0_source_finish.py', ['--closure'],
           'actual_raw9_source_sparse_target_closure_char0.json')
    yield ('readback', 'certificate_811_target_char0_source_finish.py', ['--readback'],
           'actual_raw9_source_sparse_target_closure_char0_readback.json')


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--wait-for-readout-controller-pid', type=int)
    args = parser.parse_args()
    require_actual_w2_semantics()
    if args.wait_for_readout_controller_pid:
        pid = args.wait_for_readout_controller_pid
        identity = process_identity(pid)
        if identity is None or 'certificate_811_target_char0_controller.py ' not in identity:
            raise ValueError('specified readout controller is not live')
        print(json.dumps(dict(stage='waiting_for_observed_exact_readout_chain',
            pid=pid, identity=identity)), flush=True)
        while process_identity(pid) == identity:
            time.sleep(5)
    if not all(completed_readout(i) for i in range(1, 23)):
        raise ArithmeticError('exact readout chain is incomplete; do not restart it')
    for stage, script_name, arguments, report_name in stages():
        report_path = OUT / report_name
        if report_path.exists():
            checked_report(report_path)
            print(json.dumps(dict(stage=stage, completed_receipt_verified=True)), flush=True)
            continue
        if report_path.with_suffix('.sobj').exists():
            raise ValueError('preserve orphan coefficient artifact: '+str(report_path))
        previous = list(OUT.glob('actual_raw9_char0_finish_'+stage+'_*.log'))
        if previous:
            raise ValueError('preserve previous failed/interrupted stage: '+str(previous[0]))
        script = ROOT / 'aj/bench' / script_name
        log = OUT / ('actual_raw9_char0_finish_'+stage+'_'+artifact_hash(script)[:16]+'.log')
        with log.open('x') as stream:
            code = subprocess.call([sys.executable, str(ROOT / 'aj/memory_guard.py'),
                '--cwd', str(ROOT), '--', '/usr/local/bin/sage', '-python',
                str(script), *arguments], stdout=stream, stderr=subprocess.STDOUT)
        print(json.dumps(dict(stage=stage, exit_code=code, log=str(log))), flush=True)
        if code:
            raise SystemExit(code)
        if not report_path.exists():
            raise ArithmeticError('successful coefficient stage omitted its receipt')
        checked_report(report_path)
    final = checked_report(OUT / 'actual_raw9_source_sparse_target_closure_char0_readback.json')
    if (not final['characteristic_zero'] or not final['original_raw_target_replayed']
            or final['coordinates_checked'] != 1319):
        raise ArithmeticError('exact original target closure replay is incomplete')
    print(json.dumps(dict(stage='exact_char0_original_closure_replayed',
        coordinates=1319, source_semantics_proved=False, lean_ann_proved=False)), flush=True)


if __name__ == '__main__':
    main()

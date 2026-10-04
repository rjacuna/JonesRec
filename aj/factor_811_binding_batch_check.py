"""Check six bounded modules serially under one shared memory guard admission.

Only the internal worker invokes Lean. The public controller launches that
worker through memory_guard.py, retaining per-module immutable receipts. A
stopped batch preserves every already completed module and failed row log.
"""
import argparse
import json
import os
from pathlib import Path
import subprocess
import sys
from factor_811_sparse_split_check import ROOT, sha, audit


def scope(entry, manifest):
    return dict(format='actual-two-step-binding/1', kernel_checked=True,
        module=entry['module'], source_sha256=sha(Path(entry['path'])),
        manifest_sha256=sha(manifest), audited_theorems=entry['audited_theorems'],
        semantic_division=entry['semantic_division'], sysfacts='not_certified',
        minimality='not_certified')


def paths(entry, output):
    label = entry['module'].split('.')[-1]
    return (ROOT/'lean/.lake/build/lib/lean'/Path(*entry['module'].split('.')).with_suffix('.olean'),
            output/(label+'.checked.json'), output/(label+'.lean.log'))


def reuse(entry, manifest, output):
    source = Path(entry['path'])
    if sha(source) != entry['source_sha256']:
        raise ValueError('changed prepared source: '+str(source))
    olean, receipt, log = paths(entry, output)
    if not receipt.exists():
        if log.exists():
            raise FileExistsError('preserve failed/incomplete module log: '+str(log))
        return False
    saved = json.loads(receipt.read_text())
    if any(saved.get(k) != v for k, v in scope(entry, manifest).items()) or saved['olean_sha256'] != sha(olean):
        raise ValueError('stale receipt: '+str(receipt))
    for theorem in entry['audited_theorems']:
        audit(log.read_text(), theorem)
    return True


def worker(manifest, output, indices):
    parent = subprocess.check_output(['ps', '-p', str(os.getppid()), '-o', 'command='], text=True)
    if str(ROOT/'aj/memory_guard.py') not in parent or '--cwd' not in parent or '_guardian' in parent:
        raise RuntimeError('internal worker must be launched by the repository memory guard')
    data = json.loads(manifest.read_text())
    for index in indices:
        entry = data['modules'][index]
        if reuse(entry, manifest, output):
            continue
        olean, receipt, log = paths(entry, output)
        olean.parent.mkdir(parents=True, exist_ok=True)
        with log.open('w') as stream:
            result = subprocess.run(['lake', 'env', 'lean', '-s', '65536', '-o',
                str(olean), entry['path']], cwd=ROOT/'lean', stdout=stream,
                stderr=subprocess.STDOUT)
        if result.returncode:
            raise RuntimeError('sequential kernel check failed: '+str(log))
        axioms = {t: audit(log.read_text(), t) for t in entry['audited_theorems']}
        receipt.write_text(json.dumps(dict(**scope(entry, manifest),
            olean_sha256=sha(olean), axioms=axioms), indent=2)+'\n')
        print(json.dumps(dict(module=entry['module'], kernel_checked=True,
            semantic_division=entry['semantic_division'])), flush=True)


def check(manifest, output, batch_size):
    data = json.loads(manifest.read_text())
    if data['format'] != 'actual-two-step-binding-pilot/1' or data['kernel_checked'] is not False:
        raise ValueError('expected untrusted binding manifest')
    if not 1 <= batch_size <= 6:
        raise ValueError('bounded batch size must be between1 and6')
    output.mkdir(parents=True, exist_ok=True)
    remaining = [i for i, e in enumerate(data['modules']) if not reuse(e, manifest, output)]
    for start in range(0, len(remaining), batch_size):
        indices = remaining[start:start+batch_size]
        log = output/('guard_batch_'+str(indices[0])+'_'+str(indices[-1])+'.log')
        if log.exists():
            raise FileExistsError('preserve failed/incomplete batch log: '+str(log))
        command = [sys.executable, str(ROOT/'aj/memory_guard.py'), '--cwd', str(ROOT),
            '--', sys.executable, str(Path(__file__).resolve()), '--manifest', str(manifest.resolve()),
            '--output-dir', str(output.resolve()), '--inside-guard',
            '--indices', ','.join(map(str, indices))]
        with log.open('w') as stream:
            result = subprocess.run(command, stdout=stream, stderr=subprocess.STDOUT)
        if result.returncode:
            raise RuntimeError('guarded batch stopped with exit%d: %s' % (result.returncode, log))
        for i in indices:
            assert reuse(data['modules'][i], manifest, output)
        print(json.dumps(dict(checked_indices=indices, kernel_checked=True)), flush=True)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--manifest', type=Path, required=True)
    parser.add_argument('--output-dir', type=Path, required=True)
    parser.add_argument('--batch-size', type=int, default=6)
    parser.add_argument('--inside-guard', action='store_true', help=argparse.SUPPRESS)
    parser.add_argument('--indices', help=argparse.SUPPRESS)
    args = parser.parse_args()
    if args.inside_guard:
        worker(args.manifest, args.output_dir, list(map(int, args.indices.split(','))))
    else:
        check(args.manifest, args.output_dir, args.batch_size)

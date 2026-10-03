"""Check split sample obligations serially through the shared watchdog.

Stops on every failure, including exit86. Existing logs/receipts are never
overwritten, and no failed chunk is silently retried.
"""
import argparse
import json
from pathlib import Path
import re
import subprocess
import sys

from plat_table_certificate_check import digest


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('manifest', type=Path)
    parser.add_argument('receipts', type=Path)
    args = parser.parse_args()
    root = Path(__file__).resolve().parents[2]
    manifest = json.loads(args.manifest.read_text())
    args.receipts.mkdir(parents=True, exist_ok=False)
    manifest_hash = digest(args.manifest)
    for record in manifest['records']:
        source = root / record['source']
        name = source.stem
        receipt = args.receipts / f'{name}.checked.json'
        log = args.receipts / f'{name}.checked.log'
        module = record['module']
        olean = root / 'lean/.lake/build/lib/lean' / (module.replace('.', '/') + '.olean')
        olean.parent.mkdir(parents=True, exist_ok=True)
        before = digest(source)
        with log.open('x') as stream:
            result = subprocess.run([sys.executable, str(root / 'aj/memory_guard.py'),
                '--cwd', str(root / 'lean'), '--', 'lake', 'env', 'lean',
                '-o', str(olean), str(source)], stdout=stream, stderr=subprocess.STDOUT)
        if result.returncode:
            print(json.dumps(dict(module=module, exit_code=result.returncode,
                                  status='gate_failed', log=str(log))), flush=True)
            raise SystemExit(result.returncode)
        text = log.read_text()
        if digest(source) != before or digest(args.manifest) != manifest_hash:
            raise ValueError('source or manifest changed during gate')
        if 'error:' in text or 'sorryAx' in text:
            raise ValueError('unclean kernel log')
        for theorem in record['audited_theorems']:
            matches = re.findall(r"'" + re.escape(theorem) +
                                 r"' depends on axioms: \[([^]]*)\]", text, re.S)
            if not matches or any({a.strip() for a in m.split(',') if a.strip()} -
                                  {'propext', 'Classical.choice', 'Quot.sound'} for m in matches):
                raise ValueError('missing standard-only concrete audit')
        receipt.write_text(json.dumps(dict(status='split_sample_chunk_kernel_checked',
            module=module, source_sha256=before, manifest_sha256=manifest_hash,
            olean_sha256=digest(olean), log_sha256=digest(log),
            audited_theorems=record['audited_theorems'], standard_axioms_only=True,
            ann_all_proved=False), indent=2) + '\n')
        print(json.dumps(dict(module=module, status='kernel_checked')), flush=True)


if __name__ == '__main__':
    main()

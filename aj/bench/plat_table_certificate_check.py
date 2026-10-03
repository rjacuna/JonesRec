"""Serial guarded kernel gates for immutable exported p811 sample tables.

Stops on any failure, including watchdog exit 86. A receipt records only
the concrete color theorem, never an annihilation or minimality claim.
"""
import argparse
import hashlib
import json
import re
from pathlib import Path
import subprocess
import sys


def digest(path):
    with path.open('rb') as stream:
        return hashlib.file_digest(stream, 'sha256').hexdigest()


def audit_kernel_log(text, color):
    """Accept Lean's line wrapping while rejecting nonstandard axioms."""
    name = f'JonesRec.Ore.Check.K811.Jones113.Color{color}Table.engine_color{color}'
    matches = re.findall(r"'" + re.escape(name) +
                         r"' depends on axioms: \[([^]]*)\]", text, re.S)
    allowed = {'propext', 'Classical.choice', 'Quot.sound'}
    if (not matches or 'sorryAx' in text or 'error:' in text or
            'Build completed successfully' not in text or
            any({a.strip() for a in match.split(',') if a.strip()} != allowed
                for match in matches)):
        raise ValueError('missing concrete standard-only kernel audit')


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--colors', type=int, nargs='+', required=True)
    parser.add_argument('--root', type=Path, default=Path(__file__).resolve().parents[2])
    args = parser.parse_args()
    root = args.root.resolve()
    if len(set(args.colors)) != len(args.colors) or any(not 0 <= n <= 12 for n in args.colors):
        raise ValueError('expected distinct colors in 0..12')
    for n in args.colors:
        module = f'JonesRec.Ore.Check.K811.Jones113Color{n}Table'
        data = root / 'out/mincert' / f'8_11_jones113_color{n}_table_proposal.json'
        source = root / 'lean' / (module.replace('.', '/') + '.lean')
        olean = root / 'lean/.lake/build/lib/lean' / (module.replace('.', '/') + '.olean')
        receipt = root / 'out/mincert' / f'811_color{n}_table_serial_kernel_checkpoint.json'
        log = receipt.with_suffix('.checked.log')
        if receipt.exists() or log.exists():
            raise ValueError('preserve existing gate evidence; select only new colors')
        before = dict(source_sha256=digest(source), proposal_sha256=digest(data))
        with log.open('x') as stream:
            result = subprocess.run([sys.executable, str(root / 'aj/memory_guard.py'),
                                     '--cwd', str(root / 'lean'), '--', 'lake', 'build', module],
                                    stdout=stream, stderr=subprocess.STDOUT)
        if result.returncode:
            print(json.dumps(dict(color=n, status='gate_failed', exit_code=result.returncode,
                                  log=str(log))), flush=True)
            raise SystemExit(result.returncode)
        text = log.read_text()
        if before != dict(source_sha256=digest(source), proposal_sha256=digest(data)):
            raise ValueError('source or proposal changed during gate')
        audit_kernel_log(text, n)
        proposal = json.loads(data.read_text())
        record = dict(status='actual_color_kernel_checked', color=n, prime=113, A=12,
                      normalized=proposal['normalized'], module=module, **before,
                      olean_sha256=digest(olean), log_sha256=digest(log),
                      standard_axioms_only=True, ann_all_proved=False)
        with receipt.open('x') as stream:
            json.dump(record, stream, indent=2)
            stream.write('\n')
        print(json.dumps(dict(color=n, status=record['status'],
                              normalized=record['normalized'])), flush=True)


if __name__ == '__main__':
    main()

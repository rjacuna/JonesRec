#!/usr/bin/env python3
"""Record passed column-scoped arithmetic leaves without overwriting receipts.

This writer does not run Lean. It binds existing successful guard logs, current
sources and compiled outputs; caller must supply the exact successful log suffix.
"""
import argparse
import hashlib
import json
import re
from pathlib import Path


def pin(path):
    return {'path': str(path), 'sha256': hashlib.sha256(path.read_bytes()).hexdigest()}


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--column', type=int, required=True)
    ap.add_argument('--denominators', type=int, required=True)
    ap.add_argument('--log-suffix', required=True)
    args = ap.parse_args()
    root = Path(__file__).resolve().parents[2]
    out = root / 'out/holonomic_source/parallel_811' / f'actual_residue1_C{args.column}_packed_leaves_kernel_gate.json'
    if out.exists():
        raise SystemExit(f'Refusing to overwrite existing receipt: {out}')
    modules = []
    for leaf in [f'Denominator{i}' for i in range(args.denominators)] + ['Numerator']:
        rel = f'JonesRec/Holonomic/ThirdSourceCanonicalCoefficient811/CommonDenominatorR1C{args.column}/{leaf}'
        log = Path(f'/tmp/811_residue1_c{args.column}_{leaf}_{args.log_suffix}.log')
        text = log.read_text()
        if 'sorryAx' in text or 'error:' in text or 'depends on axioms:' not in text:
            raise SystemExit(f'No successful standard-axiom guarded log: {log}')
        expected = 'JonesRec.Holonomic.ThirdSourceCanonicalCoefficient811.' + f'CommonDenominatorR1C{args.column}.{leaf}.checked'
        reports = re.findall(r"'([^']+)' depends on axioms:\s*\[([^]]*)\]", text)
        allowed = {'propext', 'Classical.choice', 'Quot.sound'}
        if not any(name == expected for name, _ in reports):
            raise SystemExit(f'Missing expected theorem audit {expected}: {log}')
        for name, axioms in reports:
            actual = {a.strip() for a in axioms.split(',') if a.strip()}
            if not actual <= allowed:
                raise SystemExit(f'Unexpected axioms for {name}: {actual - allowed}')
        modules.append({'source': pin(root / f'lean/{rel}.lean'),
                        'olean': pin(root / f'lean/.lake/build/lib/lean/{rel}.olean'),
                        'log': pin(log), 'standard_axioms_only': True})
    data = {'modules': modules, 'actual_source_binding_complete': False, 'ann_all_proved': False}
    with out.open('x') as target:
        target.write(json.dumps(data, indent=2) + '\n')
    print(out)


if __name__ == '__main__':
    main()

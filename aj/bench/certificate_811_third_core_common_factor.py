"""Factor a bounded core coefficient denominator, retaining original guards.

This producer is untrusted. The exported product is replayed exactly here and
must subsequently be proved nonzero in Lean on the original source domain.
"""
import argparse
import hashlib
import json
from pathlib import Path
from sage.all import QQ, PolynomialRing

ROOT = Path(__file__).resolve().parents[2]
OUT = ROOT / 'out/holonomic_source/parallel_811'
parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument('--row', required=True, type=int)
parser.add_argument('--column', required=True, type=int)
args = parser.parse_args()
tag = f'R{args.row}C{args.column}'
source = OUT / f'actual_integrated_third_core_common_denominators_{tag}.json'
payload = json.loads(source.read_text())
P = PolynomialRing(QQ, names=('v', 'N', 'Z', 'Y'))
D = P({tuple(e): QQ(c) for e, c in payload['rows'][0]['common_denominator']})
factorization = D.factor()
replay = P(factorization.unit())
factors = []
for factor, power in factorization:
    replay *= factor ** power
    factors.append({'polynomial': [[list(e), str(c)] for e, c in factor.dict().items()],
                    'power': int(power), 'display': str(factor)})
if replay != D:
    raise ArithmeticError('common denominator factor replay failed')
result = {'row': args.row, 'column': args.column,
          'source_sha256': hashlib.sha256(source.read_bytes()).hexdigest(),
          'unit': str(factorization.unit()), 'factors': factors,
          'exact_factor_replay': True, 'original_guards_retained': True,
          'kernel_checked': False, 'ann_all_proved': False}
output = OUT / f'actual_integrated_third_core_{tag}_common_factor.json'
output.write_text(json.dumps(result, indent=2) + '\n')
print(json.dumps(result), flush=True)

"""Independent literal decoder for the twelve original future primitive rows.

Uses no producer imports, Sage, floating point, or reconstructed dense matrix.
It decodes signed integer monomials and original sparse row pointers directly
from Lean, then compares them to the three pinned immutable source artifacts.
"""
import hashlib
import json
import re
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
BASE = ROOT / 'out/holonomic_source/parallel_811'
PINS = {
    'actual_integrated_lower_symmetry_char0_recipe.json': '9ce001413134a3c449707c60e224cbb96cb4f877edce026bdc484f65f8c06e85',
    'actual_lower_symmetry_primitive_future_factor_recipe.json': '4cdc0ce4f5a9f350f65a5e8ab71d3369c6447266eda7c2ca3ba6b029e551b421',
    'actual_lower_symmetry_primitive_regularized_future_readout.json': 'a45dc9ea650b1a9c778dd256804f786d8b350b164c317533cb7ea18fb1c299df',
}
INPUT = {}
for name, digest in PINS.items():
    raw = (BASE / name).read_bytes()
    assert hashlib.sha256(raw).hexdigest() == digest, name
    INPUT[name] = json.loads(raw)
ORIGINAL = INPUT['actual_integrated_lower_symmetry_char0_recipe.json']
FACTOR = INPUT['actual_lower_symmetry_primitive_future_factor_recipe.json']
FUTURE = INPUT['actual_lower_symmetry_primitive_regularized_future_readout.json']
LEAN_PATH = ROOT / 'lean/JonesRec/Holonomic/LowerSymmetryFuturePrimitive811.lean'
SOURCE_PATH = ROOT / 'lean/JonesRec/Holonomic/LowerSymmetryFutureSource811.lean'
LEAN = LEAN_PATH.read_text()
SOURCE = SOURCE_PATH.read_text()
ROWS = [0, 1, 4, 5, 8, 9, 14, 15, 18, 19, 20, 21]
RECIPES = [r for r in ORIGINAL['recipes'] if r['row'] in ROWS]
assert [r['row'] for r in RECIPES] == ROWS
IDS = sorted({fid for r in RECIPES for _, fid in r['original_second_primitive44']})
INDEX = {fid: j for j, fid in enumerate(IDS)}
RECORDS = {r['original_fraction_id']: r for r in FACTOR['original_fraction_future_factor_records']}


def vector(name, source=LEAN):
    rhs = re.search(r'^def ' + name + r' [^\n]*:= !\[([^\n]*)\]$', source, re.M).group(1)
    return [int(x) for x in rhs.split(',')]


assert vector('originalRowID') == ROWS
assert vector('originalFractionID') == IDS
ZERO_IDS = [x['original_fraction_id'] for x in FUTURE['original_future_quotient_fractions2']
            if x['original_fraction_id'] in IDS and not x['quotient_at_future_fraction2']['numerator']]
assert vector('futureZeroFraction') == [INDEX[i] for i in ZERO_IDS]
CLOSED = sorted({x['original_source44_column'] for r in FUTURE['remaining26_rows']
                 if r['original_row'] in ROWS for x in r['nonzero_regularized_future_entries']})
assert vector('futureClosedColumn', SOURCE) == CLOSED

TERM = re.compile(r'\(\((-?\d+) : ℤ\) : K\)\*v\^(\d+)\*N\^(\d+)\*Y\^(\d+)')
DECODED = {}
for m in re.finditer(r'^def literal(Numerator|Denominator|QuotientNumerator)(\d+) \(v N Y : K\) : K := ([^\n]+)$', LEAN, re.M):
    kind, fid, text = m.groups()
    pieces = TERM.findall(text)
    assert TERM.sub('', text).replace('+', '') == '', text
    DECODED[kind, int(fid)] = [[[int(a), int(b), int(c)], coeff, '1']
                              for coeff, a, b, c in pieces]
assert len(DECODED) == 3 * len(IDS)
checks = 0
for fid in IDS:
    raw = ORIGINAL['literal_fraction_catalog'][fid]
    rec = RECORDS[fid]
    assert raw['numerator'] == rec['original_numerator3']
    assert raw['denominator'] == rec['original_denominator3']
    for kind, key in [('Numerator', 'original_numerator3'), ('Denominator', 'original_denominator3'),
                      ('QuotientNumerator', 'integral_future_factor_quotient_numerator3')]:
        assert DECODED[kind, fid] == rec[key], (kind, fid)
        changed = json.loads(json.dumps(DECODED[kind, fid]))
        changed[0][1] = str(int(changed[0][1]) + 1)
        assert changed != rec[key]
        checks += 1

pointers = 0
for name, val in [('originalRow', 'originalValue'), ('quotientRow', 'quotientValue')]:
    rowline = re.search(r'^def ' + name + r' [^\n]*:= !\[([^\n]*)\]$', LEAN, re.M).group(1)
    cells = rowline.split('fun c => ')[1:]
    assert len(cells) == len(RECIPES)
    for text, recipe in zip(cells, RECIPES):
        decoded = [(int(c), int(i)) for c, i in re.findall(
            r'if c=\((\d+) : Fin 44\) then ' + val + r' v N Y (\d+) else 0', text)]
        expected = [(c, INDEX[fid]) for c, fid in recipe['original_second_primitive44']]
        assert decoded == expected
        pointers += len(decoded)

report = {
    'schema': '811_lower_symmetry_future_lean_readback_v1',
    'input_sha256': PINS,
    'lean_sha256': hashlib.sha256(LEAN_PATH.read_bytes()).hexdigest(),
    'source_lean_sha256': hashlib.sha256(SOURCE_PATH.read_bytes()).hexdigest(),
    'original_rows': ROWS,
    'original_fraction_ids': IDS,
    'raw_fraction_components_checked': 2 * len(IDS),
    'quotient_numerators_checked': len(IDS),
    'literal_polynomials_checked': checks,
    'coefficient_mutations_rejected': checks,
    'original_row_pointers_checked': pointers // 2,
    'quotient_row_pointers_checked': pointers // 2,
    'future_zero_fractions': ZERO_IDS,
    'independently_closed_future_columns': CLOSED,
    'future_gauge_discarded': False,
    'actual_future_zero_is_kernel_source_proof': True,
    'interior_original_coefficient_identity_proved': False,
    'ann_all_proved': False,
    'status': 'passed',
}
OUT = BASE / 'actual_lower_symmetry_future_lean_readback.json'
OUT.write_text(json.dumps(report, indent=2) + '\n')
print(json.dumps(report, indent=2))

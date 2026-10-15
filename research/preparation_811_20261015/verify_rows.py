"""Validate all prepared slide relations without constructing U or V."""
import json
from pathlib import Path
from matrix_inputs import load,slide_rows
values,provenance=load();records=[]
for power in range(26):
    left,right=values['left',power],values['right',power]
    relation={m:right.get(m,0)-left.get(m,0) for m in set(left)|set(right)}
    relation={m:c for m,c in relation.items() if c};degree=max(m[3] for m in relation)
    leading=[(m,c) for m,c in relation.items() if m[3]==degree]
    assert degree==14+power
    assert len(leading)==1 and leading[0][0][1:3]==(0,0)
    records.append({'core_power':power,'degree':degree,'terms':len(relation),
                    'leading_unit':[list(leading[0][0]),leading[0][1]]})
# Exercise the actual consumer's coefficient domain and triangular-row checks.
from quantum_longitude import SlideReducer
rows,proof=slide_rows();reducer=SlideReducer(14,rows)
assert len(reducer.rows)==26 and proof==provenance
result={'complete':True,'slides':52,'relations':26,'all_degrees_and_leading_units_valid':True,
        'actual_SlideReducer_accepted':True,'U_V_matrices_computed':False,
        'annihilation_started':False,'provenance':provenance,'records':records}
target=Path(__file__).resolve().parent/'row_verification.json'
if target.exists():
    if json.loads(target.read_text())!=result:raise ValueError('verification artifact conflict')
else:
    with target.open('x') as out:json.dump(result,out,indent=2)
print('VERIFIED 52 slides and 26 exact reducer rows',flush=True)

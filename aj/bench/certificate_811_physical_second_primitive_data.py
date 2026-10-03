"""Independent original F14 literal API, shared without editing local proof modules."""
import argparse
import hashlib
import json
from pathlib import Path
from certificate_811_physical_second_local_lean02 import polynomial
from certificate_811_physical_second_local_lean00 import balanced

ROOT=Path(__file__).resolve().parents[2]
SOURCE=ROOT/'out/holonomic_source/parallel_811/actual_physical_e0_second_primitive_source_schema.json'
PIN='92d62eaed88dd0d307fea5c397931b74bd70c3f6bfd5b8e44762c9ba4a3d7d8d'
DEST=ROOT/'lean/JonesRec/Holonomic/PhysicalSecondPrimitiveData811.lean'


def main():
    ap=argparse.ArgumentParser(description=__doc__);ap.add_argument('--check',action='store_true')
    args=ap.parse_args();b=SOURCE.read_bytes()
    if hashlib.sha256(b).hexdigest()!=PIN:raise ValueError('immutable originalF source changed')
    schema=json.loads(b);coeffs=[];ids={};parts=[]
    for r in schema['original_nested_F44_catalog14']:
        current={}
        for part in ['numerator','denominator']:
            entries=[]
            for term in r[part]:
                raw=term['coefficient'];key=json.dumps(raw,sort_keys=True,separators=(',',':'))
                if key not in ids:ids[key]=len(coeffs);coeffs.append(raw)
                entries.append((ids[key],term['integrated_index_power']))
            current[part]=entries
        parts.append(current)
    s=f'''import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.Ring

/-! Original nested F14 expressions, pinned source SHA256 {PIN}.
Coefficient variables are v,N,Z; the integrated Y variable alone is shifted.
Every original signed coefficient numerator/denominator is retained. -/
namespace JonesRec.Holonomic.PhysicalSecondPrimitiveData811
noncomputable section
variable {{K : Type*}} [Field K]
set_option linter.unusedVariables false
'''
    def literal(rows):return polynomial([[e[:2]+[0,e[2]],a,b] for e,a,b in rows])
    for i,r in enumerate(coeffs):
        for part in ['numerator','denominator']:
            name=f'coefficient{part.title()}{i}';raw=r[part]
            if len(raw)>32:
                chunks=[]
                for j,start in enumerate(range(0,len(raw),16)):
                    chunk=f'{name}part{j}';chunks.append(chunk+' v N Y Z')
                    s+=f'\ndef {chunk} (v N Y Z : K) : K := {literal(raw[start:start+16])}\n'
                expr=balanced(chunks,'+')
            else:expr=literal(raw)
            s+=f'\ndef {name} (v N Y Z : K) : K := {expr}\n'
        s+=f'\ndef originalCoefficient{i} (v N Y Z : K) : K := coefficientNumerator{i} v N Y Z/coefficientDenominator{i} v N Y Z\n'
    for i,r in enumerate(parts):
        for part in ['numerator','denominator']:
            expr=balanced([f'(originalCoefficient{c} v N Y Z)*Y^({p} : ℕ)' for c,p in r[part]],'+')
            s+=f'\ndef primitive{part.title()}{i} (v N Y Z : K) : K := {expr}\n'
        s+=f'\ndef originalPrimitive{i} (v N Y Z : K) : K := primitiveNumerator{i} v N Y Z/primitiveDenominator{i} v N Y Z\n'
    pointers=dict(schema['original_F44_sparse32'])
    rows=[f'originalPrimitive{pointers[c]} v N Y Z' if c in pointers else '0' for c in range(44)]
    opts=[f'some {pointers[c]}' if c in pointers else 'none' for c in range(44)]
    s+='\ndef originalPrimitiveIds : Fin 44 → Option (Fin 14) := !['+','.join(opts)+']\n'
    s+='\ndef originalPrimitiveRow (v N Y Z : K) : Fin 44 → K := !['+','.join(rows)+']\n'
    s+='\ndef shiftedOriginalPrimitiveRow (v N Y Z : K) : Fin 44 → K := originalPrimitiveRow v N (v^2*Y) Z\n'
    s+='end\nend JonesRec.Holonomic.PhysicalSecondPrimitiveData811\n'
    if args.check:
        if DEST.read_text()!=s:raise ValueError('independent F14 literal definitions changed')
    else:DEST.write_text(s)
    raw=DEST.read_bytes()
    print(json.dumps(dict(original_source_sha256=PIN,independent_F14_module=dict(path=str(DEST),sha256=hashlib.sha256(raw).hexdigest(),bytes=len(raw)),
        original_signed_coefficient_count=len(coeffs),original_row_pointers32=len(pointers),exact_byte_regeneration=args.check,
        all_denominator_or_finite_source_laws_proved=False,ann_all_proved=False)),flush=True)


if __name__=='__main__':main()

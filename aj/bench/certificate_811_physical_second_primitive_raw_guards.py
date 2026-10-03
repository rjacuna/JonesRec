"""Exact sparse division of every original nested F14 coefficient denominator."""
import hashlib
import json
from fractions import Fraction
from pathlib import Path
from certificate_811_physical_second_local_readback import parse,times,plus,scale,ONE

ROOT=Path(__file__).resolve().parents[2];OUT=ROOT/'out/holonomic_source/parallel_811'


def divide(a,b):
    if not b:raise ValueError('zero sparse divisor')
    q={};rem={};work=dict(a);be=max(b);bc=b[be]
    while work:
        e=max(work);c=work[e]
        if all(x>=y for x,y in zip(e,be)):
            k=tuple(x-y for x,y in zip(e,be));t={k:c/bc};q=plus(q,t);work=plus(work,scale(times(b,t),-1))
        else:rem[e]=c;del work[e]
    return q,rem


def encode(p):return [[list(e),str(c.numerator),str(c.denominator)] for e,c in sorted(p.items())]


def pin(p):
    b=p.read_bytes();return dict(path=str(p),sha256=hashlib.sha256(b).hexdigest(),bytes=len(b))


def main():
    schema_path=OUT/'actual_physical_e0_second_primitive_source_schema.json'
    if pin(schema_path)['sha256']!='92d62eaed88dd0d307fea5c397931b74bd70c3f6bfd5b8e44762c9ba4a3d7d8d':raise ValueError('original nested source changed')
    schema=json.loads(schema_path.read_text());manifest_path=OUT/'actual_physical_e0_second_local_classes_manifest.json'
    if pin(manifest_path)['sha256']!='8493370960e44b23da499b3f566365f68c1e9eac1ece26c4281387ddd7dd717b':raise ValueError('original guard palette changed')
    manifest=json.loads(manifest_path.read_text());atoms=[];keys=set()
    for row in manifest['classes17']:
        p=Path(row['certificate']['path'])
        if pin(p)!=row['certificate']:raise ValueError('guard source representative changed')
        d=json.loads(p.read_text());used={f for g in d['original_guard_inventory'] for f,m in g['exact_signed_factor_recipe']['factors']}
        for i in sorted(used):
            raw=d['named_denominator_factor_catalog'][i];key=json.dumps(raw)
            if key not in keys:keys.add(key);atoms.append(raw)
    coeffs=[];ids={};recipes=[]
    for i,r in enumerate(schema['original_nested_F44_catalog14']):
        rows={}
        for part in ['numerator','denominator']:
            current=[]
            for term in r[part]:
                raw=term['coefficient'];key=json.dumps(raw,sort_keys=True,separators=(',',':'))
                if key not in ids:
                    idx=len(coeffs);ids[key]=idx;den=parse(raw['denominator'],'coefficient_Z');remaining=den;factors=[]
                    for f,atom in enumerate(atoms):
                        ap=parse(atom);multiplicity=0
                        while remaining:
                            q,rem=divide(remaining,ap)
                            if rem:break
                            remaining=q;multiplicity+=1
                        if multiplicity:factors.append([f,multiplicity])
                    if set(remaining)!={tuple([0]*4)}:raise ValueError('original raw nested denominator has an unrecognized factor')
                    unit=remaining[(0,0,0,0)];product=scale(ONE,unit)
                    for f,m in factors:
                        for _ in range(m):product=times(product,parse(atoms[f]))
                    if product!=den:raise ValueError('signed original raw coefficient factor replay differs')
                    coeffs.append(dict(id=idx,original_signed_pair=raw,
                        exact_original_denominator_factor_recipe=dict(unit_numerator=str(unit.numerator),unit_denominator=str(unit.denominator),factors=factors)))
                current.append(dict(original_coefficient_id=ids[key],integrated_index_power=term['integrated_index_power']))
            rows[part]=current
        recipes.append(dict(primitive_id=i,**rows))
    result=dict(schema='actual.physical.e0.second.primitive.original.raw.guards.v1',sources=[pin(schema_path),pin(manifest_path)],
        original_coefficient_variables=['v','N','Z'],factor_variables=['v','N','Y','Z'],
        named_original_guard_atoms=atoms,original_signed_coefficients34=coeffs,original_nested_F14_coefficient_ids=recipes,
        standalone_lean_namespace='JonesRec.Holonomic.PhysicalSecondPrimitiveData811',
        lean_original_coefficient_ids_match_source_iteration=True,signed_sparse_division_and_multiplication_replayed=True,
        primitive_denominator_is_original_nested_expression=True,
        selected_future_primitive_ids=[3,5,9,10,11,13],
        original_regular_discharged_by_lean=False,kernel_canonical_top_complete=False,ann_all_proved=False)
    destination=OUT/'actual_physical_e0_second_primitive_original_raw_guards.json'
    if destination.exists() and json.loads(destination.read_text())!=result:raise ValueError('preserve completed raw guard sidecar')
    destination.write_text(json.dumps(result,indent=2)+'\n')
    print(json.dumps(dict(artifact=pin(destination),original_coefficient_count=len(coeffs),named_atoms=len(atoms),
        exact_signed_original_denominator_products=True,ann_all_proved=False)),flush=True)


if __name__=='__main__':main()

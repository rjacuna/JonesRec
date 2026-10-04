#!/usr/bin/env python3
"""Independent literal readback of the three unchanged moving-pole color scalar laws."""
import hashlib
import json
from pathlib import Path
import re

from certificate_lean_original_readback import decode, source_polynomial

ROOT=Path(__file__).resolve().parents[2]
SOURCE=ROOT/'out/holonomic_source/parallel_811/fullincident_boundary13_quotient_portable.json'
MANIFEST=ROOT/'lean/JonesRec/Skein/K811Color2FirstAxisPacked/manifest.json'
SOURCE_SHA='3bc68c589ce36c9d1e9e26a17894436ef7a84833a0ceba903b4a82ea6a5c4d22'
ORDER=[0,1,2,3]


def main():
    raw=SOURCE.read_bytes()
    if hashlib.sha256(raw).hexdigest()!=SOURCE_SHA:
        raise ValueError('Original ledger changed')
    source=json.loads(raw)
    rows=json.loads(MANIFEST.read_text())
    if [r['source_index'] for r in rows] != [57,58,59]:
        raise ValueError('Unexpected retained identity set/order')
    count=0
    for row in rows:
        path=ROOT/row['path']; text=path.read_text()
        if hashlib.sha256(path.read_bytes()).hexdigest()!=row['module_sha256'] or row['source_sha256']!=SOURCE_SHA:
            raise ValueError('Immutable module/source digest differs')
        item=source['identities'][row['source_index']]
        if item['terms']!=item['original_rational_terms'] or int(item['integer_clearing_scale'])!=1 or any(int(x)!=1 for x in item['term_integer_scales']):
            raise ValueError('Unscaled original fractions changed')
        definitions={n:e for n,d,e in re.findall(r'^def (\w+) : Expr (\d+) := (.*)$',text,re.M) if int(d)==4}
        cache={}
        def array(name, expected):
            nonlocal count
            declaration=re.search(r'^def '+name+r' : Fin (\d+) → Expr 4 := !\[(.*)\]$',text,re.M)
            if declaration is None or int(declaration[1])!=len(expected):
                raise ValueError('Original array missing or resized: '+name)
            references=[s.strip() for s in declaration[2].split(',')]
            if len(references)!=len(expected):
                raise ValueError('Original array length differs: '+name)
            for reference, original in zip(references,expected):
                if decode(reference,4,definitions,_cache=cache)!=source_polynomial(original,ORDER):
                    raise ValueError('Original coefficient/exponent differs: '+name)
                count+=1
        original=item['original_rational_terms']
        array('originalNumeratorCircuits',[t['numerator'] for t in original])
        array('originalDenominatorCircuits',[t['denominator'] for t in original])
        array('originalClearedCircuits',item['cleared_integer_polynomials'])
        array('originalSourceFactorGuards',item['source_factor_denominator_original_guards'])
        common=re.search(r'^def originalCommon : Expr 4 := (.*)$',text,re.M)
        expected=source_polynomial(item['denominator'],ORDER)
        if common is None or decode(common[1],4,definitions,_cache=cache)!=expected:
            raise ValueError('Original common denominator differs')
        count+=1
        if decode('(.add '+common[1]+' (.int 1))',4,definitions,_cache=cache)==expected:
            raise ValueError('Coefficient mutation was accepted')
        if 'Formal variable order: v, N, X1, X2; X3 is absent.' not in text or 'substitute ' in text:
            raise ValueError('Variable order or unspecialized source changed')
    report={'source_sha256':SOURCE_SHA,'identities':3,'original_polynomials_decoded':count,
        'every_original_fraction_common_and_preproduct_guard_retained':True,
        'original_variable_order':['v','N','X1','X2'],'no_source_specialization':True,
        'common_coefficient_mutations_rejected':3,'ann_all_proved':False}
    target=ROOT/'out/holonomic_source/parallel_811/skein_811_color2_first_axis_packed_original_readback.json'
    target.write_text(json.dumps(report,indent=2)+'\n')
    print(json.dumps(report))


if __name__=='__main__':
    main()

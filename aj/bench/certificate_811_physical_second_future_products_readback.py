"""Independent sparse replay of raw signed eta/Qfuture/original Et products."""
import copy
import hashlib
import json
from pathlib import Path
from certificate_811_physical_second_local_readback import parse,times,plus,scale,ONE
from certificate_811_physical_second_primitive_top_readback import fr,mul,same

ROOT=Path(__file__).resolve().parents[2];OUT=ROOT/'out/holonomic_source/parallel_811'


def pinned(name,pin):
    p=OUT/name;b=p.read_bytes()
    if hashlib.sha256(b).hexdigest()!=pin:raise ValueError('original future product pin changed')
    return json.loads(b),dict(path=str(p),sha256=pin,bytes=len(b))


def replay(d,base,full):
    if d['variables']!=['v','N','Y','Z']:raise ValueError('future product variable ordering changed')
    eta=base['compact_top_factor'];flux=dict(base['original_F44_sparse32'])
    ids={(r['row'],r['column']):r['original_fraction_id'] for r in full['original_Et44x12_sparse']}
    expected=set()
    for c in range(12):
        for j in base['future_surviving_source44_mask']:
            q=base['original_nested_F14'][flux[j]]['future_quotient_fraction']
            if not q['numerator'] or (j,c) not in ids:continue
            expected.add((j,c))
    found=set()
    for r in d['products26']:
        j,c=r['source44_column'],r['column'];key=(j,c)
        if key in found or key not in expected:raise ValueError('future sparse source selectors changed')
        found.add(key)
        q=base['original_nested_F14'][flux[j]]['future_quotient_fraction']
        e=full['original_fraction_catalog4'][ids[key]]['original_fraction4']
        if r['F_catalog_id']!=flux[j] or r['Et_original_fraction_id']!=ids[key]:raise ValueError('original F/Et IDs changed')
        if r['original_eta_pair']!=eta or r['original_future_Q_pair']!=q or r['original_Et_pair']!=e:raise ValueError('structural original factor pair changed')
        raw=mul(mul(fr(eta),fr(q)),fr(e))
        if raw!=(parse(r['literal_raw_numerator']),parse(r['literal_raw_denominator'])):raise ValueError('raw signed three-factor multiplication differs')
        red=fr(r['reduced_product_fraction']);cancel=parse(r['exact_cancellation_quotient'])
        if raw!=(times(red[0],cancel),times(red[1],cancel)):raise ValueError('exact raw-to-reduced common quotient differs')
        recipe=r['original_raw_denominator_factor_recipe']
        from fractions import Fraction
        product=scale(ONE,Fraction(int(recipe['unit_numerator']),int(recipe['unit_denominator'])))
        for f in recipe['factors']:
            if type(f['multiplicity']) is not int or f['multiplicity']<=0:raise ValueError('bad raw factor multiplicity')
            for _ in range(f['multiplicity']):product=times(product,parse(f['polynomial']))
        if product!=raw[1]:raise ValueError('original raw product denominator factors differ')
    if found!=expected:raise ValueError('incomplete future product source support')
    return len(found)


def main():
    d,p=pinned('actual_physical_e0_second_primitive_future_raw_products.json','34af388ac26e1818efda07a21f298d574ceeae082a5496a68604a794f88ba225')
    base,bp=pinned('actual_physical_e0_second_primitive_canonical_top.json','37de560bdd7454113bf78e965d0109abc3706dbe7bd8d82c5cf5f9a0a4e9d5df')
    full,fp=pinned('actual_terminal_original_canonical_recovery_readback.json','09b42067e65a5a38a3e74fbed2f0d429fae76016e37e2cbf593c50c7f43431cc')
    count=replay(d,base,full);rejected=0
    for kind in ['cancel','selector']:
        changed=copy.deepcopy(d)
        if kind=='cancel':changed['products26'][0]['exact_cancellation_quotient'][0][1]=str(int(changed['products26'][0]['exact_cancellation_quotient'][0][1])+1)
        else:changed['products26'][0]['Et_original_fraction_id']+=1
        try:replay(changed,base,full)
        except ValueError:rejected+=1
        else:raise ValueError('corrupted future product accepted')
    report=dict(schema='actual.physical.second.future.raw.products.independent.readback.v1',sources=[p,bp,fp],
        signed_original_eta_Q_Et_products=count,exact_raw_numerator_and_denominator_cancellation_quotients=count,
        rejected_mutations=rejected,raw_original_Et_structural_catalog_ids_retained=True,
        polynomial_arithmetic_independent_of_Sage=True,kernel_coefficient_binding_complete=False,ann_all_proved=False)
    dest=OUT/'actual_physical_e0_second_primitive_future_raw_products_independent_readback.json'
    dest.write_text(json.dumps(report,indent=2)+'\n');print(json.dumps(report),flush=True)


if __name__=='__main__':main()

"""Independent integer replay of original F nesting, future factor and true top.

The generic F*M*Et sum is checked before endpoint evaluation, using exact
shared-denominator witnesses. No raw M2 endpoint is ever evaluated.
"""
import copy
import hashlib
import json
from fractions import Fraction
from pathlib import Path
from certificate_811_physical_second_local_readback import parse,times,plus,scale,ONE

ROOT=Path(__file__).resolve().parents[2];OUT=ROOT/'out/holonomic_source/parallel_811'
PINS={
 'actual_physical_e0_second_primitive_canonical_top.json':'37de560bdd7454113bf78e965d0109abc3706dbe7bd8d82c5cf5f9a0a4e9d5df',
 'actual_physical_e0_second_primitive_canonical_top_common_v2.json':'e4fbb42e3d852811b0d7ac3f5bd579df2fb8aa852906dfb343648f0c1384fe02',
 'actual_physical_e0_second_primitive_original_raw_guards.json':'066f84d824650908f67d30689cc26a866b2bd7f987658085fdb93a00270ccc83'}


def fr(r,role='literal4'):return parse(r['numerator'],role),parse(r['denominator'],role)
def mul(a,b):return times(a[0],b[0]),times(a[1],b[1])
def add(a,b):return plus(times(a[0],b[1]),times(b[0],a[1])),times(a[1],b[1])
def div(a,b):
    if not b[0]:raise ValueError('original rational divisor is zero')
    return times(a[0],b[1]),times(a[1],b[0])
def same(a,b,why):
    if not a[1] or not b[1] or times(a[0],b[1])!=times(b[0],a[1]):raise ValueError(why)
def shift(p):return {tuple([e[0]+2*e[2],e[1],e[2],e[3]]):c for e,c in p.items()}
def endpoint(p,future=False):
    out={}
    for e,c in p.items():
        ex=(e[0]+(2*e[2] if future else 0),e[1]+2*e[2],0,e[3])
        out=plus(out,{ex:c})
    return out
def at(a,future=False):return endpoint(a[0],future),endpoint(a[1],future)


def replay(base,common,rawguards,sources):
    schema=sources['92d62eaed88dd0d307fea5c397931b74bd70c3f6bfd5b8e44762c9ba4a3d7d8d']
    mdata=sources['9bc9300c20193cd8c3ba1b8a6ed77e3bdc7bb74167c56d0c6bfba20a9433805e']
    et=sources['a4f40d477c5be2f0784a8ed574e89a7f4e82ef6c2d9f89a19846357b78a13432']['physical44_embedding']['entries']
    if base['variables']!=['v','N','Y','Z'] or common['variables']!=base['variables']:raise ValueError('original top variable roles changed')
    factor={(0,0,1,0):Fraction(1),(2,2,0,0):Fraction(-1)}
    same(fr(base['signed_future_factor']),(factor,ONE),'original Y-v²N² sign/point differs')
    def factor_product(r,expected):
        result=scale(ONE,Fraction(int(r['unit_numerator']),int(r['unit_denominator'])))
        for t in r['factors']:
            if type(t['multiplicity']) is not int or t['multiplicity']<=0:raise ValueError('bad signed denominator multiplicity')
            for _ in range(t['multiplicity']):result=times(result,parse(t['polynomial']))
        if result!=expected:raise ValueError('original signed denominator factor replay differs')
    original=[];future=[];coefficient_ids={};coefficient_pairs=[];expected_parts=[]
    for i,r in enumerate(schema['original_nested_F44_catalog14']):
        saved=base['original_nested_F14'][i]
        if saved['id']!=i or saved['original_nested_expression']!=r:raise ValueError('original raw F14 expression changed')
        values=[];parts={}
        for part in ['numerator','denominator']:
            total=({},ONE);ids=[]
            for t in r[part]:
                p=t['coefficient'];key=json.dumps(p,sort_keys=True,separators=(',',':'))
                if key not in coefficient_ids:coefficient_ids[key]=len(coefficient_pairs);coefficient_pairs.append(p)
                ids.append(dict(original_coefficient_id=coefficient_ids[key],integrated_index_power=t['integrated_index_power']))
                mon=({(0,0,t['integrated_index_power'],0):Fraction(1)},ONE)
                total=add(total,mul(fr(p,'coefficient_Z'),mon))
            values.append(total);parts[part]=ids
        expected_parts.append(dict(primitive_id=i,**parts));f=div(values[0],values[1]);flat=fr(saved['original_flat_fraction']);q=fr(saved['regularized_quotient_fraction']);qn=fr(saved['future_quotient_fraction'])
        same(f,flat,'original unexpanded F does not equal retained flat pair')
        same(flat,mul((factor,ONE),q),'signed original F=(Y-v²N²)*Q differs')
        same(at(q,True),qn,'regularized future quotient endpoint differs')
        for role,value in [('original',flat),('quotient',q),('future',qn)]:factor_product(saved[role+'_denominator_factor_recipe'],value[1])
        original.append(flat);future.append(qn)
    if rawguards['original_nested_F14_coefficient_ids']!=expected_parts:raise ValueError('original coefficient ID/nesting bridge changed')
    atoms=[parse(p) for p in rawguards['named_original_guard_atoms']]
    for i,p in enumerate(coefficient_pairs):
        r=rawguards['original_signed_coefficients34'][i]
        if r['id']!=i or r['original_signed_pair']!=p:raise ValueError('raw coefficient guard is not tied to original signed pair')
        recipe=r['exact_original_denominator_factor_recipe'];product=scale(ONE,Fraction(int(recipe['unit_numerator']),int(recipe['unit_denominator'])))
        for f,m in recipe['factors']:
            for _ in range(m):product=times(product,atoms[f])
        if product!=fr(p,'coefficient_Z')[1]:raise ValueError('raw coefficient original denominator binding differs')
    flux=dict(schema['original_F44_sparse32']);products=[]
    if base['original_F44_sparse32']!=schema['original_F44_sparse32']:raise ValueError('original F source support changed')
    for i,m in enumerate(schema['selected_original_M2_sparse86']):
        r=base['original_shifted_F_M_sparse_products86'][i]
        if [r['source_row'],r['source_column'],r['F_catalog_id'],r['M_fraction_id']]!=[m['row'],m['column'],flux[m['row']],m['fraction_id']]:raise ValueError('original F/M sparse product pointers changed')
        fp=original[flux[m['row']]];shifted=(shift(fp[0]),shift(fp[1]));mr=mdata['literal_coefficient_catalog'][m['fraction_id']]['literal_flat_fraction'];reduced=fr(r['signed_reduced_fraction'])
        same(mul(shifted,fr(mr)),reduced,'original shifted F*M product cancellation differs');products.append(reduced)
    mask=[10,11,14,15,30,31,34,35,38,39,42,43]
    if base['future_surviving_source44_mask']!=mask:raise ValueError('genuine future top source mask changed')
    eta=fr(base['compact_top_factor']);pp=[parse(p) for p in common['polynomial_catalog']]
    ff=[(pp[r['numerator']],pp[r['denominator']]) for r in common['fraction_catalog']]
    def finite_sum(r,expected_terms,target):
        if len(r['terms'])!=len(expected_terms):raise ValueError('actual contracted term count changed')
        D=pp[r['common_denominator']];cleared={};factorD=scale(ONE,Fraction(1));rec=r['exact_common_denominator_factor_recipe']
        if rec['unit_numerator']!='1' or rec['unit_denominator']!='1':raise ValueError('common integer unit changed')
        for p,m in rec['factors']:
            for _ in range(m):factorD=times(factorD,pp[p])
        if not D or D!=factorD:raise ValueError('common integer denominator factor product differs')
        for term,(pointer,value) in zip(r['terms'],expected_terms):
            for k,v in pointer.items():
                if term[k]!=v:raise ValueError('original sparse contraction topology changed')
            n,d=ff[term['fraction_id']];same((n,d),value,'original contraction product reduced fraction differs')
            q=pp[term['common_denominator_quotient']]
            if times(d,q)!=D:raise ValueError('integer contraction common quotient differs')
            p=times(n,q)
            if p!=pp[term['cleared_numerator']]:raise ValueError('integer contraction cleared numerator differs')
            cleared=plus(cleared,p)
        tn,td=ff[r['target_fraction']];same((tn,td),target,'contraction target is not original signed pair')
        qt=pp[r['target_quotient']]
        if times(td,qt)!=D or times(tn,qt)!=cleared or pp[r['target_cleared_numerator']]!=cleared:raise ValueError('signed common numerator finite sum differs')
    count=0
    for c in range(12):
        r=base['canonical_top12_comparisons'][c];cert=common['comparisons12'][c]
        if r['column']!=c or cert['column']!=c:raise ValueError('canonical top output coordinate changed')
        generic=[];regularized=[]
        for i,m in enumerate(base['original_shifted_F_M_sparse_products86']):
            j=m['source_column'];e=fr(et[j][c])
            if e[0]:generic.append((dict(product86_index=i,Et_row=j,Et_column=c),mul(products[i],e)))
        for j in mask:
            if j not in flux:continue
            e=at(fr(et[j][c]))
            if e[0]:regularized.append((dict(F44_column=j,F_catalog_id=flux[j],Et_row=j,Et_column=c),mul(mul(eta,future[flux[j]]),e)))
        contraction=fr(r['original_contracted_before_evaluation_fraction']);canonical=fr(r['canonical_top_fraction']);regular=fr(r['regularized_future_mask_Et_fraction'])
        finite_sum(cert['original_generic_contraction'],generic,contraction)
        same(at(contraction),canonical,'canonical M*Et contraction was not evaluated after cancellation')
        finite_sum(cert['regularized_future_endpoint'],regularized,regular)
        same(canonical,regular,'actual normalized future/top original comparison differs');count+=len(generic)+len(regularized)
    return dict(original_nested_F14_replayed=True,original_raw_coefficient_denominators34_replayed=True,
        generic_F_M_products86_replayed=True,finite_shared_denominator_products=count,
        canonical_top_comparisons12_replayed=True,nonzero_canonical_top_support=[0,1,4,5,6,7,10,11])


def main():
    payload={};sources={};pins=[]
    def load(p):
        b=p.read_bytes();return dict(path=str(p),sha256=hashlib.sha256(b).hexdigest(),bytes=len(b)),json.loads(b)
    for name,want in PINS.items():
        pin,data=load(OUT/name)
        if pin['sha256']!=want:raise ValueError('pinned future/top witness changed')
        pins.append(pin);payload[name]=data
        for r in data['sources']:
            rp,rd=load(Path(r['path']))
            if rp!=r:raise ValueError('original future/top source pin changed')
            sources[r['sha256']]=rd
    base=payload[next(iter(PINS))];common=payload['actual_physical_e0_second_primitive_canonical_top_common_v2.json'];raw=payload['actual_physical_e0_second_primitive_original_raw_guards.json']
    counts=replay(base,common,raw,sources);rejected=0
    changed=copy.deepcopy(base);changed['future_surviving_source44_mask'].pop()
    try:replay(changed,common,raw,sources)
    except ValueError:rejected+=1
    else:raise ValueError('corrupted genuine endpoint mask accepted')
    changed=copy.deepcopy(common);i=changed['comparisons12'][0]['original_generic_contraction']['common_denominator'];changed['polynomial_catalog'][i]=[]
    try:replay(base,changed,raw,sources)
    except ValueError:rejected+=1
    else:raise ValueError('corrupted integer top denominator accepted')
    report=dict(schema='actual.physical.e0.second.primitive.top.independent.integer.readback.v1',sources=pins,
        **counts,rejected_mutations=rejected,independent_integer_polynomial_and_fraction_arithmetic=True,
        raw_M2_endpoint_evaluated=False,canonical_primitive_top_distinct_from_new_color_face=True,
        kernel_original_top_bindings_complete=False,ann_all_proved=False)
    dest=OUT/'actual_physical_e0_second_primitive_canonical_top_independent_readback.json';dest.write_text(json.dumps(report,indent=2)+'\n')
    print(json.dumps(report),flush=True)


if __name__=='__main__':main()

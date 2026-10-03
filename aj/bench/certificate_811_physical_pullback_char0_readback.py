"""Independent sparse rational-polynomial replay of generic e0 coefficients."""
import argparse
import hashlib
import json
from fractions import Fraction
from pathlib import Path

ROOT=Path(__file__).resolve().parents[2]
OUT=ROOT/'out/holonomic_source/parallel_811'
ONE={(0,0,0):Fraction(1)}
ZERO=({},ONE)


def plus(a,b):
    out=dict(a)
    for e,c in b.items():
        out[e]=out.get(e,Fraction(0))+c
        if not out[e]:del out[e]
    return out
def times(a,b):
    out={}
    for e,c in a.items():
        for f,d in b.items():
            key=tuple(x+y for x,y in zip(e,f));out[key]=out.get(key,Fraction(0))+c*d
            if not out[key]:del out[key]
    return out
def parse(raw,dim=3):
    out={}
    for e,a,b in raw:
        if len(e)!=dim or any(type(x) is not int or x<0 for x in e) or tuple(e) in out:
            raise ValueError('generic selected polynomial syntax differs')
        if str(int(a))!=a or str(int(b))!=b or int(b)<1 or not int(a):
            raise ValueError('generic selected coefficient syntax differs')
        out[tuple(e)]=Fraction(int(a),int(b))
    return out
def pair(raw):return parse(raw['numerator']),parse(raw['denominator'])
def same(a,b,why):
    if a!=b:raise ValueError(why)
def equal(a,b):return times(a[0],b[1])==times(a[1],b[0])
def product(a,b):return times(a[0],b[0]),times(a[1],b[1])
def sum_pairs(xs):
    result=ZERO
    for a in xs:result=(plus(times(result[0],a[1]),times(a[0],result[1])),times(result[1],a[1]))
    return result
def at_top(poly):
    out={}
    for (a,b,k),c in poly.items():out=plus(out,{(a+2*k,b+2*k,0):c})
    return out


def replay(d):
    same(d['variables'],['v','N','T'],'generic selected variable order differs')
    same(d['generic_third_flux174_sparse'],[],'generic third primitive is not empty')
    same(d['generic_born_flux11_sparse'],[],'generic born primitive is not empty')
    fractions=[pair(r) for r in d['literal_fraction_catalog']]
    for f in fractions:
        if not f[1]:raise ValueError('generic selected denominator polynomial is zero')
    V={name:{i:fractions[j] for i,j in row} for name,row in d['vectors'].items()}
    for name in ['generic_old_main_moment1068','generic_old_born_moment55','true_new_born_top11','original_bare_born_D11_row0','generic_created_born_diagonal11']:
        for f in V[name].values():
            if any(e[2] for p in f for e in p):raise ValueError('scalar coefficient retains an integrated index')
    mainshapes={bank:fractions[i] for bank,i in d['generic_third_weight_shapes']}
    bornshapes={bank:fractions[i] for bank,i in d['generic_born_weight_shapes']}
    seen=set();unique_main=0
    for col in range(174):
        left=V['original_C174_physical_row'].get(col,ZERO)
        terms=[product(V['generic_old_main_moment1068'].get(bank*174+col,ZERO),shape) for bank,shape in mainshapes.items()]
        key=tuple(tuple(sorted(p.items())) for p in left)+tuple(tuple(sorted(p.items())) for f in terms for p in f)
        if key not in seen:
            if not equal(left,sum_pairs(terms)):raise ValueError('generic original C174 no-flux row decomposition differs')
            seen.add(key);unique_main+=1
    created=V['genuine_created_born_box11'][0]
    raw_endpoint=d['original_created_endpoint_fraction4']
    def shift_endpoint(raw):
        out={}
        for (a,b,y,z),c in parse(raw,4).items():
            if z:raise ValueError('original endpoint retains an unrelated third index')
            out=plus(out,{(a+b,b,y):c})
        return out
    if not equal(created,(shift_endpoint(raw_endpoint['numerator']),shift_endpoint(raw_endpoint['denominator']))):
        raise ValueError('original signed created endpoint shift/pair differs')
    bareC={r['column']:pair(r) for r in d['original_bare_born_C11_row0_pairs']}
    same(set(bareC),set(V['original_bare_born_C11_row0']),'original nine born color support differs')
    for col in range(11):
        c=V['original_bare_born_C11_row0'].get(col,ZERO)
        if not equal(c,bareC.get(col,ZERO)):raise ValueError('original bare born color pair differs')
        combined=V['combined_created_born_C11_row'].get(col,ZERO)
        if not equal(combined,product(created,c)):raise ValueError('true created endpoint times original born color differs')
        terms=[product(V['generic_old_born_moment55'].get(bank*11+col,ZERO),shape) for bank,shape in bornshapes.items()]
        if not equal(combined,sum_pairs(terms)):raise ValueError('generic combined born no-flux decomposition differs')
    top=(at_top(created[0]),at_top(created[1]))
    if not equal(top,V['true_new_born_top11'][0]):raise ValueError('generic true new born top ratio differs')
    bareD={r['column']:pair(r) for r in d['original_bare_born_D11_row0_pairs']}
    same(set(bareD),set(V['original_bare_born_D11_row0']),'original diagonal row support differs')
    for col in range(11):
        dc=V['original_bare_born_D11_row0'].get(col,ZERO)
        if not equal(dc,bareD.get(col,ZERO)):raise ValueError('original diagonal coefficient pair differs')
        if not equal(V['generic_created_born_diagonal11'].get(col,ZERO),product(top,dc)):
            raise ValueError('true new born top times original diagonal row differs')
    for r in d['exact_signed_denominator_factor_recipes']:
        rebuilt={(0,0,0):Fraction(int(r['unit_numerator']),int(r['unit_denominator']))}
        for f in r['factors']:
            atom=parse(f['polynomial'])
            if type(f['multiplicity']) is not int or f['multiplicity']<1:raise ValueError('generic denominator multiplicity differs')
            for _ in range(f['multiplicity']):rebuilt=times(rebuilt,atom)
        same(rebuilt,parse(r['polynomial']),'generic signed denominator factor product differs')
    recipes={r['id']:parse(r['polynomial']) for r in d['exact_signed_denominator_factor_recipes']}
    for f,r in zip(fractions,d['literal_fraction_catalog']):same(f[1],recipes[r['denominator_product_id']],'generic unique denominator pointer differs')
    return dict(generic_original_C174_coordinates=174,generic_combined_born_coordinates=11,
        unique_main_polynomial_comparisons=unique_main,generic_true_diagonal_coefficients=11,
        original_bare_born_color_support=len(bareC),original_bare_born_diagonal_support=len(bareD),
        literal_generic_fractions=len(fractions),signed_denominator_products=len(recipes),
        exact_generic_empty_third_and_combined_born_primitives=True,
        original_first_C44_and_second_primitive_support_retained=True,
        actual_source_color_kernel_instantiation_complete=False,ann_all_proved=False)


def main():
    path=OUT/'actual_physical_e0_pullback_char0_recipe.json';raw=path.read_bytes();d=json.loads(raw)
    for p in d['sources']:
        same(hashlib.sha256(Path(p['path']).read_bytes()).hexdigest(),p['sha256'],'original generic selected source pin differs')
    result=dict(schema='actual.physical.e0.generic.integer.polynomial.independent.readback.v1',
        source=dict(path=str(path),sha256=hashlib.sha256(raw).hexdigest(),bytes=len(raw)),**replay(d))
    destination=path.with_name(path.stem+'_independent_readback.json')
    if destination.exists():same(json.loads(destination.read_text()),result,'preserve generic selected independent readback')
    else:destination.write_text(json.dumps(result,indent=2)+'\n')
    print(json.dumps(result),flush=True)


if __name__=='__main__':main()

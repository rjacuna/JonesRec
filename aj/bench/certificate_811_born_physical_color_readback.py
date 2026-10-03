"""Independent sparse integer readback of the original nine born color pairs."""
import copy
import hashlib
import json
from fractions import Fraction
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
OUT = ROOT / 'out/holonomic_source/parallel_811'
ONE = {(0,0,0): Fraction(1)}


def polynomial(raw):
    result = {}
    for e, a, b in raw:
        if len(e) != 3 or any(type(i) is not int or i < 0 for i in e) or tuple(e) in result:
            raise ValueError('born color polynomial indices differ')
        c = Fraction(int(a), int(b))
        if not c:
            raise ValueError('born color polynomial contains a zero term')
        result[tuple(e)] = c
    return result


def product(a, b):
    result = {}
    for e, c in a.items():
        for f, d in b.items():
            k = tuple(x+y for x,y in zip(e,f))
            result[k] = result.get(k,Fraction(0)) + c*d
            if not result[k]:
                del result[k]
    return result


def plus(a, b):
    result = dict(a)
    for e, c in b.items():
        result[e] = result.get(e,Fraction(0)) + c
        if not result[e]:
            del result[e]
    return result


def minus(a):
    return {e:-c for e,c in a.items()}


def m(v=0,N=0,Y=0):
    return {(v,N,Y):Fraction(1)}


def pair(raw):
    return polynomial(raw['numerator']), polynomial(raw['denominator'])


def multiply(a,b):
    return product(a[0],b[0]),product(a[1],b[1])


def same(a,b,why):
    if a != b:
        raise ValueError(why)


def check(data,source):
    same(data['variables'],['v','N','Y'],'born literal variable ordering differs')
    same(data['original_signed_row0_pairs'],source['original_bare_born_C11_row0_pairs'],
         'original signed born color pairs differ from frozen source')
    same(data['original_selected_affine_indices'],[0,1,2,4,5,6,7,8,10,11,15],
         'actual born source affine coordinate map differs')
    fs=dict(v=m(v=1),N=m(N=1),B=plus(m(v=2),minus(ONE)),
        A=plus(m(v=2,N=2),minus(ONE)),T=plus(m(v=4,N=2),minus(ONE)),
        C=plus(m(v=6,N=4),minus(ONE)),Tplus=plus(m(v=4,N=2),ONE),
        J=plus(m(v=10,N=4),minus(ONE)),L=plus(m(v=2,N=2),minus(m(Y=1))),
        P=plus(m(v=4,N=2),minus(m(Y=1))),E=plus(m(v=8,N=4),minus(ONE)),
        M=plus(m(v=4,N=2,Y=1),minus(ONE)))
    same(set(data['named_factors']),set(fs),'named factor inventory differs')
    for name,p in fs.items():
        same(polynomial(data['named_factors'][name]),p,'literal named factor differs: '+name)
    def pp(unit,names):
        out={e:c*unit for e,c in ONE.items()}
        for name,power in names:
            if name not in fs or type(power) is not int or power<=0:
                raise ValueError('bad factor atom or multiplicity')
            for _ in range(power):
                out=product(out,fs[name])
        return out
    F=pp(1,[('A',1),('Tplus',1),('J',2),('L',1)])
    outside=(F,pp(1,[('v',15),('N',8),('T',2),('C',1),('P',1)]))
    c0=(minus(ONE),m(v=4,N=2));c1=(fs['C'],m(v=8,N=4))
    inverse=(product(m(v=2,N=2),fs['B']),fs['C'])
    for name,want in [('outsideColorRatio',outside),('c0',c0),('c1',c1),('reciprocal_qn_2n3',inverse)]:
        same(pair(data['compact_definitions'][name]),want,'actual compact born formula differs: '+name)
    compact=[multiply(multiply(outside,(m(v=1),ONE)),c0),
             multiply(multiply(outside,(m(v=1),ONE)),c1),multiply(outside,inverse)]
    actual=dict(
        scale_color=(fs['A'],pp(1,[('v',5),('N',4),('T',1)])),
        born_weight_color=(minus(product(fs['C'],fs['E'])),pp(1,[('v',3),('N',2),('T',2)])),
        edge_color=(product(m(v=1),fs['L']),fs['M']),
        positive_upper=(pp(1,[('v',6),('N',4),('J',1),('M',1)]),product(fs['C'],fs['P'])),
        negative_upper=(minus(fs['J']),pp(1,[('v',14),('N',6),('C',1)])))
    quantum=(ONE,ONE)
    for name,want in actual.items():
        same(pair(data['actual_quantum_outside_factor_images'][name]),want,'actual quantum factor differs: '+name)
        quantum=multiply(quantum,want)
    q=data['quantum_outside_product_comparison']
    same(pair(q['product']),quantum,'uncanceled actual quantum product differs')
    left=product(quantum[0],outside[1]);right=product(outside[0],quantum[1])
    same(left,right,'actual quantum outside factors do not equal compact gauge')
    same(polynomial(q['left']),left,'stored outside left cross product differs')
    same(polynomial(q['right']),right,'stored outside right cross product differs')
    original={r['column']:r for r in source['original_bare_born_C11_row0_pairs']}
    pattern=[0,1,0,1,0,1,None,0,1,None,2]
    same(data['compact_scalar_support_pattern'],pattern,'actual born source pattern differs')
    mapping=[]
    for col,kind in enumerate(pattern):
        if kind is None:
            if col in original:
                raise ValueError('original born source zero coordinate is nonzero')
            continue
        raw=pair(original[col])
        same(product(raw[0],compact[kind][1]),product(compact[kind][0],raw[1]),
             'original born coefficient differs from independently derived compact row')
        mapping.append([col,kind])
    same(mapping,data['exact_original9_to_compact3_map'],'original nine signed fraction pointer map differs')
    same([r['original_column'] for r in data['comparisons3']],[0,1,10],'three original representatives differ')
    for kind,r in enumerate(data['comparisons3']):
        raw=pair(original[r['original_column']])
        same(r['original_signed_pair'],original[r['original_column']],'original signed pair changed')
        for part,index in [('numerator',0),('denominator',1)]:
            recipe=r['original_'+part+'_factor_recipe']
            value=pp(Fraction(int(recipe['unit_numerator']),int(recipe['unit_denominator'])),recipe['factors'])
            same(polynomial(recipe['polynomial']),value,'literal original factor product differs')
            same(raw[index],value,'signed factors differ from original raw polynomial')
        same(pair(r['compact_fraction']),compact[kind],'compact fraction representative differs')
        left=product(raw[0],compact[kind][1]);right=product(compact[kind][0],raw[1])
        same(left,right,'exact born coefficient cross product differs')
        same(polynomial(r['original_numerator_times_compact_denominator']),left,'stored left born cross product differs')
        same(polynomial(r['compact_numerator_times_original_denominator']),right,'stored right born cross product differs')
    return dict(original_coordinates=11,original_nonzero_signed_pairs=9,
        unique_fraction_cross_product_comparisons=3,original_signed_factor_products=6,
        actual_quantum_outside_factor_comparisons=5,actual_outside_product_comparisons=1)


def main():
    path=OUT/'actual_born_physical_C11_original_compact_comparison.json'
    raw=path.read_bytes();data=json.loads(raw)
    p=Path(data['source']['path']);original_raw=p.read_bytes()
    same(hashlib.sha256(original_raw).hexdigest(),data['source']['sha256'],'frozen born source pin changed')
    source=json.loads(original_raw);counts=check(data,source)
    rejected=0
    for kind in range(3):
        changed=copy.deepcopy(data)
        r=changed['comparisons3'][kind]['original_numerator_factor_recipe']
        r['unit_numerator']=str(-int(r['unit_numerator']))
        try:check(changed,source)
        except ValueError:rejected+=1
        else:raise ValueError('corrupted original factor sign accepted')
    changed=copy.deepcopy(data)
    changed['actual_quantum_outside_factor_images']['edge_color']['numerator'][0][0][0]-=1
    try:check(changed,source)
    except ValueError:rejected+=1
    else:raise ValueError('omitted incident edge v accepted')
    report=dict(schema='actual.born.physical.color.original11.independent.integer.readback.v1',
        source=dict(path=str(path),sha256=hashlib.sha256(raw).hexdigest(),bytes=len(raw)),**counts,
        rejected_mutations=rejected,independent_polynomial_parser_and_arithmetic=True,
        exact_characteristic_zero_coefficients=True,kernel_original_fraction_binding_complete=False,ann_all_proved=False)
    destination=path.with_name(path.stem+'_independent_readback.json')
    if destination.exists():
        same(json.loads(destination.read_text()),report,'preserve completed born color readback')
    else:
        destination.write_text(json.dumps(report,indent=2)+'\n')
    print(json.dumps(report),flush=True)


if __name__=='__main__':
    main()

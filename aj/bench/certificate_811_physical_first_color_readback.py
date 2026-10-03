"""Independent integer readback of the three original first color fractions."""
import copy
import hashlib
import json
from fractions import Fraction
from pathlib import Path

ROOT=Path(__file__).resolve().parents[2]
OUT=ROOT/'out/holonomic_source/parallel_811'
ONE={(0,0,0,0):Fraction(1)}


def parse(raw,dim=4):
    out={}
    for ex,a,b in raw:
        if len(ex)!=dim or any(type(i) is not int or i<0 for i in ex) or tuple(ex) in out:
            raise ValueError('original first color polynomial indices differ')
        c=Fraction(int(a),int(b))
        if not c:raise ValueError('original first color polynomial contains zero term')
        out[tuple(ex)]=c
    return out
def add(a,b):
    out=dict(a)
    for ex,c in b.items():
        out[ex]=out.get(ex,Fraction(0))+c
        if not out[ex]:del out[ex]
    return out
def product(a,b):
    out={}
    for ex,c in a.items():
        for ey,d in b.items():
            key=tuple(x+y for x,y in zip(ex,ey));out[key]=out.get(key,Fraction(0))+c*d
            if not out[key]:del out[key]
    return out
def pair(raw):return parse(raw['numerator']),parse(raw['denominator'])
def equal(a,b):return product(a[0],b[1])==product(b[0],a[1])
def multiply(a,b):return product(a[0],b[0]),product(a[1],b[1])
def same(a,b,why):
    if a!=b:raise ValueError(why)
def unit(**kw):return {tuple(kw.get(x,0) for x in ['v','N','Y','Z']):Fraction(1)}
def difference(a,b):return add(a,{ex:-c for ex,c in b.items()})
def flatten_nested(raw):
    def polynomial(rows):
        result=({},ONE)
        for r in rows:
            c=r['coefficient']
            def lift(p):return {(a,b,0,z):v for (a,b,z),v in parse(p,3).items()}
            num=product(lift(c['numerator']),unit(Y=r['integrated_index_power']));den=lift(c['denominator'])
            result=(add(product(result[0],den),product(num,result[1])),product(result[1],den))
        return result
    n=polynomial(raw['numerator']);d=polynomial(raw['denominator'])
    return product(n[0],d[1]),product(n[1],d[0])


def compare(data,source):
    same(data['variables'],['v','N','Y','Z'],'first color literal variable ordering differs')
    same(data['original_first_C44_sparse36'],source['original_first_C44_row0_nested'],'original signed nested pairs differ from pinned source')
    original=dict(source['original_first_C44_row0_nested']);pattern=[0,1,0,1,0,1,None,0,1,None]
    same(data['compact_scalar_support_pattern'],pattern,'actual source group ordering differs')
    eY=(difference(unit(v=2,N=2),unit(Y=1)),difference(unit(v=4,N=2,Y=1),ONE))
    eZ=(difference(unit(v=2,N=2),unit(Z=1)),difference(unit(v=4,N=2,Z=1),ONE))
    T=difference(unit(v=4,N=2),ONE);C=difference(unit(v=6,N=4),ONE);B=difference(unit(v=2),ONE);A=difference(unit(v=2,N=2),ONE)
    c0=({(0,0,0,0):Fraction(-1)},unit(v=4,N=2));c1=(C,unit(v=8,N=4))
    remaining=multiply(multiply((A,product(unit(v=2,N=4),T)),eY),eZ)
    child=multiply(multiply((product(B,A),product(product(unit(v=1,N=2),T),C)),eY),eZ)
    for name,expected in [('colorEdgeY',eY),('colorEdgeZ',eZ),('c0',c0),('c1',c1),('remainingColor',remaining),('commonChild',child)]:
        same(pair(data['compact_definitions'][name]),expected,'literal actual compact formula differs: '+name)
    compact=[multiply(remaining,c0),multiply(remaining,c1),child];mapping=[]
    for col in range(44):
        kind=pattern[col//4] if col<40 else 2
        if kind is None:
            if col in original:raise ValueError('original zero group has nonzero coefficient')
            continue
        if col not in original or not equal(flatten_nested(original[col]),compact[kind]):
            raise ValueError('original actual first source coefficient differs')
        mapping.append([col,kind])
    same(mapping,data['exact_original36_to_compact3_map'],'original source coefficient36-pointer map differs')
    same([r['kind'] for r in data['comparisons3']],[0,1,2],'three unique original coefficient order differs')
    for r in data['comparisons3']:
        col=r['original_column'];kind=r['kind'];raw=flatten_nested(original[col])
        same(r['original_nested_fraction'],original[col],'original unique signed nested pair differs')
        same(pair(r['original_uncanceled_flat_fraction']),raw,'independent original nested polynomial flattening differs')
        same(pair(r['compact_fraction']),compact[kind],'independent compact target fraction differs')
        left=product(raw[0],compact[kind][1]);right=product(compact[kind][0],raw[1])
        same(left,right,'independent original compact polynomial cross-product differs')
        same(parse(r['original_numerator_times_compact_denominator']),left,'literal original cross product differs')
        same(parse(r['compact_numerator_times_original_denominator']),right,'literal compact cross product differs')
    return dict(original_coordinate_comparisons=44,original_nonzero_signed_pairs=36,
                unique_integer_polynomial_cross_product_comparisons=3,original_zero_coordinates=8)


def main():
    path=OUT/'actual_physical_first_C44_original_compact_comparison.json';raw=path.read_bytes();data=json.loads(raw)
    p=Path(data['source']['path']);source_raw=p.read_bytes()
    same(hashlib.sha256(source_raw).hexdigest(),data['source']['sha256'],'frozen original first color source pin changed')
    source=json.loads(source_raw);counts=compare(data,source);rejected=0
    for i in range(3):
        changed=copy.deepcopy(data);t=changed['comparisons3'][i]['original_uncanceled_flat_fraction']['numerator'][0]
        t[1]=str(int(t[1])+(1 if int(t[1])>0 else -1))
        try:compare(changed,source)
        except ValueError:rejected+=1
        else:raise ValueError('corrupted signed original coefficient accepted')
    result=dict(schema='actual.physical.first.color.original44.independent.integer.readback.v1',
        source=dict(path=str(path),sha256=hashlib.sha256(raw).hexdigest(),bytes=len(raw)),**counts,
        rejected_original_coefficient_mutations=rejected,independent_source_polynomial_parser_and_arithmetic=True,
        exact_characteristic_zero_coefficient_comparison=True,kernel_original_fraction_binding_complete=False,ann_all_proved=False)
    destination=path.with_name(path.stem+'_independent_readback.json')
    if destination.exists():same(json.loads(destination.read_text()),result,'preserve completed original first color reader')
    else:destination.write_text(json.dumps(result,indent=2)+'\n')
    print(json.dumps(result),flush=True)


if __name__=='__main__':main()

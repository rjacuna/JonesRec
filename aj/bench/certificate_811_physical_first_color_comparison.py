"""Pure-Python exact original firstC44 physical row / actual source comparison."""
import hashlib
import json
from fractions import Fraction
from pathlib import Path

ROOT=Path(__file__).resolve().parents[2]
OUT=ROOT/'out/holonomic_source/parallel_811'
PIN='2a4a41326cd5c818d0a5349861be2ad3ca4d738de9db27e07d4fdca7de4dd6ff'
ONE={(0,0,0,0):Fraction(1)}
ZERO=({},ONE)


def add(a,b):
    out=dict(a)
    for e,c in b.items():
        out[e]=out.get(e,Fraction(0))+c
        if not out[e]:del out[e]
    return out
def mul(a,b):
    out={}
    for e,c in a.items():
        for f,d in b.items():
            key=tuple(x+y for x,y in zip(e,f));out[key]=out.get(key,Fraction(0))+c*d
            if not out[key]:del out[key]
    return out
def neg(a):return {e:-c for e,c in a.items()}
def pairadd(a,b):return add(mul(a[0],b[1]),mul(b[0],a[1])),mul(a[1],b[1])
def pairmul(a,b):return mul(a[0],b[0]),mul(a[1],b[1])
def same(a,b,why):
    if a!=b:raise ValueError(why)
def equal(a,b):return mul(a[0],b[1])==mul(a[1],b[0])
def mon(v=0,N=0,Y=0,Z=0):return {(v,N,Y,Z):Fraction(1)}
def encode(a):return [[list(e),str(c.numerator),str(c.denominator)] for e,c in sorted(a.items())]
def encoded_pair(a):return dict(numerator=encode(a[0]),denominator=encode(a[1]))
def parse_coefficient(raw):
    out={}
    for ex,a,b in raw:
        if len(ex)!=3 or any(type(x) is not int or x<0 for x in ex):raise ValueError('original nested coefficient variables differ')
        e=(ex[0],ex[1],0,ex[2]);c=Fraction(int(a),int(b))
        if e in out or not c:raise ValueError('original nested coefficient duplicate/zero')
        out[e]=c
    return out
def nested_polynomial(parts):
    out=ZERO
    for r in parts:
        c=r['coefficient'];pair=(parse_coefficient(c['numerator']),parse_coefficient(c['denominator']))
        out=pairadd(out,pairmul(pair,(mon(Y=r['integrated_index_power']),ONE)))
    return out
def original_pair(raw):
    n=nested_polynomial(raw['numerator']);d=nested_polynomial(raw['denominator'])
    return mul(n[0],d[1]),mul(n[1],d[0])


def main():
    path=OUT/'actual_physical_e0_pullback_char0_recipe.json';raw=path.read_bytes()
    same(hashlib.sha256(raw).hexdigest(),PIN,'frozen generic physical source pin differs')
    source=json.loads(raw);original=dict(source['original_first_C44_row0_nested'])
    one=ONE;a=add(mon(v=2,N=2),neg(one));T=add(mon(v=4,N=2),neg(one));C=add(mon(v=6,N=4),neg(one));B=add(mon(v=2),neg(one))
    edgeY=(add(mon(v=2,N=2),neg(mon(Y=1))),add(mon(v=4,N=2,Y=1),neg(one)))
    edgeZ=(add(mon(v=2,N=2),neg(mon(Z=1))),add(mon(v=4,N=2,Z=1),neg(one)))
    c0=(neg(one),mon(v=4,N=2));c1=(C,mon(v=8,N=4))
    remaining=pairmul(pairmul((a,mul(mon(v=2,N=4),T)),edgeY),edgeZ)
    child=pairmul(pairmul((mul(B,a),mul(mul(mon(v=1,N=2),T),C)),edgeY),edgeZ)
    compact=[pairmul(remaining,c0),pairmul(remaining,c1),child]
    pattern=[0,1,0,1,0,1,None,0,1,None]
    entries=[];representatives={}
    for column in range(44):
        kind=pattern[column//4] if column<40 else 2
        if kind is None:
            if column in original:raise ValueError('original firstC44 has a nonzero omitted source group')
            continue
        if column not in original:raise ValueError('original firstC44 omits an actual source coefficient')
        old=original_pair(original[column])
        if not equal(old,compact[kind]):raise ValueError('original firstC44 differs from genuine physical first source row')
        if kind not in representatives:representatives[kind]=(column,old,original[column])
        entries.append([column,kind])
    if len(entries)!=36 or len(representatives)!=3:raise ValueError('original source pattern/count differs')
    comparisons=[]
    for kind,(column,old,nested) in sorted(representatives.items()):
        left=mul(old[0],compact[kind][1]);right=mul(compact[kind][0],old[1]);same(left,right,'exact signed numerator cross product differs')
        comparisons.append(dict(kind=kind,original_column=column,original_nested_fraction=nested,
            original_uncanceled_flat_fraction=encoded_pair(old),compact_fraction=encoded_pair(compact[kind]),
            original_numerator_times_compact_denominator=encode(left),compact_numerator_times_original_denominator=encode(right)))
    result=dict(schema='actual.physical.first.color.original44.comparison.v1',variables=['v','N','Y','Z'],
        source=dict(path=str(path),sha256=PIN,bytes=len(raw)),actual_source_kernel_checkpoint='cf8efbc',
        actual_source_theorem='PhysicalFirstBorn811.actual_first_source_row',
        compact_definitions=dict(colorEdgeY=encoded_pair(edgeY),colorEdgeZ=encoded_pair(edgeZ),
            c0=encoded_pair(c0),c1=encoded_pair(c1),remainingColor=encoded_pair(remaining),commonChild=encoded_pair(child)),
        compact_formulas=dict(remainingColor='v^(-2)*N^(-4)*(v^2*N^2-1)/(v^4*N^2-1)*colorEdge(Y)*colorEdge(Z)',
            commonChild='v^(-1)*N^(-2)*(v^2-1)*(v^2*N^2-1)/((v^4*N^2-1)*(v^6*N^4-1))*colorEdge(Y)*colorEdge(Z)'),
        original_first_C44_sparse36=source['original_first_C44_row0_nested'],compact_scalar_support_pattern=pattern,
        exact_original36_to_compact3_map=entries,comparisons3=comparisons,original_zero_source_columns=[24,25,26,27,36,37,38,39],
        exact_QQ_cross_product_comparisons=3,original_all44_coordinate_comparisons=44,
        original_signed_nested_pairs_preserved=True,original_preproduct_guard_sources=source['sources'],
        natural_scope='Field/QGeneric v; N=v^n,Y=(v^k2)^2,Z=(v^k3)^2, k2<=n,k3<=n; retain all original guards',
        exact_characteristic_zero_coefficients=True,kernel_original_fraction_binding_complete=False,
        second_index_finite_primitive_source_binding_complete=False,ann_all_proved=False)
    destination=OUT/'actual_physical_first_C44_original_compact_comparison.json'
    if destination.exists():same(json.loads(destination.read_text()),result,'preserve completed original first color comparison')
    else:destination.write_text(json.dumps(result,separators=(',',':'))+'\n')
    print(json.dumps(dict(artifact=dict(path=str(destination),sha256=hashlib.sha256(destination.read_bytes()).hexdigest(),bytes=destination.stat().st_size),
                         signed_fraction_comparisons=3,original_coordinate_comparisons=44,original_nonzero=36)),flush=True)


if __name__=='__main__':main()

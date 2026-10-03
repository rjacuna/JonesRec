"""Literal small cancellation products for three original first C44 pairs."""
import hashlib
import json
from pathlib import Path

from certificate_811_physical_first_color_comparison import (
    OUT, ONE, Fraction, add, mul, neg, mon, encode, same,
)

PIN = 'd17e774d81c46551ef348cd25410d6bc05e1d0cc70d32533d0cae4b0746f90a5'


def parse(raw):
    result = {}
    for e,a,b in raw:
        if len(e)!=4 or any(type(x) is not int or x<0 for x in e) or tuple(e) in result:
            raise ValueError('first color product polynomial indices differ')
        c=Fraction(int(a),int(b))
        if not c:
            raise ValueError('zero first color product coefficient')
        result[tuple(e)]=c
    return result


def main():
    source_path=OUT/'actual_physical_first_C44_original_compact_comparison.json'
    raw=source_path.read_bytes()
    same(hashlib.sha256(raw).hexdigest(),PIN,'original first color comparison pin differs')
    source=json.loads(raw)
    factors=dict(v=mon(v=1),N=mon(N=1),T=add(mon(v=4,N=2),neg(ONE)),
        C=add(mon(v=6,N=4),neg(ONE)),MZ=add(mon(v=4,N=2,Z=1),neg(ONE)))
    recipes=[[['v',12],['N',8],['T',1],['MZ',1]],
             [['v',16],['N',10],['T',1],['MZ',1]],
             [['v',7],['N',4],['T',1],['C',1],['MZ',1]]]
    products=[]
    for r,fs in zip(source['comparisons3'],recipes):
        quotient=ONE
        for name,power in fs:
            for _ in range(power):
                quotient=mul(quotient,factors[name])
        original=r['original_uncanceled_flat_fraction'];compact=r['compact_fraction']
        rec=dict(kind=r['kind'],original_column=r['original_column'],
            original_uncanceled_flat_fraction=original,compact_fraction=compact,
            cancellation_quotient=dict(unit_numerator='1',unit_denominator='1',
                factors=fs,polynomial=encode(quotient)))
        for part in ['numerator','denominator']:
            p=mul(parse(compact[part]),quotient)
            same(p,parse(original[part]),'original first color exact cancellation product differs')
            rec['compact_'+part+'_times_quotient']=encode(p)
        products.append(rec)
    result=dict(schema='actual.physical.first.color.original44.cancellation.products.v1',
        variables=['v','N','Y','Z'],source=dict(path=str(source_path),sha256=PIN,bytes=len(raw)),
        original_physical_e0_source_pin=source['source'],
        original36_pointer_map=source['exact_original36_to_compact3_map'],
        named_factors={name:encode(p) for name,p in factors.items()},products3=products,
        exact_integer_polynomial_products=6,
        natural_guard_atoms=['v','N','T','C','MZ'],
        natural_scope='N=v^n,Z=(v^k3)^2; n,k3 natural; original first-color scope additionally k2,k3<=n',
        original_signed_raw_pairs_retained=True,original_preproduct_guard_sources=source['original_preproduct_guard_sources'],
        kernel_original_fraction_binding_complete=False,ann_all_proved=False)
    destination=OUT/'actual_physical_first_C44_original_cancellation_products.json'
    if destination.exists():
        same(json.loads(destination.read_text()),result,'preserve completed first color cancellation products')
    else:
        destination.write_text(json.dumps(result,separators=(',',':'))+'\n')
    print(json.dumps(dict(artifact=dict(path=str(destination),sha256=hashlib.sha256(destination.read_bytes()).hexdigest(),
        bytes=destination.stat().st_size),exact_integer_products=6)),flush=True)


if __name__=='__main__':
    main()

"""Small exact integer common sums for the original terminal12 role contractions."""
import hashlib
import json
from pathlib import Path
from sage.all import QQ,PolynomialRing

ROOT=Path(__file__).resolve().parents[2];OUT=ROOT/'out/holonomic_source/parallel_811'
PIN='02c5cf2df8776d3ed61a4ef0f822aeb305761f04c2cafe6a94723a7857e78b0c'


def main():
    path=OUT/'actual_physical_e0_second_terminal_coefficient12.json';raw=path.read_bytes()
    if hashlib.sha256(raw).hexdigest()!=PIN:raise ValueError('immutable terminal12 recipe changed')
    dest=OUT/'actual_physical_e0_second_terminal_coefficient12_common.json'
    if dest.exists():raise ValueError('preserve exact terminal common witness')
    data=json.loads(raw);P=PolynomialRing(QQ,['v','N','Y','Z']);K=P.fraction_field();v,N,Y,Z=P.gens()
    def poly(rows):return sum((QQ(a)/QQ(b)*v**e[0]*N**e[1]*Y**e[2]*Z**e[3] for e,a,b in rows),P(0))
    def pair(r):return K(poly(r['numerator']))/poly(r['denominator'])
    polys=[];ids={}
    def pid(p):
        p=P(p)
        if any(c.denominator()!=1 for c in p.coefficients()):raise ValueError('nonintegral shared terminal witness')
        if p not in ids:ids[p]=len(polys);polys.append(p)
        return ids[p]
    sums=[]
    for r in data['comparisons12']:
        for role in r['signed_contracted_roles4'][:3]:
            target=pair(role['generic_fraction'])
            records=[(i,pair(t['reduced_generic_fraction'])) for i,t in enumerate(r['original_sparse_products']) if t['role']==role['role']]
            D=P(target.denominator())
            for _,f in records:D=D.lcm(P(f.denominator()))
            terms=[];total=P(0)
            for i,f in records:
                q,rem=D.quo_rem(P(f.denominator()))
                if rem:raise ArithmeticError('original role common quotient is not polynomial')
                n=f.numerator()*q;total+=n
                terms.append(dict(original_product_index=i,numerator=pid(f.numerator()),denominator=pid(f.denominator()),common_quotient=pid(q),cleared_numerator=pid(n)))
            qt,rem=D.quo_rem(P(target.denominator()))
            if rem or total!=target.numerator()*qt:raise ArithmeticError('original role signed cleared sum differs')
            sums.append(dict(column=r['column'],role=role['role'],terms=terms,common_denominator=pid(D),
                target_numerator=pid(target.numerator()),target_denominator=pid(target.denominator()),target_quotient=pid(qt),target_cleared_numerator=pid(total)))
    def enc(p):return [[list(map(int,e)),str(c.numerator()),'1'] for e,c in sorted(p.dict().items())]
    result=dict(schema='actual.physical.e0.second.terminal.coefficient12.common.integer.v1',
        source=dict(path=str(path),sha256=PIN,bytes=len(raw)),variables=data['variables'],integer_polynomial_catalog=[enc(p) for p in polys],
        original_role_sums36=sums,exact_original_generic_role_sums=True,raw_M2_endpoint_evaluated=False,ann_all_proved=False)
    temp=dest.with_suffix('.json.tmp');temp.write_text(json.dumps(result,separators=(',',':'))+'\n');temp.replace(dest)
    b=dest.read_bytes();print(json.dumps(dict(artifact=dict(path=str(dest),sha256=hashlib.sha256(b).hexdigest(),bytes=len(b)),
        original_role_sums=len(sums),integer_polynomials=len(polys),maximum_polynomial_terms=max(len(p.dict()) for p in polys))),flush=True)


if __name__=='__main__':main()

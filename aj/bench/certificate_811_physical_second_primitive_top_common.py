"""Shared integer denominator witnesses for the tiny canonical-top sidecar."""
import hashlib
import json
from pathlib import Path
from sage.all import QQ,ZZ,PolynomialRing

ROOT=Path(__file__).resolve().parents[2];OUT=ROOT/'out/holonomic_source/parallel_811'
PINS={
 'actual_physical_e0_second_primitive_canonical_top.json':'37de560bdd7454113bf78e965d0109abc3706dbe7bd8d82c5cf5f9a0a4e9d5df',
 'actual_integrated_terminal_constraint.json':'a4f40d477c5be2f0784a8ed574e89a7f4e82ef6c2d9f89a19846357b78a13432'}


def main():
    destination=OUT/'actual_physical_e0_second_primitive_canonical_top_common_v2.json'
    if destination.exists():raise ValueError('preserve completed canonical top common witnesses')
    data={};sources=[]
    for name,pin in PINS.items():
        p=OUT/name;b=p.read_bytes()
        if hashlib.sha256(b).hexdigest()!=pin:raise ValueError('immutable canonical top source changed')
        sources.append(dict(path=str(p),sha256=pin,bytes=len(b)));data[name]=json.loads(b)
    base=data['actual_physical_e0_second_primitive_canonical_top.json'];et=data['actual_integrated_terminal_constraint.json']['physical44_embedding']['entries']
    P=PolynomialRing(QQ,['v','N','Y','Z']);K=P.fraction_field();v,N,Y,Z=P.gens()
    def poly(rows):
        return sum((QQ(a)/QQ(b)*v**e[0]*N**e[1]*Y**e[2]*Z**e[3] for e,a,b in rows),P(0))
    def pair(r):return K(poly(r['numerator']))/poly(r['denominator'])
    def encode(p):
        if any(c.denominator()!=1 for c in P(p).coefficients()):raise ValueError('integer top witness has a noninteger coefficient')
        return [[list(map(int,e)),str(c.numerator()),'1'] for e,c in sorted(P(p).dict().items())]
    polys=[];pids={};fractions=[];fids={}
    def pid(p):
        p=P(p)
        if p not in pids:pids[p]=len(polys);polys.append(p)
        return pids[p]
    def fid(f):
        f=K(f)
        # Equal field elements can retain different unreduced fraction pairs.
        # Common quotients bind this exact pair, so dedup only by both literal
        # polynomials, never by semantic fraction-field equality/hash.
        key=(f.numerator(),f.denominator())
        if key not in fids:
            fids[key]=len(fractions);fractions.append(dict(numerator=pid(f.numerator()),denominator=pid(f.denominator())))
        return fids[key]
    def primitive(p):
        p=P(p);multiple=ZZ(1)
        for c in p.coefficients():multiple=multiple.lcm(c.denominator())
        q=p*multiple;content=ZZ(0)
        for c in q.coefficients():content=content.gcd(ZZ(c))
        q/=content
        return -q if q.leading_coefficient()<0 else q
    def factor_list(p):return [(primitive(f),int(m)) for f,m in P(p).factor()]
    def at(f,point):
        f=K(f);d=f.denominator()(v,N,point,Z)
        if not d:raise ArithmeticError('common recipe must not evaluate singular M2 alone')
        return K(f.numerator()(v,N,point,Z))/d
    def sum_certificate(terms,target):
        target=K(target);maxpowers={}
        for record,f in terms+[(None,target)]:
            for atom,m in factor_list(f.denominator()):maxpowers[atom]=max(maxpowers.get(atom,0),m)
        D=P(1)
        for atom,m in maxpowers.items():D*=atom**m
        cleared=P(0);records=[]
        for record,f in terms:
            q,rem=D.quo_rem(f.denominator())
            if rem:raise ArithmeticError('top shared denominator quotient not polynomial')
            numerator=f.numerator()*q;cleared+=numerator
            records.append(dict(**record,fraction_id=fid(f),common_denominator_quotient=pid(q),cleared_numerator=pid(numerator)))
        qt,rem=D.quo_rem(target.denominator())
        if rem or cleared!=target.numerator()*qt:raise ArithmeticError('exact canonical top finite numerator sum differs')
        return dict(terms=records,target_fraction=fid(target),common_denominator=pid(D),target_quotient=pid(qt),
            target_cleared_numerator=pid(target.numerator()*qt),
            exact_common_denominator_factor_recipe=dict(unit_numerator='1',unit_denominator='1',
                factors=[[pid(a),m] for a,m in sorted(maxpowers.items(),key=lambda x:json.dumps(encode(x[0])))]),
            signed_cleared_difference_zero=True)
    products=base['original_shifted_F_M_sparse_products86'];flux=dict(base['original_F44_sparse32']);mask=base['future_surviving_source44_mask']
    eta=pair(base['compact_top_factor']);future={r['id']:pair(r['future_quotient_fraction']) for r in base['original_nested_F14']}
    comparisons=[]
    for r in base['canonical_top12_comparisons']:
        c=r['column'];generic=[];regularized=[]
        for i,t in enumerate(products):
            j=t['source_column'];e=pair(et[j][c])
            if not e:continue
            f=pair(t['signed_reduced_fraction'])*e
            generic.append((dict(product86_index=i,Et_row=j,Et_column=c),f))
        for j in mask:
            if j not in flux:continue
            e=at(pair(et[j][c]),N**2)
            if not e:continue
            f=eta*future[flux[j]]*e
            regularized.append((dict(F44_column=j,F_catalog_id=flux[j],Et_row=j,Et_column=c),f))
        comparisons.append(dict(column=c,
            original_generic_contraction=sum_certificate(generic,pair(r['original_contracted_before_evaluation_fraction'])),
            regularized_future_endpoint=sum_certificate(regularized,pair(r['regularized_future_mask_Et_fraction']))))
    result=dict(schema='actual.physical.e0.second.primitive.canonical.top.common.integer.v2',sources=sources,
        variables=['v','N','Y','Z'],polynomial_catalog=[encode(p) for p in polys],fraction_catalog=fractions,
        comparisons12=comparisons,original_generic_contract_before_evaluation=True,
        primitive_future_endpoint_regularized_first=True,actual_new_second_color_face_separate=True,
        canonical_top_kernel_binding_complete=False,source_zero_or_Ann_assumption_used=False,ann_all_proved=False)
    result['literal_fraction_pair_deduplication']=True
    temp=destination.with_name(destination.stem+'_writing.json');temp.write_text(json.dumps(result,separators=(',',':'))+'\n')
    if json.loads(temp.read_text())!=result:raise ValueError('atomic common top readback failed')
    temp.replace(destination);b=destination.read_bytes()
    print(json.dumps(dict(artifact=dict(path=str(destination),sha256=hashlib.sha256(b).hexdigest(),bytes=len(b)),
        generic_products=sum(len(r['original_generic_contraction']['terms']) for r in comparisons),
        regularized_products=sum(len(r['regularized_future_endpoint']['terms']) for r in comparisons),
        polynomial_count=len(polys),maximum_polynomial_terms=max(len(p.dict()) for p in polys),ann_all_proved=False)),flush=True)


if __name__=='__main__':main()

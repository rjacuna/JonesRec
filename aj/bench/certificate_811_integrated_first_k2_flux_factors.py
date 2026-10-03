"""Exact original first-K2 bs=D*c with endpoint-safe supported mask.

The literal first incident0/5 scalar fluxes support[0,1]/[2]. Canceled c
covers the first upper endpoint while every original bs/b guard is retained.
"""
import hashlib,json,sys,time
from pathlib import Path
ROOT=Path(__file__).resolve().parents[2]
sys.path[:0]=[str(ROOT/'aj'),str(ROOT/'aj/bench')]
from sage.all import QQ,PolynomialRing
from certificate_811_local import OUT


def main():
    start=time.perf_counter();source=OUT/'fullincident_boundary13_source_bindings.json';recipe=OUT/'actual_integrated_first_k2_two_incident_recipe.json'
    if hashlib.sha256(recipe.read_bytes()).hexdigest()!='8e2d19463e56c84cb7a4aa00b662050a220f70dfa496216bf86107667f58f8e1':raise ArithmeticError('immutable two-incident original flux recipe changed')
    data=json.loads(source.read_text());P=PolynomialRing(QQ,['v','N','X1','X2','X3']);G=P.fraction_field();v,N,X,Y,Z=map(G,P.gens())
    def polynomial(xs):return P({tuple(map(int,e)):QQ(a)/QQ(b) for e,a,b in xs})
    def decode(pair):return G(polynomial(pair['numerator']))/polynomial(pair['denominator'])
    def terms(p):return [[list(map(int,e)),str(c.numerator()),str(c.denominator())] for e,c in sorted(p.dict().items())]
    def pair(f):return dict(numerator=terms(f.numerator()),denominator=terms(f.denominator()))
    cache={}
    def factor(p):
        if p not in cache:
            fs=p.factor();unit=QQ(fs.unit());rebuilt=P(unit);records=[]
            for a,m in fs:
                rebuilt*=a**m;records.append(dict(polynomial=terms(a),multiplicity=int(m)))
            if rebuilt!=p:raise ArithmeticError('literal first-K2 flux factor product fails')
            cache[p]=dict(unit_numerator=str(unit.numerator()),unit_denominator=str(unit.denominator()),factors=records)
        return cache[p]
    def record(f):return dict(original_fraction=pair(f),numerator_factor_recipe=factor(f.numerator()),denominator_factor_recipe=factor(f.denominator()))
    def endpoint(f):
        den=f.denominator()(v,N,N**2,Y,Z)
        if not den:raise ArithmeticError('canceled first-K2 flux retains a first endpoint pole')
        return G(f.numerator()(v,N,N**2,Y,Z))/den
    D=(v**2*X-1)**2*(N**2-X)*(v**4*N**2*X-1)/(N**2*X**2*(v**2-1)**4)
    records=[];checked=0
    for local in data['records']:
        if local['direction']!=1 or local['basis_index'] not in [0,5]:continue
        expected=[0,1] if local['basis_index']==0 else [2]
        b=list(map(decode,local['flux_vector4']));bs=list(map(decode,local['shifted_flux_row4']))
        if [i for i,f in enumerate(b) if f]!=expected or any(bs[3:]):raise ArithmeticError('original incident first-K2 endpoint defect mask changed')
        supported=[]
        for i in expected:
            c=bs[i]/D
            if bs[i]!=D*c:raise ArithmeticError('exact first-K2 original bs=D*c factor identity fails')
            if G(b[i].numerator()(v,N,v**2*X,Y,Z))/b[i].denominator()(v,N,v**2*X,Y,Z)!=bs[i]:raise ArithmeticError('original first-K2 shifted b does not equal retained bs')
            top=endpoint(c);checked+=1
            supported.append(dict(incident_component=i,original_b=record(b[i]),original_bs=record(bs[i]),
                canceled_c=record(c),c_at_original_first_endpoint=record(top),
                exact_shifted_b_identity=True,exact_original_bs_equals_D_times_c=True,
                original_b_preproduct_guard=terms(b[i].denominator()),original_bs_preproduct_guard=terms(bs[i].denominator()),
                canceled_c_original_endpoint_guard=terms(P(c.denominator()(v,N,N**2,Y,Z)))))
        coefficient_records=[dict(incident_basis_column=i,value=record(decode(f))) for i,f in enumerate(local['coefficient_vector13']) if decode(f)]
        records.append(dict(original_incident_basis_index=local['basis_index'],original_supported_incident_components=expected,
            supported_original_flux_components=supported,original_coefficient13_nonzero=coefficient_records,
            literal_b_component3_is_zero=b[3]==0,literal_bs_component3_is_zero=bs[3]==0,
            literal_c_component3_is_zero=True,actual_first_upper_top_top_defect_is_masked_before_evaluation=True,
            original_guard_reference=local['original_denominator_guards']))
    report=dict(schema='actual.first.k2.original.bs.D.c.endpoint.mask.factors.v1',variables=list(P.variable_names()),
        sources=[dict(path=str(p),sha256=hashlib.sha256(p.read_bytes()).hexdigest()) for p in [source,recipe]],
        original_first_index_weight_D=record(D),original_first_index_weight_quantum_recipe='qn(k1+1)^2*qn(n-k1)*qn(n+k1+2)',
        original_first_index_weight_square_recipe='(v²X1−1)²*(N²−X1)*(v⁴N²X1−1)/(N²X1²*(v²−1)⁴)',
        incident_flux_records=records,exact_supported_bs_D_c_fraction_identities=checked,
        original_raw_preproduct_scope='k1<n and k2<n; every original scalar source/flux/quotient denominator retained',
        canceled_first_endpoint_scope='k1=n, k2<n; canceled c fractions evaluated only after exact bs=D*c identity, with literal component3 zero mask',
        first_upper_source_no_added_born1_correction=True,first_upper_source_reason='actual top-top defect is supported only in first incident component3, which is literally zero in both retained nonzero flux rows',
        characteristic_zero=True,source_finite_box_kernel_binding_complete=False,no_source_or_annihilation_premise=True,ann_all_proved=False,seconds=time.perf_counter()-start)
    path=OUT/'actual_integrated_first_k2_two_incident_flux_factors.json';path.write_text(json.dumps(report,separators=(',',':'))+'\n')
    print(json.dumps(dict(path=str(path),bytes=path.stat().st_size,sha256=hashlib.sha256(path.read_bytes()).hexdigest(),
        exact_bs_D_c_supported_entries=checked,seconds=report['seconds'])),flush=True)


if __name__=='__main__':main()

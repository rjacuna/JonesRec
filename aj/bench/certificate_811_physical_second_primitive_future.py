"""Tiny exact original F14 future quotients and canonical old-terminal12 top.

Regularize the original primitive before its future endpoint. Independently
contract F(v²Y)*M2*Et before setting Y=N²; the genuine new-color second face is
a separate source and is never included in or discarded by this top row.
"""
import argparse
import hashlib
import json
import time
from pathlib import Path
from sage.all import QQ,PolynomialRing

ROOT=Path(__file__).resolve().parents[2];OUT=ROOT/'out/holonomic_source/parallel_811'
PINS={
 'actual_physical_e0_second_primitive_source_schema.json':'92d62eaed88dd0d307fea5c397931b74bd70c3f6bfd5b8e44762c9ba4a3d7d8d',
 'actual_integrated_third_selected_primitive_recipe_char0_rows4.json':'9bc9300c20193cd8c3ba1b8a6ed77e3bdc7bb74167c56d0c6bfba20a9433805e',
 'actual_integrated_terminal_constraint.json':'a4f40d477c5be2f0784a8ed574e89a7f4e82ef6c2d9f89a19846357b78a13432'}


def main():
    ap=argparse.ArgumentParser(description=__doc__);ap.add_argument('--quotients-only',action='store_true')
    args=ap.parse_args();name='actual_physical_e0_second_primitive_future_quotients.json' if args.quotients_only else 'actual_physical_e0_second_primitive_canonical_top.json'
    destination=OUT/name
    if destination.exists():raise ValueError('preserve completed exact future/top recipe')
    started=time.perf_counter();sources=[];original={}
    for name,pin in PINS.items():
        path=OUT/name;b=path.read_bytes()
        if hashlib.sha256(b).hexdigest()!=pin:raise ValueError('original future/top source changed')
        sources.append(dict(path=str(path),sha256=pin,bytes=len(b)));original[name]=json.loads(b)
    schema=original['actual_physical_e0_second_primitive_source_schema.json']
    mdata=original['actual_integrated_third_selected_primitive_recipe_char0_rows4.json']
    etdata=original['actual_integrated_terminal_constraint.json']
    P=PolynomialRing(QQ,['v','N','Y','Z']);K=P.fraction_field();v,N,Y,Z=P.gens()
    def poly(raw,role='literal4'):
        result=P(0)
        for e,a,b in raw:
            if role=='coefficient_Z':e=[e[0],e[1],0,e[2]]
            if len(e)!=4:raise ValueError('original variable dimension differs')
            result+=(QQ(a)/QQ(b))*v**e[0]*N**e[1]*Y**e[2]*Z**e[3]
        return result
    def pair(raw,role='literal4'):return K(poly(raw['numerator'],role))/poly(raw['denominator'],role)
    def encode(p):return [[list(map(int,e)),str(c.numerator()),str(c.denominator())] for e,c in sorted(P(p).dict().items())]
    def fraction(f):
        f=K(f);return dict(numerator=encode(f.numerator()),denominator=encode(f.denominator()))
    def factors(p):
        p=P(p);fac=p.factor()
        if not p:raise ValueError('zero denominator factor recipe')
        return dict(unit_numerator=str(QQ(fac.unit()).numerator()),unit_denominator=str(QQ(fac.unit()).denominator()),
            factors=[dict(polynomial=encode(f),multiplicity=int(m)) for f,m in fac])
    def at(f,value):
        f=K(f);num=f.numerator()(v,N,value,Z);den=f.denominator()(v,N,value,Z)
        if not den:raise ArithmeticError('regularized contraction has an identically zero endpoint denominator')
        return K(num)/den
    original_F=[];quotients=[];future=[];records=[]
    for i,r in enumerate(schema['original_nested_F44_catalog14']):
        parts=[]
        for part in ['numerator','denominator']:
            parts.append(sum((pair(x['coefficient'],'coefficient_Z')*Y**x['integrated_index_power'] for x in r[part]),K(0)))
        f=parts[0]/parts[1];q=f/(Y-v**2*N**2);qnext=at(q,v**2*N**2)
        if (Y-v**2*N**2)*q!=f:raise ArithmeticError('original signed future factor division failed')
        original_F.append(f);quotients.append(q);future.append(qnext)
        records.append(dict(id=i,original_nested_pointer=f'original_nested_F44_catalog14[{i}]',
            original_nested_expression=r,original_flat_fraction=fraction(f),
            regularized_quotient_fraction=fraction(q),future_quotient_fraction=fraction(qnext),
            original_denominator_factor_recipe=factors(f.denominator()),
            quotient_denominator_factor_recipe=factors(q.denominator()),
            future_denominator_factor_recipe=factors(qnext.denominator()),
            signed_factor='Y-v^2*N^2',signed_generic_factor_identity=True))
    mask=[10,11,14,15,30,31,34,35,38,39,42,43]
    # The quantum η from the actual future edge and both top-top channel
    # ratios. Its source proof belongs to PhysicalSecondPrimitiveTop811.
    delta=K(v)-K(v)**(-1)
    qn2=(K(v)**2*N**2-K(v)**(-2)*K(N)**(-2))/delta
    qn1=(v*N-K(v)**(-1)*K(N)**(-1))/delta
    eta=-(1-v**2)*v*N**2*qn2/qn1**2
    compact_eta=K((v**2-1)**2*N**2*(v**2*N**2+1))/(v**2*N**2-1)
    if eta!=compact_eta:raise ArithmeticError('actual future η quantum normalization differs')
    result=dict(schema='actual.physical.e0.second.primitive.future.canonical.top.v1',variables=['v','N','Y','Z'],
        sources=sources,original_nested_F14=records,original_F44_sparse32=schema['original_F44_sparse32'],
        future_surviving_source44_mask=mask,original_variable_roles=dict(nested_coefficient=['v','N','Z'],integrated='Y'),
        signed_future_factor=fraction(Y-v**2*N**2),future_endpoint='Y=v^2*N^2',old_terminal_endpoint='Y=N^2',
        actual_top_factor_quantum='-regularizedGauge(n,n+1)*qn(2n+2)/qn(n+1)^2',
        compact_top_factor=fraction(compact_eta),compact_top_factor_denominator_factors=factors(compact_eta.denominator()),
        exact_quantum_top_factor_rational_comparison=True,original_Et44x12_source=PINS['actual_integrated_terminal_constraint.json'],
        original_Et44x12_key='physical44_embedding',true_new_second_color_face_separate=True,
        singular_M2_endpoint_evaluated=False,canonical_top_generic_comparison_complete=False,
        kernel_coefficient_bindings_complete=False,independent_source_zero_premise=False,ann_all_proved=False)
    if not args.quotients_only:
        flux=dict(schema['original_F44_sparse32']);et=etdata['physical44_embedding']['entries'];E=[[pair(r) for r in row] for row in et]
        shifted=[K(f.numerator()(v,N,v**2*Y,Z))/f.denominator()(v,N,v**2*Y,Z) for f in original_F]
        local=[K(0) for _ in range(44)];products=[]
        for m in schema['selected_original_M2_sparse86']:
            mr=mdata['literal_coefficient_catalog'][m['fraction_id']]['literal_flat_fraction']
            p=shifted[flux[m['row']]]*pair(mr);local[m['column']]+=p
            products.append(dict(source_row=m['row'],source_column=m['column'],F_catalog_id=flux[m['row']],
                M_fraction_id=m['fraction_id'],signed_reduced_fraction=fraction(p)))
        comparisons=[]
        for c in range(12):
            # The contraction is assembled and canceled before either
            # endpoint specialization; M2 alone is never evaluated at n.
            contracted=sum((local[j]*E[j][c] for j in range(44)),K(0));canonical=at(contracted,N**2)
            regularized=compact_eta*sum((future[flux[j]]*E[j][c] for j in mask if j in flux),K(0))
            regularized=at(regularized,N**2)
            difference=canonical-regularized
            comparisons.append(dict(column=c,original_contracted_before_evaluation_fraction=fraction(contracted),
                canonical_top_fraction=fraction(canonical),regularized_future_mask_Et_fraction=fraction(regularized),
                exact_difference_fraction=fraction(difference),equal=difference==0,
                canonical_denominator_factor_recipe=factors(canonical.denominator())))
        result.update(original_shifted_F_M_sparse_products86=products,canonical_top12_comparisons=comparisons,
            canonical_top_generic_comparison_complete=all(r['equal'] for r in comparisons),
            nonzero_canonical_top_columns=[r['column'] for r in comparisons if r['canonical_top_fraction']['numerator']])
    result['seconds']=time.perf_counter()-started
    temporary=destination.with_name(destination.stem+'_writing.json');temporary.write_text(json.dumps(result,separators=(',',':'))+'\n')
    if json.loads(temporary.read_text())!=result:raise ArithmeticError('atomic future/top readback failed')
    temporary.replace(destination);b=destination.read_bytes()
    print(json.dumps(dict(artifact=dict(path=str(destination),sha256=hashlib.sha256(b).hexdigest(),bytes=len(b)),
        F14_quotients_complete=True,canonical_top_generic_comparison_complete=result['canonical_top_generic_comparison_complete'],
        comparisons=[r['equal'] for r in result.get('canonical_top12_comparisons',[])],seconds=result['seconds'],ann_all_proved=False)),flush=True)


if __name__=='__main__':main()

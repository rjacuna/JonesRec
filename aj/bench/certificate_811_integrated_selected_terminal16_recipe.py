"""Canonical selected-moment upper16 and its exact stable12 defect.

The original shifted primitive is multiplied by M2 and the proved
pointwise44-to16 image before evaluating the terminal index. No stable12
source constraint is assumed. Any remaining poles are exported explicitly.
"""
import argparse,hashlib,json,sys,time
from pathlib import Path
ROOT=Path(__file__).resolve().parents[2]
sys.path[:0]=[str(ROOT/'aj'),str(ROOT/'aj/bench')]
from sage.all import QQ,PolynomialRing,load,matrix,vector,save
from certificate_811_local import OUT


def main():
    ap=argparse.ArgumentParser(description=__doc__);ap.add_argument('--row',type=int,default=3)
    args=ap.parse_args();started=time.perf_counter()
    paths=[OUT/'actual_integrated_third_source_char0.sobj',OUT/'actual_integrated_second_terminal_relations.sobj',OUT/'actual_integrated_terminal_constraint.sobj']
    third,point,stable=[load(str(p)) for p in paths]
    M=third['original_second44_connection'];L=M.base_ring();R=L.ring();K=R.base_ring()
    v,N,Z=map(K,K.ring().gens());Y=R.gen();q=v**2;e=N**2
    def face(f):
        def poly(p):return sum((K(c)*v**a*N**b*Z**z for (a,b,y,z),c in p.dict().items()),K(0))
        if any(y for p in [f.numerator(),f.denominator()] for a,b,y,z in p.dict()):
            raise ArithmeticError('pointwise terminal image retains second-index dependence')
        return poly(f.numerator())/poly(f.denominator())
    E=point['physical44_embedding'].apply_map(face).change_ring(K)
    stage=stable['stages'][0];Q=stage['elimination_embedding'].apply_map(face).change_ring(K)
    H=stage['generator'].apply_map(face).change_ring(K)
    piv=list(map(int,stage['report']['pivot_columns']));free=[i for i in range(16) if i not in piv]
    if Q.matrix_from_rows(free)!=matrix.identity(K,12) or any((H*Q).list()):
        raise ArithmeticError('original terminal constraint chart is not the retained12 chart')
    flux=third['second_axis_flux44'].row(args.row)
    shifted=flux.apply_map(lambda f:L(f.numerator()(q*Y))/f.denominator()(q*Y))
    W=shifted*M*E.change_ring(L)
    compressed=W*Q.change_ring(L);representative=vector(L,16)
    for j,i in enumerate(free):representative[i]=compressed[j]
    multiplier=vector(L,[(W-representative)[i] for i in piv])*H.matrix_from_columns(piv).inverse().change_ring(L)
    if W!=representative+multiplier*H.change_ring(L):
        raise ArithmeticError('original full16 upper defect is not exactly the Hgen4 row span')
    def valuation(p):
        value=0
        while p and not p(e):p,rem=p.quo_rem(R(Y-e));value+=1
        return value
    def at(f):
        if not f.denominator()(e):raise ArithmeticError('canonical contracted terminal fraction has a retained pole')
        return K(f.numerator()(e))/f.denominator()(e)
    pole_orders=[max(0,valuation(f.denominator())-valuation(f.numerator())) if f else 0 for f in W]
    multiplier_poles=[max(0,valuation(f.denominator())-valuation(f.numerator())) if f else 0 for f in multiplier]
    upper12=compressed.apply_map(at)
    if upper12!=third['positive_terminal12_coupling'].row(args.row):
        raise ArithmeticError('stable12 upper differs from the immutable original selected recipe')
    upper16=W.apply_map(at) if not any(pole_orders) else None
    # Keep a portable flat polynomial catalog and exact denominator products.
    P=PolynomialRing(QQ,['v','N','X2','X3']);G=P.fraction_field();vg,Ng,Yg,Zg=map(G,P.gens())
    def scalar(f):
        def poly(p):return sum((G(c)*vg**a*Ng**b*Zg**z for (a,b,z),c in p.dict().items()),G(0))
        return poly(f.numerator())/poly(f.denominator())
    def flat(f):
        def poly(p):return sum((scalar(K(c))*Yg**i for i,c in enumerate(p.list())),G(0))
        return poly(f.numerator())/poly(f.denominator())
    def terms(p):return [[list(map(int,a)),str(c.numerator()),str(c.denominator())] for a,c in sorted(p.dict().items())]
    factors={}
    def pair(f):
        f=G(f);d=f.denominator()
        if d not in factors:
            fact=d.factor();unit=QQ(fact.unit());rebuilt=P(unit);records=[]
            for a,m in fact:rebuilt*=a**m;records.append(dict(polynomial=terms(a),multiplicity=int(m)))
            if rebuilt!=d:raise ArithmeticError('terminal denominator factor recipe fails')
            factors[d]=dict(unit_numerator=str(unit.numerator()),unit_denominator=str(unit.denominator()),factors=records)
        return dict(numerator=terms(f.numerator()),denominator=terms(d),exact_denominator_factor_recipe=factors[d])
    def row_record(row,convert):return [dict(column=i,**pair(convert(f))) for i,f in enumerate(row) if f]
    report=dict(schema='actual.selected.terminal16.contracted.recipe.v1',selected130_row=args.row,
        variables=list(P.variable_names()),sources=[dict(path=str(p),sha256=hashlib.sha256(p.read_bytes()).hexdigest()) for p in paths],
        original_primitive_support=[i for i,f in enumerate(flux) if f],
        original_pointwise_source44_selectors=list(map(int,point['retained_indices'])),
        terminal16_free_columns=free,terminal_constraint_pivot_columns=piv,
        original_canonical_contracted_upper16_before_evaluation=row_record(W,flat),
        original_stable12_compressed_upper_before_evaluation=row_record(compressed,flat),
        original_Hgen4_multiplier_before_evaluation=row_record(multiplier,flat),
        exact_upper16_equals_retained12_representative_plus_multiplier_Hgen4=True,
        terminal_upper16_pole_orders=pole_orders,terminal_Hgen4_multiplier_pole_orders=multiplier_poles,
        full16_upper_regular=not any(pole_orders),
        canonical_upper16_at_terminal=row_record(upper16,scalar) if upper16 is not None else None,
        canonical_upper12_at_terminal=row_record(upper12,scalar),
        upper16_source_kernel_binding_commit='2d74260',stable12_finite_source_constraint_kernel_complete=False,
        contract_before_evaluation=True,original_singular_M2_not_evaluated_separately=True,
        characteristic_zero_coefficient_replay=True,actual_finite_identity_kernel_complete=False,ann_all_proved=False,
        seconds=time.perf_counter()-started)
    stem='actual_integrated_selected_row'+str(args.row)+'_terminal16_recipe_char0';path=OUT/(stem+'.json');sp=OUT/(stem+'.sobj')
    if path.exists() or sp.exists():raise ValueError('preserve immutable selected terminal16 recipe')
    payload=dict(original_upper16=W,compressed_upper12=compressed,Hgen4_multiplier=multiplier,
        Hgen4=H,elimination16x12=Q,upper16_at_terminal=upper16,upper12_at_terminal=upper12,report=report)
    tmp=OUT/(stem+'_writing.sobj');save(payload,str(tmp))
    if load(str(tmp))!=payload:raise ArithmeticError('terminal16 recipe atomic literal readback fails')
    tmp.replace(sp);path.write_text(json.dumps(report,separators=(',',':'))+'\n')
    print(json.dumps(dict(path=str(path),sha256=hashlib.sha256(path.read_bytes()).hexdigest(),bytes=path.stat().st_size,
        full16_upper_regular=report['full16_upper_regular'],upper16_pole_orders=pole_orders,
        multiplier_pole_orders=multiplier_poles,seconds=report['seconds'])),flush=True)


if __name__=='__main__':main()

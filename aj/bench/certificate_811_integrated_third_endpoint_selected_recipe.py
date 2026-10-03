"""Compact original selected-moment recipe for the actual174 third endpoint.

Retain keep130 and literal sparse B rows, all four rational shapes and their
guards, and the true lower32/terminal12 selectors. The born3 finite k2 box
is represented by the unexpanded B*E44 recipe, never an opaque binding.
"""
import hashlib,json,sys,time
from pathlib import Path
ROOT=Path(__file__).resolve().parents[2]
sys.path[:0]=[str(ROOT/'aj'),str(ROOT/'aj/bench')]
from sage.all import QQ,PolynomialRing,load
from certificate_811_local import OUT


def main():
    start=time.perf_counter()
    names=['actual_integrated_second_source_char0_chart.sobj','actual_integrated_third_source_char0.sobj',
           'actual_integrated_third_endpoint_bridge.sobj','actual_integrated_second_lower_relations.sobj',
           'actual_integrated_terminal_constraint.sobj']
    paths=[OUT/name for name in names];chart,source,bridge,lower,terminal=[load(str(p)) for p in paths]
    stable=OUT/'actual_integrated_third_endpoint_bridge.json'
    if hashlib.sha256(stable.read_bytes()).hexdigest()!='b8898f36c85e1f819f34dc15ed7297d18fc94acc6a912923607ac048470233b1':
        raise ArithmeticError('stable actual endpoint source bridge changed')
    B=chart['retained_physical44_basis'];L=B.base_ring();R=L.ring();K=R.base_ring();v,N,Z=map(K,K.ring().gens());Y=R.gen()
    keep=list(map(int,chart['retained_indices']))
    if len(keep)!=130 or len(set(keep))!=130 or any(i<0 or i>=176 for i in keep):
        raise ArithmeticError('immutable actual source keep130 selectors invalid')
    shapes=[L(1),L(1)/(Y-1/(v**4*N**2)),L(1)/(Y-1/v**2),L(1)/(Y-1/v**2)**2]
    P4=PolynomialRing(QQ,['v','N','X2','X3']);G=P4.fraction_field();vg,Ng,Yg,Zg=map(G,P4.gens())
    def coefficient(f):
        def polynomial(p):return sum((G(c)*vg**a*Ng**b*Zg**z for (a,b,z),c in p.dict().items()),G(0))
        return polynomial(f.numerator())/polynomial(f.denominator())
    def flat(f):
        def polynomial(p):return sum((coefficient(K(c))*Yg**i for i,c in enumerate(p.list())),G(0))
        return polynomial(f.numerator())/polynomial(f.denominator())
    def original4(f):
        def polynomial(p):return sum((G(c)*vg**a*Ng**b*Yg**y*Zg**z for (a,b,y,z),c in p.dict().items()),G(0))
        return polynomial(f.numerator())/polynomial(f.denominator())
    def terms(p):return [[list(map(int,e)),str(c.numerator()),str(c.denominator())] for e,c in p.dict().items()]
    def pair(f):return dict(numerator=terms(f.numerator()),denominator=terms(f.denominator()))
    def nested(f):
        def polynomial(p):return [dict(integrated_index_power=i,coefficient=pair(K(c))) for i,c in enumerate(p.list()) if c]
        return dict(numerator=polynomial(f.numerator()),denominator=polynomial(f.denominator()))
    moment_rows=[]
    for row,index in enumerate(keep):
        shape=index//44;physical=index%44;nonzero=[j for j,f in enumerate(B.row(row)) if f]
        if nonzero!=[physical] or B[row,physical]!=shapes[shape]:
            raise ArithmeticError('literal retained B sparse row does not equal its original ambient selector')
        moment_rows.append(dict(quotient130_row=row,original_ambient176_row=index,shape_index=shape,
                                original_source44_column=physical,original_first56_state_column=physical if physical<40 else physical+12,
                                original_nested_fraction_pair=nested(B[row,physical]),literal_flat_fraction_pair=pair(flat(B[row,physical]))))
    E44=bridge['endpoint44_to_born3_source11'];Elo=bridge['endpoint_lower32_to_born3_lower11'];Eup=bridge['endpoint_terminal12_to_born3_terminal11']
    lower_select=list(map(int,lower['retained_indices']));upper_select=list(map(int,terminal['retained_indices']))
    if len(lower_select)!=32 or len(upper_select)!=12:
        raise ArithmeticError('true endpoint source face selectors have wrong dimensions')
    def atY(f,y):
        den=f.denominator()(vg,Ng,y,Zg)
        if not den:raise ArithmeticError('literal endpoint recipe shape guard vanishes identically')
        return G(f.numerator()(vg,Ng,y,Zg))/den
    face_checks=0
    for selectors,A,y in [(lower_select,Elo,G(1)),(upper_select,Eup,Ng**2)]:
        for i,physical in enumerate(selectors):
            for j in range(11):
                if original4(A[i,j])!=atY(original4(E44[physical,j]),y):
                    raise ArithmeticError('literal endpoint lower or terminal row selector differs from stable source bridge')
                face_checks+=1
    # Compare the unexpanded char0 selected B*E recipe with every entry of
    # the independently retained actualn2 endpoint integrand artifact.
    old=bridge['endpoint_quotient130_born3_integrand'];Lf=old.base_ring();Rf=Lf.ring();Kf=Rf.base_ring();F=Kf.ring().base_ring();yf=Rf.gen();vf=F(4);Nf=vf**2
    def fiber4(f):
        def polynomial(p):
            out=Rf(0)
            for (a,b,y,z),c in p.dict().items():
                if z:raise ArithmeticError('endpoint selected-moment recipe retains third-index dependence')
                out+=F(c)*vf**a*Nf**b*yf**y
            return out
        return Lf(polynomial(f.numerator()))/polynomial(f.denominator())
    checked=0
    for row,index in enumerate(keep):
        b=fiber4(flat(shapes[index//44]));physical=index%44
        for j in range(11):
            if b*fiber4(original4(E44[physical,j]))!=old[row,j]:
                raise ArithmeticError('unexpanded B*E endpoint recipe differs from original actualn2 integrand')
            checked+=1
    monomial_denominators=[G(1),vg**4*Ng**2,vg**2,vg**4]
    guard_polynomials=[G(1),vg**4*Ng**2*Yg-1,vg**2*Yg-1,(vg**2*Yg-1)**2]
    shape_records=[]
    for i,f in enumerate(shapes):
        if flat(f)!=monomial_denominators[i]/guard_polynomials[i]:
            raise ArithmeticError('literal shape denominator factor recipe failed')
        shape_records.append(dict(shape_index=i,original_nested_fraction_pair=nested(f),literal_flat_fraction_pair=pair(flat(f)),
                                  exact_monomial_numerator=pair(monomial_denominators[i]),exact_guard_denominator=pair(guard_polynomials[i]),
                                  nonzero_guard_factors=[pair(g) for g in ([vg,Ng,vg**4*Ng**2*Yg-1] if i==1 else [vg,vg**2*Yg-1] if i else [G(1)])],
                                  guard_scope='all n,k2 natural withk2<=n; v transcendental'))
    report=dict(schema='actual.third.endpoint.selected.moment.recipe.char0.v1',variables=['v','N','X2','X3'],
                original_nested_coefficient_variables=['v','N','X3'],original_integrated_index_variable='X2',
                sources=[dict(path=str(p),sha256=hashlib.sha256(p.read_bytes()).hexdigest()) for p in paths+[stable]],
                source_dimensions=[130,32,12],original_keep130=keep,literal_four_shapes=shape_records,
                sparse_original_B130_rows=moment_rows,actual_lower32_retained_source44_selectors=lower_select,
                actual_terminal12_retained_source44_selectors=upper_select,
                born3_selected_original_affine_indices=list(map(int,bridge['born3_selected_affine_indices'])),
                endpoint44_to_born3_source11_artifact_reference=dict(path=str(stable),sha256=hashlib.sha256(stable.read_bytes()).hexdigest(),key='endpoint44_to_born3_source11'),
                unexpanded_endpoint_quotient_recipe='For each retained rowa, sum k2=0..n of shape[keep[a]//44](v,N,v^(2*k2))*E44[keep[a]%44,j](v,N,v^(2*k2))*actualBorn3Invariant11[j](n,k2).',
                unexpanded_lower32_recipe='Select original source44 rows at k2=0 andk3=n; apply the same E44 atX2=1 to actualBorn3Invariant11(n,0).',
                unexpanded_terminal12_recipe='Select original source44 rows at k2=n andk3=n; apply the same E44 atX2=N^2 to actualBorn3Invariant11(n,n).',
                actual_first_child_rows40_to43_map_to_genuine_born3_affine15=True,
                exact_original_B_sparse_row_replays=130,exact_original_shape_factor_replays=4,
                exact_lower_and_terminal_selector_coordinate_replays=face_checks,
                exact_original_actualn2_endpoint_integrand_coordinate_replays=checked,
                expanded_char0_endpoint_matrix_materialized=False,original_source_preproduct_guards_retained=True,
                canonical_singular_third_flux_extension_not_inferred=True,kernel_source_recipe_binding_complete=False,
                source_independence_assumed=False,quotient_target_required_zero_independently=False,ann_all_proved=False,seconds=time.perf_counter()-start)
    path=OUT/'actual_integrated_third_endpoint_selected_recipe_char0.json';path.write_text(json.dumps(report,separators=(',',':'))+'\n')
    print(json.dumps(dict(path=str(path),bytes=path.stat().st_size,sha256=hashlib.sha256(path.read_bytes()).hexdigest(),
                          exact_B_rows=130,exact_face_entries=face_checks,exact_actualn2_endpoint_entries=checked,seconds=report['seconds'])),flush=True)


if __name__=='__main__':main()

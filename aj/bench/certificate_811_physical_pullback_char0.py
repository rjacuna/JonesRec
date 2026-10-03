"""Tiny generic e0 coefficient decomposition with original source recipes.

Only the physical C174 row, its genuine created born box, bare born C11/D11
row0, and the original first C44/second primitive row0 are retained.  Empty
third/born primitives are verified over QQ(v,N), not inferred from two fibers.
This is a coefficient certificate; actual all-index source bindings are debt.
"""
import hashlib
import json
import sys
import time
from pathlib import Path

ROOT=Path(__file__).resolve().parents[2]
sys.path[:0]=[str(ROOT/'aj'),str(ROOT/'aj/bench')]
from sage.all import QQ,PolynomialRing,load
from certificate_811_integrated_augmented_source_relations import origin

OUT=ROOT/'out/holonomic_source/parallel_811'
PIN_C='00f47ca5e4c487cad2f7ef4060f232ae88ada17aa870137802f17cc51b61dd8c'
PIN_E='b8898f36c85e1f819f34dc15ed7297d18fc94acc6a912923607ac048470233b1'
RAW_SHA='519d965781e0b759779bf7441195fb1c772c1f720234c913b773ef84d55c3b41'


def main():
    started=time.perf_counter();destination=OUT/'actual_physical_e0_pullback_char0_recipe.json'
    if destination.exists():raise ValueError('preserve completed generic physical e0 recipe')
    cp=OUT/'actual_integrated_third_color_char0.sobj';ep=OUT/'actual_integrated_third_endpoint_bridge.json'
    bp=OUT/'actual_integrated_born3_color55_char0_recipe.json'
    if origin(cp)['sha256']!=PIN_C or origin(ep)['sha256']!=PIN_E or origin(ROOT/'out/qholo/8_11_ahat.json')['sha256']!=RAW_SHA:
        raise ValueError('original generic physical source pin changed')
    color=load(str(cp));endpoint=json.loads(ep.read_text());born=json.loads(bp.read_text())
    A=PolynomialRing(QQ,['v','N']);F=A.fraction_field();v,N=map(F,A.gens())
    R=PolynomialRing(F,'T');K=R.fraction_field();T=K(R.gen());p=1/(v**4*N**2);u=F(1)/2
    P=PolynomialRing(QQ,['v','N','T']);G=P.fraction_field();vg,Ng,Tg=map(G,P.gens())
    def poly3(terms,shift=False,endpoint4=False):
        out=K(0)
        for ex,a,b in terms:
            if endpoint4 and ex[3]:raise ArithmeticError('actual third endpoint coefficient retains a third index')
            out+=K(QQ(a)/QQ(b))*v**ex[0]*(v*N if shift else N)**ex[1]*T**ex[2]
        return out
    def from_pair(record,shift=False,endpoint4=False):
        return poly3(record['numerator'],shift,endpoint4)/poly3(record['denominator'],shift,endpoint4)
    def from_original3(f):
        def pol(a):return sum((K(c)*v**ex[0]*N**ex[1]*T**ex[2] for ex,c in a.dict().items()),K(0))
        return pol(f.numerator())/pol(f.denominator())
    def at(f,t):
        den=f.denominator()(t)
        if not den:raise ArithmeticError('generic canceled selected point guard fails')
        return F(f.numerator()(t))/den
    def flatten(f):
        def scalar(c):
            def poly(a):return sum((G(co)*vg**ex[0]*Ng**ex[1] for ex,co in a.dict().items()),G(0))
            return poly(c.numerator())/poly(c.denominator())
        def pol(a):return sum((scalar(F(c))*Tg**i for i,c in enumerate(a.list())),G(0))
        return pol(f.numerator())/pol(f.denominator())
    def terms(a):return [[list(map(int,ex)),str(c.numerator()),str(c.denominator())] for ex,c in sorted(a.dict().items())]
    catalog=[];ids={}
    def fraction(f):
        f=flatten(K(f))
        if f not in ids:
            ids[f]=len(catalog);catalog.append(dict(numerator=terms(f.numerator()),denominator=terms(f.denominator())))
        return ids[f]
    def row(raw):return [[int(i),fraction(f)] for i,f in enumerate(raw) if f]
    def decompose(f,points):
        coefficients=[];reconstructed=K(0)
        pol,_=f.numerator().quo_rem(f.denominator())
        if pol.degree()>0:raise ArithmeticError('selected physical readout needs a positive-degree moment')
        c=F(pol[0]);coefficients.append(c);reconstructed+=c
        for t in points:
            c=at(f*(T-t),t);coefficients.append(c);reconstructed+=K(c)/(T-t)
        if f!=reconstructed:raise ArithmeticError('generic e0 zero-flux coefficient decomposition fails')
        return coefficients
    Crow=[from_original3(x) for x in color['coupled_color_transport174'].row(0)]
    coefficients=[decompose(f,[p,u]) for f in Crow]
    main=[K(0)]*1068
    for i,cs in enumerate(coefficients):
        for bank,c in zip([0,1,4],cs):main[bank*174+i]=K(c)
    # Original actual third endpoint coefficient.  It is not silently made1.
    raw_endpoint_row=endpoint['endpoint44_to_born3_source11']['entries'][0]
    if any(r['numerator'] for r in raw_endpoint_row[1:]):raise ArithmeticError('physical endpoint row has unexpected source support')
    created=from_pair(raw_endpoint_row[0],shift=True,endpoint4=True)
    original_bareC=sorted((r for r in born['source']['original_color11_sparse'] if r['row']==0),key=lambda r:r['column'])
    bareC=[K(0)]*11
    for r in original_bareC:bareC[r['column']]=from_pair(r)
    combined=[created*x for x in bareC];borncoeff=[decompose(f,[p]) for f in combined]
    bm=[K(0)]*55
    for i,cs in enumerate(borncoeff):
        for bank,c in zip([0,2],cs):bm[bank*11+i]=K(c)
    top=at(created,v**2*N**2)
    original_D=sorted((r for r in born['source']['original_diagonal_terminal11_sparse'] if r['column']<11),key=lambda r:r['column'])
    D=[K(0)]*11
    for r in original_D:
        x=from_pair(r)
        if x.numerator().degree()>0 or x.denominator().degree()>0:
            raise ArithmeticError('original diagonal endpoint row retains remaining index')
        D[r['column']]=x
    diagonal=[top*x for x in D]
    # Retain original nested fractions before any Y/Z rational expansion.
    def original_coefficient(x):return dict(numerator=terms(x.numerator()),denominator=terms(x.denominator()))
    def nested(x):return {kind:[dict(integrated_index_power=int(i),coefficient=original_coefficient(c))
        for i,c in enumerate(getattr(x,kind)().list()) if c] for kind in ['numerator','denominator']}
    original_firstC44=[[int(i),nested(x)] for i,x in enumerate(color['original_first_color44'].row(0)) if x]
    original_second_flux44=[[int(i),nested(x)] for i,x in enumerate(color['second_axis_flux44'].row(0)) if x]
    vectors=dict(original_C174_physical_row=row(Crow),generic_old_main_moment1068=row(main),
        genuine_created_born_box11=[[0,fraction(created)]],original_bare_born_C11_row0=row(bareC),
        combined_created_born_C11_row=row(combined),generic_old_born_moment55=row(bm),
        true_new_born_top11=[[0,fraction(K(top))]],original_bare_born_D11_row0=row(D),
        generic_created_born_diagonal11=row(diagonal))
    for n in [2,3]:
        actual=json.loads((OUT/f'actual_physical_e0_pullback_n{n}.json').read_text());Fc=1000003
        def evaluate_index(f,x):
            f=flatten(f)
            def pol(a):return sum(int(c.numerator())*pow(int(c.denominator()),-1,Fc)*pow(4,ex[0],Fc)*pow(pow(4,n,Fc),ex[1],Fc)*pow(x,ex[2],Fc)
                for ex,c in a.dict().items())%Fc
            den=pol(f.denominator())
            if not den:raise ArithmeticError('generic selected coefficient specialization guard fails')
            return pol(f.numerator())*pow(den,-1,Fc)%Fc
        def actual_value(name,i,x=1):
            lookup=dict(actual['vectors'][name]['entries'])
            if i not in lookup:return 0
            r=actual['literal_fraction_catalog'][lookup[i]]
            num=sum(c*pow(x,j,Fc) for j,c in enumerate(r['numerator']))%Fc
            den=sum(c*pow(x,j,Fc) for j,c in enumerate(r['denominator']))%Fc
            return num*pow(den,-1,Fc)%Fc
        for name,values in [('old_main_moment1068',main),('old_born_moment55',bm),('created_diagonal_terminal11',diagonal)]:
            if any(evaluate_index(f,1)!=actual_value(name,i) for i,f in enumerate(values)):
                raise ArithmeticError('generic zero-flux decomposition differs from retained adjacent actual fiber')
        for k in range(n+2):
            x=pow(4,2*k,Fc)
            if evaluate_index(created,x)!=actual_value('created_born_box11',0,x):
                raise ArithmeticError('generic true endpoint gauge differs from actual fiber')
    print(json.dumps(dict(stage='generic_selected_zero_flux_verified',unique_fractions=len(catalog),
                         seconds=time.perf_counter()-started)),flush=True)
    third_shapes=[[0,fraction(K(1))],[1,fraction(1/(T-p))],[4,fraction(1/(T-u))]]
    born_shapes=[[0,fraction(K(1))],[2,fraction(1/(T-p))]]
    # Integral common denominators and exact signed factor products are small
    # for this selected row; no full raw target polynomial is expanded.
    denominators={}
    for index,record in enumerate(catalog):
        f=list(ids)[index];den=f.denominator()
        if den not in denominators:
            fac=den.factor();unit=QQ(fac.unit());rebuilt=P(unit);fs=[]
            for atom,m in fac:rebuilt*=atom**m;fs.append(dict(polynomial=terms(atom),multiplicity=int(m)))
            if rebuilt!=den:raise ArithmeticError('generic selected denominator factor reconstruction fails')
            denominators[den]=dict(id=len(denominators),polynomial=terms(den),
                unit_numerator=str(unit.numerator()),unit_denominator=str(unit.denominator()),factors=fs)
        record['denominator_product_id']=denominators[den]['id']
    result=dict(schema='actual.physical.e0.selected.pullback.char0.coefficient.recipe.v1',variables=['v','N','T'],
        T_roles=dict(third='Z=(v^k3)^2',born='Y=(v^k2)^2'),sources=[origin(cp),origin(ep),origin(bp)],
        original_raw_operator_sha256=RAW_SHA,raw_integer_rows=457100,raw_target_divided=False,
        literal_fraction_catalog=catalog,vectors=vectors,exact_signed_denominator_factor_recipes=list(denominators.values()),
        generic_third_weight_shapes=third_shapes,generic_born_weight_shapes=born_shapes,
        generic_third_flux174_sparse=[],generic_born_flux11_sparse=[],
        exact_generic_original_C174_reconstruction_coordinates=174,exact_generic_combined_born_reconstruction_coordinates=11,
        original_created_endpoint_fraction4=raw_endpoint_row[0],created_endpoint_shift='N -> v*N before evaluating remaining Y',
        original_first_C44_row0_nested=original_firstC44,original_second_flux44_row0_nested=original_second_flux44,
        original_first_C44_nested_coefficient_variables=['v','N','Z'],original_first_C44_integrated_variable='Y',
        original_bare_born_C11_row0_pairs=original_bareC,original_bare_born_D11_row0_pairs=original_D,
        source_definition='born11 consists of ten true first-index finite moments with common scale(n)*U(n)*h(n,k2)*top2(n,k2)*top-3(n), plus genuine first-child scale(n)*U(n)^2*h(n,k2)*top2(n)*top-1(n,k2)*top2(n,k2)*top-3(n)',
        second_face_order='Original second flux(qY)*M2 contracted with actual El/Et before Y=N²; true new-k2=n+1 term retained separately.',
        actual_first_source_color_kernel_checkpoint='cf8efbc; PhysicalFirstBorn811.actual_first_source_row',
        original_first_C44_comparison_kernel_complete=False,actual_selected_C174_source_color_kernel_complete=False,
        actual_bare_born_C11_source_color_kernel_complete=False,actual_born_diagonal_source_kernel_complete=False,
        original_guards_retained_by_pinned_sources=True,characteristic_zero_coefficient_identities=True,
        all_index_actual_selected_finite_pullback_kernel_complete=False,target_invariant_family_proved=False,
        ann_all_proved=False,seconds=time.perf_counter()-started)
    temp=destination.with_name(destination.stem+'_writing.json');temp.write_text(json.dumps(result,separators=(',',':'))+'\n')
    if json.loads(temp.read_text())!=result:raise ArithmeticError('generic selected physical recipe JSON readback fails')
    temp.replace(destination)
    print(json.dumps(dict(artifact=origin(destination),fractions=len(catalog),main_nonzero=len(vectors['generic_old_main_moment1068']),
        born_nonzero=len(vectors['generic_old_born_moment55']),original_first_color_support=len(original_firstC44),
        original_second_flux_support=len(original_second_flux44),seconds=result['seconds'])),flush=True)


if __name__=='__main__':main()

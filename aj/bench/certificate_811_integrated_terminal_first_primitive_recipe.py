"""Portable exact terminal two-first-primitive fractions and source provenance.

All identities are over QQ(v,N)(X1). The original four incident components,
actual lower image, genuine child normalization and all preproduct guards
remain explicit. This is a coefficient certificate awaiting kernel binding.
"""
import hashlib,json,sys,time
from pathlib import Path
ROOT=Path(__file__).resolve().parents[2]
sys.path[:0]=[str(ROOT/'aj'),str(ROOT/'aj/bench')]
from sage.all import QQ,PolynomialRing,load,matrix,vector
from certificate_811_local import OUT


def main():
    started=time.perf_counter();source=OUT/'actual_integrated_terminal_two_first_primitive_char0.sobj'
    payload=load(str(source));records=payload['records']
    if len(records)!=2 or any('physical_flux4' not in r for r in records):raise ArithmeticError('both exact QQ terminal primitives are required')
    L=payload['original_first_connection4x4'].base_ring();R=L.ring();K=R.base_ring()
    v,N=map(K,K.ring().gens());X=R.gen();q=v**2;e=N**2;x0=q*e
    P=PolynomialRing(QQ,['v','N','X1']);G=P.fraction_field();vg,Ng,Xg=map(G,P.gens())
    def scalar(f):
        def poly(p):return sum((G(c)*vg**a*Ng**b for (a,b),c in p.dict().items()),G(0))
        return poly(f.numerator())/poly(f.denominator())
    def flat(f):
        def poly(p):return sum((scalar(K(c))*Xg**i for i,c in enumerate(p.list())),G(0))
        return poly(f.numerator())/poly(f.denominator())
    def terms(p):return [[list(map(int,a)),str(c.numerator()),str(c.denominator())] for a,c in sorted(p.dict().items())]
    factored={}
    def factor(p):
        if p not in factored:
            fact=p.factor();u=QQ(fact.unit());rebuilt=P(u);fs=[]
            for a,m in fact:rebuilt*=a**m;fs.append(dict(polynomial=terms(a),multiplicity=int(m)))
            if rebuilt!=p:raise ArithmeticError('literal terminal primitive factor recipe fails')
            factored[p]=dict(unit_numerator=str(u.numerator()),unit_denominator=str(u.denominator()),factors=fs)
        return factored[p]
    catalog=[];ids={}
    def entry(f,kind='nested'):
        g=flat(f) if kind=='nested' else scalar(f)
        if g not in ids:
            ids[g]=len(catalog);catalog.append(dict(id=ids[g],numerator=terms(g.numerator()),denominator=terms(g.denominator()),
                exact_numerator_factor_recipe=factor(g.numerator()),exact_denominator_factor_recipe=factor(g.denominator())))
        return ids[g]
    def rowrec(row,kind='nested'):return [dict(column=i,fraction_id=entry(f,kind)) for i,f in enumerate(row) if f]
    def matrec(A,kind='nested'):return dict(rows=A.nrows(),columns=A.ncols(),entries=[
        dict(row=i,column=j,fraction_id=entry(A[i,j],kind)) for i in range(A.nrows()) for j in range(A.ncols()) if A[i,j]])
    def shift(f):return L(f.numerator()(q*X))/f.denominator()(q*X)
    def at(f,a):
        if not f.denominator()(a):raise ArithmeticError('canceled primitive endpoint denominator vanishes identically')
        return K(f.numerator()(a))/f.denominator()(a)
    M=payload['original_first_connection4x4'];E=payload['actual_negative_terminal_embedding4x2'];Meff=payload['effective_first_connection2x2']
    if E.apply_map(shift)*Meff!=M*E:raise ArithmeticError('literal negative-terminal effective source transport bridge fails')
    D=payload['original_shifted_preproduct_D'];out=[]
    for r in records:
        b,bs,c=r['physical_flux4'],r['shifted_flux4'],r['divided_shifted_flux4']
        if bs!=b.apply_map(shift) or bs!=D*c:raise ArithmeticError('literal bs=D*c and first shift pair fail')
        eff=b*E;target=r['actual_terminal_constraint_first_row2']
        if eff.apply_map(shift)*Meff-eff!=target:raise ArithmeticError('literal terminal two-scalar first primitive delta fails')
        lower=b.apply_map(lambda f:at(f,K(1)))*payload['actual_lower_first_embedding4x2']
        if any(lower):raise ArithmeticError('literal actual first lower contraction is nonzero')
        cs=c.apply_map(lambda f:at(f,e));upper=(bs*M).apply_map(lambda f:at(f,e))
        if upper!=r['canonical_contracted_first_upper4']:raise ArithmeticError('actual canonical upper4 changes after endpoint contraction')
        out.append(dict(scalar_constraint_row=int(r['row']),physical_flux4=rowrec(b),original_shifted_flux4=rowrec(bs),
            canceled_divided_shifted_flux4=rowrec(c),effective_actual_first_flux2=rowrec(eff),
            actual_constraint_first_integrand2=rowrec(target),canonical_first_upper4_at_endpoint=rowrec(upper,'scalar'),
            divided_shifted_flux4_at_endpoint=rowrec(cs,'scalar'),actual_constraint_true_child_coefficient_fraction_id=entry(r['actual_child_coefficient'],'scalar'),
            exact_shifted_bs_equals_D_times_c=True,exact_effective_delta_row_replayed=True,
            exact_actual_lower_two_coordinates_zero=True,exact_actual_upper_child_normalization_replayed=True,
            endpoint_divided_shifted_c_regular=True,numerator_degree=int(r['numerator_degree']),
            supported_physical_components=[i for i,f in enumerate(b) if f]))
    report=dict(schema='actual.terminal.two.first.primitive.char0.recipe.v1',variables=list(P.variable_names()),
        source=dict(path=str(source),sha256=hashlib.sha256(source.read_bytes()).hexdigest()),
        original_sources=payload['report']['sources'],scalar_constraints=out,
        original_actual_first_connection4x4=matrec(M),actual_negative_terminal_embedding4x2=matrec(E),
        exact_effective_first_connection2x2=matrec(Meff),actual_constraint_scalar2x8=matrec(payload['actual_terminal_scalar_constraints2x8'],'scalar'),
        actual_first_lower_embedding4x2=matrec(payload['actual_lower_first_embedding4x2'],'scalar'),
        genuine_upper_joint_top_column4=rowrec(payload['upper_single_term_joint_top_column4'],'scalar'),
        original_shifted_preproduct_D_fraction_id=entry(D),literal_fraction_catalog=catalog,
        original_strict_first_preproduct_scope='0<=k1<n, X1=v^(2*k1); never evaluate original first M at k1=n separately',
        primitive_and_canceled_c_scope='0<=k1<=n; all original b/bs/c denominator factors must be discharged; c is regular at X1=N^2',
        effective_source_recipe='actual h(n,k1) times positive first leaf two-state times actual negative single-term source at k2=n; negative4-to2 embedding is proved by SecondSourceTerminalPoint811.terminal_ratio_at; tensor both genuine last-leaf states',
        finite_constraint_recipe='use actual strict first source transport, literal effective delta, both actual endpoint channel images, zero lower contraction, and the original true first-birth scalar; tensor with both last-leaf states to prove Hgen4*actualTerminal16=0',
        actual_joint_top_to_true_child_ratio='-qn(v,N*v)^2/qn(v,N^2*v^2)',
        canonical_upper_normalization='upper4 dot genuine jointTopColumn4 times qn(v,N*v)^2/qn(v,N^2*v^2) equals stored Hgen child coefficient',
        extra_qn_n_plus_one_squared_not_in_negative_terminal_ratio=True,
        exact_effective_transport_bridge_coordinates=8,all_original_components_and_both_faces_retained=True,
        characteristic_zero_coefficient_replay=True,kernel_actual_finite_source_constraint_complete=False,
        independent_constraint_zero_or_annihilation_premise=False,ann_all_proved=False,seconds=time.perf_counter()-started)
    path=OUT/'actual_integrated_terminal_two_first_primitive_recipe_char0.json'
    if path.exists():raise ValueError('preserve immutable terminal two-first-primitive portable recipe')
    path.write_text(json.dumps(report,separators=(',',':'))+'\n')
    print(json.dumps(dict(path=str(path),sha256=hashlib.sha256(path.read_bytes()).hexdigest(),bytes=path.stat().st_size,
        exact_scalar_constraints=2,literal_fraction_count=len(catalog),seconds=report['seconds'])),flush=True)


if __name__=='__main__':main()

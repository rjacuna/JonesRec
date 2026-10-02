"""Characteristic-zero residual map for actual0/4 six forced rows.

The ghost half-orbit comes from the retained regular projector2*X3-1.
Allow its rational flux only in the exact leftkernel that cancels the
shifted half pole. Keep all source/base/zero/self/half remainders; do not
assert matching the fixed operator's characteristic-zero coefficients.
"""
import json,sys,time
from pathlib import Path
ROOT=Path(__file__).resolve().parents[2];sys.path[:0]=[str(ROOT/'aj'),str(ROOT/'aj/bench')]
from sage.all import QQ,PolynomialRing,load,save,matrix,vector
from certificate_811_local import OUT

def main():
    start=time.perf_counter();source=load(str(OUT/'component4_third_chart_formal.sobj'))
    B=PolynomialRing(QQ,names=('v','N'));K=B.fraction_field();v,N=map(K,B.gens());R=PolynomialRing(K,'X3');Z=R.gen();L=R.fraction_field()
    def embed(f):
        def pol(p):return sum((K(c)*v**a*N**b*Z**d for (a,b,d),c in p.dict().items()),R(0))
        return L(pol(f.numerator()))/pol(f.denominator())
    top=[4,5,8,9,12,13];M=source['actual_invariant_connections'][0].matrix_from_rows_and_columns(top,top).apply_map(embed).change_ring(L)
    x0=v**2*N**2;p=1/(v**4*N**2);s=1/v**2;h=K(1)/2
    def at(f,a):return f.numerator()(a)/f.denominator()(a)
    def shift(f):return L(f.numerator()(v**2*Z))/f.denominator()(v**2*Z)
    def residue(f,a):
        if f.denominator()(a):return K(0)
        q,r=f.denominator().quo_rem(Z-a)
        if r or not q(a):raise ArithmeticError('unrecorded repeated source-map pole')
        return f.numerator()(a)/q(a)
    def inf(f):
        if f and f.numerator().degree()>f.denominator().degree():raise ArithmeticError('source-map infinity grows')
        return f.numerator().leading_coefficient()/f.denominator().leading_coefficient() if f and f.numerator().degree()==f.denominator().degree() else K(0)
    Ti=M.apply_map(inf).change_ring(K);Rp=M.apply_map(lambda f:residue(f,p)).change_ring(K);Rn=M.apply_map(lambda f:residue(f,N**2)).change_ring(K);Rh=M.apply_map(lambda f:residue(f,h)).change_ring(K)
    S2=M.apply_map(lambda f:at(f*(Z-s)**2,s)).change_ring(K);S1=M.apply_map(lambda f:at((f*(Z-s)**2).derivative(),s)).change_ring(K)
    decomposition=Ti.change_ring(L)+Rp.change_ring(L)/(Z-p)+Rn.change_ring(L)/(Z-N**2)+Rh.change_ring(L)/(Z-h)+S1.change_ring(L)/(Z-s)+S2.change_ring(L)/(Z-s)**2
    if M!=decomposition:raise ArithmeticError('source-map partial fraction decomposition differs')
    I=matrix.identity(K,6);zero=M.apply_map(lambda f:at(f,K(0))).change_ring(K)/v**2-I
    half_constraint=M.apply_map(lambda f:at(f,h/v**2)).change_ring(K)/v**2;half_basis=half_constraint.left_kernel().basis_matrix()
    bases=[];records=[]
    for kind,coeffrows in [('zero',I),('half',half_basis)]:
        shape=L(1)/Z-1/x0 if kind=='zero' else L(1)/(Z-h)-1/(x0-h)
        for i,C in enumerate(coeffrows.rows()):
            b=C.change_ring(L)*shape;d=b.apply_map(shift)*M-b
            if any(not f.denominator()(h/v**2) for f in d):raise ArithmeticError('shifted half ghost-pole not cancelled')
            if any(not f.denominator()(N**2) for f in d):raise ArithmeticError('upper normalized source N²pole not cancelled')
            cconst=vector(K,[inf(f) for f in d]);czero=vector(K,[residue(f,K(0)) for f in d]);cbase=vector(K,[residue(f,p) for f in d]);chalf=vector(K,[residue(f,h) for f in d]);cself2=vector(K,[at(f*(Z-s)**2,s) for f in d]);cself1=vector(K,[at((f*(Z-s)**2).derivative(),s) for f in d]);coeff=[cconst,czero,cbase,cself1,cself2,chalf]
            rebuilt=cconst.change_ring(L)+czero.change_ring(L)/Z+cbase.change_ring(L)/(Z-p)+cself1.change_ring(L)/(Z-s)+cself2.change_ring(L)/(Z-s)**2+chalf.change_ring(L)/(Z-h)
            if d!=rebuilt:raise ArithmeticError('generic actual0/4 residual flux reconstruction failed')
            bases.append(sum((list(c) for c in coeff),[]));records.append(dict(kind=kind,basis_index=i,coefficient_row=C,flux=b,coefficient_rows=coeff,exact_identity=True))
    A=matrix(K,bases);selected=list(A.pivots());rank=len(selected)
    if rank!=A.nrows():raise ArithmeticError('residual map does not have unique chosen parameters')
    minor=A.matrix_from_columns(selected);inv=minor.inverse()
    if minor*inv!=matrix.identity(K,minor.nrows()) or inv*minor!=matrix.identity(K,minor.nrows()):raise ArithmeticError('residual minor inverse independent replay failed')
    report=dict(knot='8_11',original_tensor_coordinates=[0,4],actual_quotient_dimension=14,forced_top_rows=6,formal_parameters=['v','N','X3'],ghost_half_pole_retained=True,shifted_half_constraint_rank=int(half_constraint.rank()),half_flux_parameters=half_basis.nrows(),zero_flux_parameters=6,admissible_residual_parameters=A.nrows(),exact_universal_vector_identities=len(records),exact_coordinate_identities=6*len(records),residual_map_rank=rank,residual_inverse_both_sides_checked=True,fixed_Ahat_target_checked=False,full16_state_flux_found=False,boundaries_certified=False,ann_all_proved=False,seconds=time.perf_counter()-start)
    save(dict(field=K,connection=M,matrix_decomposition=[Ti,Rp,Rn,S1,S2,Rh],zero_constraint=zero,half_constraint=half_constraint,half_basis=half_basis,records=records,residual_map=A,selected_output_coordinates=selected,residual_inverse=inv,report=report),str(OUT/'component4_residual_universal.sobj'))
    (OUT/'component4_residual_universal.json').write_text(json.dumps(report,indent=2)+'\n');print(json.dumps(report),flush=True)

if __name__=='__main__':main()

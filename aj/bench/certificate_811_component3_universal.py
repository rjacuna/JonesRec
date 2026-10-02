"""Characteristic-zero resonant residual map for actual coordinate3 leaf quotient.

All maps retain v,N formal. They verify arbitrary constant-row fluxes of
both types: C_L(X3-x0) and C_Z(1/X3-1/x0). Matching fixed Ahat coefficients
and actual source/support conditions remains a separate obligation.
"""
import argparse,json,sys,time
from pathlib import Path
ROOT=Path(__file__).resolve().parents[2];sys.path[:0]=[str(ROOT/'aj'),str(ROOT/'aj/bench')]
from sage.all import QQ,PolynomialRing,load,save,matrix,vector
from certificate_811_local import OUT


def main():
    ap=argparse.ArgumentParser(description=__doc__);ap.add_argument('--inverse',action='store_true')
    args=ap.parse_args();start=time.perf_counter();src=load(str(OUT/'component2_corrected_zero_orbit_formal.sobj'))
    K=src['field'];v,N=map(K,K.ring().gens());M0=src['connection'];L=M0.base_ring();R=L.ring();X=R.gen()
    x0=v**2*N**2;p=1/(v**4*N**2);s=1/v**2;I=matrix.identity(K,16);lam=1/v**2
    M1=v**2*(X-x0)*(X-p)*M0
    def value(f,a):return f.numerator()(a)/f.denominator()(a)
    def shift(f):return L(f.numerator()(v**2*X))/f.denominator()(v**2*X)
    def residue(f,a):
        if f.denominator()(a):return K(0)
        q,rem=f.denominator().quo_rem(X-a)
        if rem or not q(a):raise ArithmeticError('unrecorded component1 pole')
        return f.numerator()(a)/q(a)
    Rn=M1.apply_map(lambda f:residue(f,N**2)).change_ring(K)
    S2=M1.apply_map(lambda f:value(f*(X-s)**2,s)).change_ring(K)
    S1=M1.apply_map(lambda f:value((f*(X-s)**2).derivative(),s)).change_ring(K)
    decomposition=lam*I.change_ring(L)+Rn.change_ring(L)/(X-N**2)+S1.change_ring(L)/(X-s)+S2.change_ring(L)/(X-s)**2
    if decomposition!=M1:raise ArithmeticError('component1 matrix decomposition failed')
    Z=M1.apply_map(lambda f:value(f,K(0))).change_ring(K)/v**2-I
    if Z!=src['zero_pole_constraint']:raise ArithmeticError('component1 zero constraint changed')
    linear_maps=[matrix(K,16,16),v**2*(Rn+S1)+x0*(1-lam)*I,
                 (v**2*s-x0)*S1+v**2*S2,(v**2*s-x0)*S2]
    zero_maps=[Z,(1-lam)/x0*I,
               (1/(v**2*s)-1/x0)*S1-S2/(v**2*s**2),(1/(v**2*s)-1/x0)*S2]
    records=[]
    for kind,shape,maps in [('linear',X-x0,linear_maps),('zero',L(1)/X-1/x0,zero_maps)]:
        for i in range(16):
            C=vector(K,[K(int(i==j)) for j in range(16)]);b=C.change_ring(L)*shape
            rhs=(C*maps[0]).change_ring(L)/X+(C*maps[1]).change_ring(L)+\
                 (C*maps[2]).change_ring(L)/(X-s)+(C*maps[3]).change_ring(L)/(X-s)**2
            if b.apply_map(shift)*M1-b!=rhs:raise ArithmeticError('component1 generic residual identity failed')
            records.append(dict(kind=kind,coordinate=i,flux=b,coefficient_rows=[C*A for A in maps]))
    basis=Z.left_kernel().basis_matrix();admissible_map=matrix(K,
      [sum([list(A.row(i)) for A in linear_maps[1:]],[]) for i in range(16)]+\
      [sum([list(row*A) for A in zero_maps[1:]],[]) for row in basis.rows()])
    selected=list(admissible_map.pivots());rank=len(selected)
    payload=dict(field=K,connection=M1,matrix_decomposition=[lam*I,Rn,S1,S2],
                 zero_pole_constraint=Z,linear_maps=linear_maps,zero_maps=zero_maps,
                 zero_admissible_basis=basis,admissible_residual_map=admissible_map,
                 selected_output_coordinates=selected,records=records)
    if args.inverse:
        minor=admissible_map[:,selected];inv=minor.inverse()
        if minor*inv!=matrix.identity(K,minor.nrows()):raise ArithmeticError('component1 residual inverse replay failed')
        payload['admissible_residual_inverse']=inv
    report=dict(knot='8_11',original_tensor_coordinates=[0,1,2,3],quotient_dimension=32,parameters_formal=['v','N'],
      exact_universal_vector_flux_identities=32,exact_coordinate_identities=512,
      flux_shapes=['X3−v²N²','1/X3−1/(v²N²)'],connection_infinity_eigenvalue='v^(-2)',
      zero_pole_constraint_rank=int(Z.rank()),zero_admissible_dimension=basis.nrows(),
      total_admissible_flux_parameters=admissible_map.nrows(),residual_map_rank=rank,
      residual_inverse_exactly_verified=args.inverse,
      fixed_Ahat_conditions_checked=False,characteristic_zero_original_coordinate3_closed=False,
      actual_denominator_guards_checked=False,full16_state_flux_found=False,
      boundaries_certified=False,ann_all_proved=False,seconds=time.perf_counter()-start)
    payload['report']=report;save(payload,str(OUT/'component3_residual_universal.sobj'))
    (OUT/'component3_residual_universal.json').write_text(json.dumps(report,indent=2)+'\n')
    print(json.dumps(report),flush=True)


if __name__=='__main__':main()

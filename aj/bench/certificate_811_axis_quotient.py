"""Induced two-state transports after exact scalar first-axis reduction.

These are quotient identities with explicit k1 flux corrections, not
identities between actual finite source states unless boundaries vanish.
The construction is independent of any output-annihilation assumption.
"""
import json
from pathlib import Path
import sys
import time
ROOT=Path(__file__).resolve().parents[2]
sys.path[:0]=[str(ROOT/'aj'),str(ROOT/'aj/bench')]
from sage.all import QQ,PolynomialRing,matrix,vector,save
from certificate_811_local import OUT
from certificate_811_axis_reduction import reduce_first_axis


def main():
    start=time.perf_counter();B=PolynomialRing(QQ,names=('v','N','X2','X3'));K=B.fraction_field()
    v,N,X2,X3=map(K,B.gens());R=PolynomialRing(K,'X1');X1=R.gen();L=R.fraction_field()
    p2=1/(v**4*N**2);basis=[L(1),1/(X1-p2)]
    rho1=L(v**2*N**2*X1*(v**2*X1*X2-1))/((X1-N**2)*(v**4*N**2*X1-1))
    rho2=L(v**2*N**2*X2*(v**2*X1*X2-1)*(v**2*X2*X3-1))/\
        (X3*(X2-N**2)*(v**2*X2-1)*(v**4*N**2*X2-1))
    rho3=K(v**2*N**2*X3*(v**2*X2*X3-1))/\
        (X2*(X3-N**2)*(v**2*X3-1)**2*(v**4*N**2*X3-1))
    scale=N**(-4)*v**(-2)*(v**2*N**2-1)/(v**4*N**2-1)
    scale*=((v**2*N**2-X2)/(v**4*N**2*X2-1))*((v**2*N**2-X3)/(v**4*N**2*X3-1))
    fn=L(v**2*N**2-X1)/(v**4*N**2*X1-1)
    inputs=[[rho2*b for b in basis],[L(rho3)*b for b in basis],
            [scale*fn,scale*fn/(X1-p2/v**2)]]
    matrices=[];fluxes=[];records=[]
    for direction,terms in zip(['k2','k3','n'],inputs):
        result=[reduce_first_axis(f,rho1,v,N,X2,3) for f in terms]
        M=matrix(K,[r['remainder'] for r in result]);flux=vector(L,[r['flux'] for r in result])
        matrices.append(M);fluxes.append(flux);records.append(result)
        print(json.dumps(dict(direction=direction,exact_flux_identities=2,
                              seconds=time.perf_counter()-start)),flush=True)
    # Flatness of the quotient connection is an exact check. The explicit
    # correction fluxes retain the path from every quotient rewrite back
    # to the original first-axis divergence.
    def shift(f,i):
        xs=list(map(K,B.gens()));xs[i]*=v if i==1 else v**2
        return K(f.numerator()(*xs))/f.denominator()(*xs)
    flat=[]
    for i in range(3):
        for j in range(i):
            lhs=matrices[j].apply_map(lambda x:shift(x,[2,3,1][i]))*matrices[i]
            rhs=matrices[i].apply_map(lambda x:shift(x,[2,3,1][j]))*matrices[j]
            flat.append(lhs==rhs)
    report=dict(knot='8_11',scalar_component=0,quotient_dimension_after_k1=2,
                retained_variables=['v','N','X2','X3'],characteristic_zero=True,
                exact_flux_provenance_identities=6,exact_quotient_flatness_checks=flat,
                source_finite_boundary_identification_proved=False,
                remaining_axes_eliminated=False,target_remainder_zero_proved=False,
                ann_all_proved=False,seconds=time.perf_counter()-start)
    save(dict(field=K,first_axis_ratio=rho1,remainder_basis=basis,
              transports=matrices,correction_fluxes=fluxes,records=records,report=report),
         str(OUT/'axis1_quotient_formal.sobj'))
    (OUT/'axis1_quotient_formal.json').write_text(json.dumps(report,indent=2)+'\n')
    print(json.dumps(report),flush=True)


if __name__=='__main__':main()

"""Exact structural pole-profile evidence for second-axis source circuits.

This records small generic matrix identities. Their propagation to the
all14 DAG is a separate inductive obligation, rather than sampled evidence.
"""
import json,sys,time
from pathlib import Path
ROOT=Path(__file__).resolve().parents[2];sys.path[:0]=[str(ROOT/'aj'),str(ROOT/'aj/bench')]
from sage.all import QQ,PolynomialRing,load,save,matrix
from certificate_811_local import OUT


def main():
    start=time.perf_counter();q=load(str(OUT/'axis1_quotient_formal.sobj'))
    sparse=load(str(OUT/'axis2_sparse_colors4.sobj'))
    T=PolynomialRing(QQ,names=('v','N','X2','X3'));K=T.fraction_field();v,N,X2,X3=map(K,T.gens())
    M=q['transports'][0].apply_map(lambda f:K(f.numerator()(v,N,X2,X3))/f.denominator()(v,N,X2,X3)).change_ring(K)
    inv=M.inverse();core=inv*(v**2*X2*X3-1)/X3
    if any(f.numerator().degree(T.gen(3)) or f.denominator().degree(T.gen(3)) for f in core.list()):
        raise ArithmeticError('third-axis inverse core unexpectedly depends on X3')
    def small(f):return K(f.numerator()(v,N,X3,K(1)))/f.denominator()(v,N,X3,K(1))
    Mi,Rp,Rn,S1,S2=[A.apply_map(small).change_ring(K) for A in sparse['matrix_decomposition']]
    profiles=[]
    for label,A in [('base',Rp),('self',S1),('self2',S2),('Npole',Rn)]:
        scaled=A*X3
        if any(f.denominator().degree(T.gen(3)) or f.numerator().degree(T.gen(3))>1 for f in scaled.list()):
            raise ArithmeticError('residue profile contains an unrecorded third-axis pole')
        profiles.append(dict(label=label,scaled_matrix=scaled,max_X3_degree=1))
    if any(f.numerator().degree(T.gen(3)) or f.denominator().degree(T.gen(3)) for f in Mi.list()):
        raise ArithmeticError('infinity matrix unexpectedly depends on X3')
    report=dict(knot='8_11',formal_variables=['v','N','X2','X3'],
        inverse_factor='X3/(v²*X2*X3−1)',inverse_core_independent_X3=True,
        residue_profiles_X3_times_linear=4,infinity_matrix_independent_X3=True,
        exact_matrix_profiles_verified=True,all14_DAG_profile_induction_proved=False,
        source_pole_profile_conclusion='f_r(X3) cancels the distinct positive-N poles j=3..r+1; C_j factor X3 cancels residue 1/X3',
        actual_parameter_guards='N=v^n, X3=v^(2k3), n,k3≥0; positive-N poles removed before actual evaluation',
        ann_all_proved=False,seconds=time.perf_counter()-start)
    save(dict(field=K,inverse_matrix=inv,inverse_core=core,
              inverse_factor=X3/(v**2*X2*X3-1),residue_profiles=profiles,
              infinity_matrix=Mi,report=report),str(OUT/'axis3_source_pole_profile.sobj'))
    (OUT/'axis3_source_pole_profile.json').write_text(json.dumps(report,indent=2)+'\n')
    print(json.dumps(report),flush=True)


if __name__=='__main__':main()

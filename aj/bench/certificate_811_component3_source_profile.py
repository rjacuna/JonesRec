"""Exact actual last-leaf color product provenance for coordinate3.

A generic symbolic color-offset identity proves the closed product ratio
used by the fixed-target DAG, retaining its original denominators. This
is an independent source algebra check, not a finite-sum annihilation.
"""
import json,sys,time
from pathlib import Path
ROOT=Path(__file__).resolve().parents[2];sys.path[:0]=[str(ROOT/'aj'),str(ROOT/'aj/bench')]
from sage.all import QQ,PolynomialRing,load,lcm,save
from certificate_811_local import OUT

def main():
    start=time.perf_counter();src=load(str(OUT/'component3_leaf_split.sobj'))
    P=PolynomialRing(QQ,names=('v','N','T','X2','X3'));K=P.fraction_field();v,N,T,U,Y=map(K,P.gens())
    f=src['leaf_color_diagonal'];actual=K(f.numerator()(v,N*T,U,Y))/f.denominator()(v,N*T,U,Y)
    proposed=v**(-14)*T**(-6)*N**(-6)*(v**10*T**4*N**4-1)/(v**6*T**4*N**4-1)*(1-v**4*T**2*N**2*Y)/(v**4*T**2*N**2-Y)
    if actual!=proposed:raise ArithmeticError('actual last-leaf color product ratio differs')
    # T=v^r gives g_(r+1)/g_r and the next factor of the exact closed
    # product. This identity has T formal and covers every color offset.
    terms=[actual,-proposed];D=lcm([z.denominator() for z in terms]);clear=[P(z*D) for z in terms]
    scale=lcm([c.denominator() for z in clear for c in z.coefficients()]);clear=[z*scale for z in clear]
    if sum(clear,P(0)):raise ArithmeticError('independent cleared ratio numerator mismatch')
    def encoded(z):return [[list(map(int,e)),str(c.numerator()),str(c.denominator())] for e,c in z.dict().items()]
    identity=dict(direction='C3LEAFCOLOR',component=0,terms=[dict(numerator=encoded(z.numerator()),denominator=encoded(z.denominator())) for z in terms],denominator=encoded(D),integer_clearing_scale=str(scale),cleared_integer_polynomials=[encoded(z) for z in clear],degree_box=[max([0]+[int(z.degree(x)) for z in clear if z]) for x in P.gens()],height_bound=str(max([0]+[abs(int(c)) for z in clear for c in z.coefficients()])),l1_height_bound=str(sum(abs(int(c)) for z in clear for c in z.coefficients())),monomial_counts=[len(z.dict()) for z in clear],exact_polynomial_replay=True)
    artifact=dict(schema='JonesRec.scalar_quotient.polynomial.v1',variables=list(P.variable_names()),source_artifact='component3_leaf_split.sobj',coordinate_order=['actual last-leaf colored top'],identity_convention='actual c11(v,N*T,Y) equals closed product step, T=v^r',source_network='actual original8_11 last-leaf color state matrix',identities=[identity],unresolved=['kernel original leaf matrix semantic binding','finite-sum source and faces','remaining original4..15'],lean_kernel_export_checked=False,ann_all_proved=False)
    (OUT/'component3_leaf_color_portable.json').write_text(json.dumps(artifact,indent=2)+'\n')
    report=dict(generic_color_offset_formal=True,parameters_formal=['v','N','T=v^r','X3'],exact_actual_source_leaf_color_ratio=True,portable='component3_leaf_color_portable.json',degree_box=identity['degree_box'],l1_bound=identity['l1_height_bound'],ann_all_proved=False,seconds=time.perf_counter()-start)
    save(dict(field=K,actual=actual,closed_product_step=proposed,report=report),str(OUT/'component3_leaf_color_profile.sobj'))
    (OUT/'component3_leaf_color_profile.json').write_text(json.dumps(report,indent=2)+'\n');print(json.dumps(report),flush=True)

if __name__=='__main__':main()

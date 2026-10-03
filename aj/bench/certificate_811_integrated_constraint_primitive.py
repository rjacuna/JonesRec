"""Direct first-axis primitive of the rank4 integrated-source relation.

Separates the scalar field identity, lower source coefficient and retained
created-upper correction. Extending actual-source scope still requires the
finite-sum face theorem; no singular transport is evaluated directly.
"""
import json,sys,time
from pathlib import Path
ROOT=Path(__file__).resolve().parents[2];sys.path[:0]=[str(ROOT/'aj'),str(ROOT/'aj/bench')]
from sage.all import load,save
from certificate_811_local import OUT

def main():
    start=time.perf_counter();first=load(str(OUT/'fullincident_boundary13_quotient_formal.sobj'));constraint=load(str(OUT/'actual_integrated_affine56_constraint.sobj'));G=constraint['generator'];K=first['field'];v,N,Y,Z=map(K,K.ring().gens());L=first['incident_connection'].base_ring();X=L.ring().gen();s=1/v**2;x0=v**2*N**2;rho=first['incident_connection'][3,3]
    def at(f,x):
        if not f.denominator()(x):raise ArithmeticError('primitive original guard failed')
        return K(f.numerator()(x))/f.denominator()(x)
    def shift(f):return L(f.numerator()(v**2*X))/f.denominator()(v**2*X)
    linear=L(X-x0);dl=shift(linear)*rho-linear;coefficient=1/at(dl*(X-s)**2,s);primitive=coefficient*linear;shape=L(G[0,28])+L(G[0,36])/(X-s)+1/(X-s)**2
    if shift(primitive)*rho-primitive!=shape:raise ArithmeticError('normalized source relation linear primitive failed')
    # Recompute via qinteger expressions with a formal sqrt index by a direct
    # field identity: ratio = -v²*N/V2*qn(v³N²)^2/qn(vN/V2).
    lower_ratio=-v**2*N*((v**3*N**2-1/(v**3*N**2))/(v-1/v))**2*(v*N*(v-1/v))/(v**2*N**2-Y)
    if at(primitive,1)*lower_ratio!=G[0,48]:raise ArithmeticError('primitive actual lower-source coefficient mismatch')
    cancelled_face=shift(primitive)*rho
    face=at(cancelled_face,N**2) # product is canceled algebraically BEFORE evaluation
    qi=lambda x:(x-1/x)/(v-1/v)
    born_coefficient=face*qi(v*N)**2/qi(v**2*N**2)
    if born_coefficient!=G[0,52]:raise ArithmeticError('primitive retained created-upper coefficient mismatch')
    if primitive.numerator()(x0):raise ArithmeticError('linear flux upper value nonzero')
    def pol(p):return [[list(map(int,e)),str(c.numerator()),str(c.denominator())] for e,c in p.dict().items()]
    def rational(f):return dict(numerator=pol(f.numerator()),denominator=pol(f.denominator()))
    def lifted(f):
        def poly(p):return sum((K(c)*X**i for i,c in enumerate(p.list())),L(0))
        return poly(f.numerator())/poly(f.denominator())
    report=dict(status='exact_rank4_source_constraint_linear_primitive',scalar_firstaxis_identity_characteristic_zero=True,actual_lower_coefficient_identity_characteristic_zero=True,created_upper_coefficient_identity_characteristic_zero=True,upper_flux_singlezero=True,upper_flux_doublezero=False,singular_original_transport_not_evaluated=True,cancelled_face_product_evaluated_only_after_guarded_rewrite=True,actual_face_finite_sum_binding_kernel_complete=False,endpoint_extension_proof_complete=False,ann_all_proved=False,seconds=time.perf_counter()-start)
    save(dict(field=K,source_shape=shape,primitive=primitive,primitive_coefficient=coefficient,rho_joint_top=rho,lower_state_ratio=lower_ratio,lower_coefficient=G[0,48],cancelled_upper_product=cancelled_face,upper_face_value=face,birth_coefficient=born_coefficient,report=report),str(OUT/'actual_integrated_affine56_constraint_primitive.sobj'));payload=dict(schema='actual.source.constraint.primitive.v1',variables=['v','N','X2','X3'],constant_flux_coefficient=rational(coefficient),joint_constant_coefficient=rational(G[0,28]),joint_self_coefficient=rational(G[0,36]),joint_self2_coefficient=rational(K(1)),lower_T_coefficient=rational(G[0,48]),birth1_coefficient=rational(G[0,52]),lower_incident_ratio=rational(lower_ratio),regularized_upper_value=rational(face),source_primitive='b(X1)=constant_flux_coefficient*(X1-v²*N²)',source_identity='delta_k1(b)*jointTop=joint_const+joint_self/(X1-v^-2)+joint_self2/(X1-v^-2)^2',summed_identity='joint_const*z_joint_const + joint_self*z_joint_self + z_joint_self2 + lower_T_coefficient*lowerT_tail + birth1_coefficient*birth1_tail = 0',actual_scope_obligation='all old k2,k3<=n via actual k1 face correction, not evaluating original rho at k1=n',report=report);(OUT/'actual_integrated_affine56_constraint_primitive.json').write_text(json.dumps(payload,separators=(',',':'))+'\n');print(json.dumps(report),flush=True)
if __name__=='__main__':main()

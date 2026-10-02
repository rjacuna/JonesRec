"""Independent exact formal-X3 replay of the component1 coefficient DAG.

All v,N scalar DAG leaves are specialized once. Reassemble the flux, then
compare with the independently obtained univariate rational certificate.
This is an exact finite-field fiber identity, not a characteristiczero or
all-source/all-index proof.
"""
import json,sys,time
from pathlib import Path
ROOT=Path(__file__).resolve().parents[2];sys.path[:0]=[str(ROOT/'aj'),str(ROOT/'aj/bench')]
from sage.all import load,vector
from certificate_811_axis2_circuit import DAG
from certificate_811_local import OUT


def main():
    start=time.perf_counter();data=load(str(OUT/'component1_coefficient_circuit_colors14.sobj'))
    reference=load(str(OUT/'component1_quotient_radius2_power2_infinity1.sobj'))
    universal=load(str(OUT/'component1_residual_universal.sobj'))
    L=reference['total_flux'].base_ring();R=L.ring();F=R.base_ring();X=R.gen();v=F(2);N=F(3);x0=v**2*N**2
    dag=DAG(data['field']);dag.nodes=data['nodes'];values=dag.evaluate(1000003,[2,3])
    is_selfjet='self1/self2' in data['report'].get('residual_solver','')
    negative={};positive={};params=vector(F,16 if is_selfjet else 10)
    for col in data['columns']:
        w=values[data['weight_nodes'][col['color']]]
        params+=w*vector(F,[values[i] for i in col['residual_parameter_nodes']])
        for label,store in [('negative_flux_pieces',negative),('positive_flux_pieces',positive)]:
            for piece in col[label]:
                j=piece['pole_orbit_index'];row=w*vector(F,[values[i] for i in piece['coefficient_nodes']])
                store[j]=store.get(j,vector(F,8))+row
    flux=vector(L,8)
    for j,C in negative.items():
        alpha=1/(v**(2*j-2)*N**2);flux+=C.change_ring(L)*(L(1)/(X-alpha)-1/(x0-alpha))
    for j,C in positive.items():
        alpha=v**(2*j)*N**2;flux+=C.change_ring(L)*(L(1)/(X-alpha)-1/(x0-alpha))
    def spec(f):return F(f.numerator().change_ring(F)(v,N))/f.denominator().change_ring(F)(v,N)
    basis=universal['zero_admissible_basis'].apply_map(spec).change_ring(F)
    zero=params[8:] if is_selfjet else params[8:]*basis
    flux+=params[:8].change_ring(L)*(X-x0)+zero.change_ring(L)*(L(1)/X-1/x0)
    if flux!=reference['total_flux']:raise ArithmeticError('coefficient DAG flux differs from independent exact reference')
    def shift(f):return L(f.numerator()(v**2*X))/f.denominator()(v**2*X)
    identity=flux.apply_map(shift)*reference['connection']-flux+reference['scalar_flux'].apply_map(shift)*reference['cross_connection']
    if identity!=reference['target1']:raise ArithmeticError('assembled DAG flux fails exact original quotient target')
    report=dict(knot='8_11',state_coordinates=[0,1],parameters=dict(v=2,N=3),prime=1000003,
      formal_coordinate='X3',exact_independent_rational_reference_match=True,
      exact_coupled_source_quotient_identity_verified=True,
      original_target_sha256=data['report']['target_sha256'],
      characteristic_zero_proved=False,full16_state_flux_found=False,boundaries_certified=False,
      ann_all_proved=False,seconds=time.perf_counter()-start)
    (OUT/'component1_circuit_fiber_replay.json').write_text(json.dumps(report,indent=2)+'\n')
    print(json.dumps(report),flush=True)


if __name__=='__main__':main()

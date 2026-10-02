"""Independent original0/4 fiber source replay and scalar coefficient audit.

Replay every complete source column against the separately expanded
original14 quotient, retaining the lower8 flux and six forced fluxes.
Then compare all448 lower defect coefficients to the prior exact scalar
columns over QQ(v,N). The fiber replay is explicitly not AnnAll.
"""
import json,sys,time
from pathlib import Path
ROOT=Path(__file__).resolve().parents[2];sys.path[:0]=[str(ROOT/'aj'),str(ROOT/'aj/bench')]
from sage.all import GF,PolynomialRing,load,save,vector
from certificate_811_axis2_circuit import DAG
from certificate_811_local import OUT

def main():
    start=time.perf_counter();data=load(str(OUT/'component4_coefficient_circuit_colors14.sobj'))
    fixed=load(str(OUT/'component4_fixed_radius2_power2_infinity0.sobj'))
    law=load(str(OUT/'component4_residual_universal.sobj'))
    current=load(str(OUT/'component4_normalized_columns_colors14.sobj'))
    prior=load(str(OUT/'axis3_normalized_columns_colors14.sobj'))
    if data['report']['target_sha256']!=fixed['report']['target_sha256']:raise ArithmeticError('actual source target hash differs')
    if len(current['columns'])!=14 or len(prior['columns'])!=14:raise ArithmeticError('all14 scalar/source columns required')
    checks=0
    for col,old in zip(current['columns'],prior['columns']):
        if col['color']!=old['color']:raise ArithmeticError('scalar source colors differ')
        for g,(row,ref) in enumerate(zip(col['defect_coefficients'][:4],old['defect_coefficients'])):
            for a,b in zip(row,ref):
                if a!=(-b if g==0 else b):raise ArithmeticError('actual0/4 lower coefficient differs from previous scalar source')
                checks+=1
    F=GF(1000003);v=F(2);N=F(3);R=PolynomialRing(F,'X3');Z=R.gen();K=R.fraction_field();x0=v**2*N**2
    dag=DAG(data['field']);dag.nodes=data['nodes'];values=dag.evaluate(1000003,[2,3])
    def cf(f):return F(f.numerator().change_ring(F)(v,N))/f.denominator().change_ring(F)(v,N)
    def lf(f):
        def pol(p):return R([cf(c) for c in p.list()])
        return K(pol(f.numerator()))/pol(f.denominator())
    def shift(f):return K(f.numerator()(v**2*Z))/f.denominator()(v**2*Z)
    def embed(f):return K(R(f.numerator().list()))/R(f.denominator().list())
    low=fixed['lower_indices'];top=fixed['top_indices'];M=fixed['connection'].apply_map(embed).change_ring(K)
    flux=vector(K,14);columns_checked=0;defect_replays=0
    for col,source in zip(data['columns'],fixed['projected_source_columns']):
        r=col['color'];B=vector(K,14)
        for piece in col['moving_flux_pieces']:
            j=piece['pole_orbit_index'];alpha=1/(v**(2*j-2)*N**2)
            B+=vector(K,[values[i] for i in piece['coefficient_nodes']])*(K(1)/(Z-alpha)-1/(x0-alpha))
        B+=vector(K,[values[i] for i in col['lower_zero_flux_nodes']])*(K(1)/Z-1/x0)
        for c,rec in zip(col['residual_parameter_nodes'],law['records']):
            for i,f in zip(top,rec['flux']):B[i]+=values[c]*lf(f)
        ds=[[values[i] for i in row] for row in col['defect_nodes']];defect=vector(K,14)
        for g,a in enumerate([K(1)/Z,K(1)/(Z-1/(v**4*N**2)),K(1)/(Z-1/v**2),K(1)/(Z-1/v**2)**2]):
            for i,c in zip(low,ds[g]):defect[i]+=c*a
        for g,a in enumerate([K(1),K(1)/Z,K(1)/(Z-1/(v**4*N**2)),K(1)/(Z-1/v**2),K(1)/(Z-1/v**2)**2,K(1)/(Z-F(1)/2)]):
            for i,c in zip(top,ds[4][6*g:6*g+6]):defect[i]+=c*a
        for row,a in zip(ds[5:],[K(1),K(1)/(Z-F(1)/2)]):
            for i,c in zip(low,row):defect[i]+=c*a
        H=vector(K,[embed(f) for f in source])
        if B.apply_map(shift)*M-B+defect!=H:raise ArithmeticError('independent actual14 expanded source replay differs')
        columns_checked+=1;defect_replays+=14
        flux+=values[data['weight_nodes'][r]]*B
    if flux.apply_map(shift)*M-flux!=vector(K,[embed(f) for f in fixed['target']]):raise ArithmeticError('independent fixed original14 quotient flux replay differs')
    # Corrupt a source flux coefficient and ensure the full matrix replay
    # detects it, independently of the certificate's zero-coefficient sums.
    corrupted=vector(K,flux);corrupted[4]+=1
    if corrupted.apply_map(shift)*M-corrupted==fixed['target']:raise ArithmeticError('corrupted actual source flux was accepted')
    report=dict(knot='8_11',original_tensor_coordinates=[0,4],actual_quotient_dimension=14,
        exact_char0_previous_scalar_coefficient_equalities=checks,scalar_zero_pole_sign=-1,scalar_base_self1_self2_sign=1,
        independent_expanded_original_source_fiber_columns=columns_checked,
        independent_full14_coordinate_fiber_replays=defect_replays,
        original_fixed_Ahat_coupled14_fiber_replayed=True,corrupted_flux_rejected=True,
        fiber=dict(prime=1000003,v=2,N=3,formal_index='X3'),
        target_sha256=data['report']['target_sha256'],characteristic_zero_full_flux_replayed=False,
        full16_state_flux_found=False,boundaries_certified=False,ann_all_proved=False,seconds=time.perf_counter()-start)
    save(dict(report=report,fiber_flux=flux),str(OUT/'component4_independent_source_replay.sobj'))
    (OUT/'component4_independent_source_replay.json').write_text(json.dumps(report,indent=2)+'\n');print(json.dumps(report),flush=True)

if __name__=='__main__':main()

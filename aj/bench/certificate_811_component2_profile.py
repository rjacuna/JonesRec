"""Actual source coordinate2 cuts the middle positive two-index vertex.

Verify dependence profiles before choosing the next elimination order.
These source ratios are not an operator or annihilation certificate.
"""
import json,sys,time
from pathlib import Path
ROOT=Path(__file__).resolve().parents[2];sys.path[:0]=[str(ROOT/'aj'),str(ROOT/'aj/bench')]
from sage.all import load,save
from certificate_811_local import OUT


def main():
    start=time.perf_counter();s=load(str(OUT/'network_flat_state.sobj'));K=s['transports'][0].base_ring();gs=K.ring().gens()
    entries={}
    for i,(rho,M) in enumerate(zip(s['scalar_index_ratios'],s['transports'][:3])):
        entries[f'index{i+1}_diagonal']=rho*M[2,2]
        entries[f'index{i+1}_cross02']=rho*M[0,2]
    entries['color02']=s['transports'][3][0,2];entries['color22']=s['transports'][3][2,2]
    profiles={k:dict(numerator_degrees=[int(f.numerator().degree(x)) for x in gs],
      denominator_degrees=[int(f.denominator().degree(x)) for x in gs],
      numerator_terms=len(f.numerator().dict()),denominator_terms=len(f.denominator().dict())) for k,f in entries.items()}
    left=entries['index2_diagonal'];right=entries['index3_diagonal']
    left_independent_V3=not left.numerator().degree(gs[4]) and not left.denominator().degree(gs[4])
    right_independent_V1V2=all(not right.numerator().degree(x) and not right.denominator().degree(x) for x in gs[2:4])
    if not left_independent_V3 or not right_independent_V1V2:raise ArithmeticError('actual top vertex fails expected cut profile')
    report=dict(knot='8_11',state_coordinate=2,variables=list(map(str,gs)),dependence_profiles=profiles,
      actual_diagonal_left_right_decoupling_verified=True,
      source_top_vertex='positive two-index vertex(n,k2,k3) has fixed endpoint j=n+1',
      next_elimination='firstaxis unchanged; secondaxis2-chart independentX3; thirdaxis scalar independentX1/X2',
      operator_conditions_checked=False,full16_state_flux_found=False,boundaries_certified=False,
      ann_all_proved=False,seconds=time.perf_counter()-start)
    save(dict(entries=entries,report=report),str(OUT/'component2_source_cut_profile.sobj'))
    (OUT/'component2_source_cut_profile.json').write_text(json.dumps(report,indent=2)+'\n')
    print(json.dumps(report),flush=True)


if __name__=='__main__':main()

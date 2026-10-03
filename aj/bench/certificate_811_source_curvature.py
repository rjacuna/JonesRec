"""Independent exact mixed-curvature audit of actual weighted16 transports.

Checks every index/index and color/index pair before quotienting. Identically
zero rational matrices yield no extra source relations. Original denominator
objects and shift provenance are retained; this is algebra, not AnnAll.
"""
import json,sys,time
from pathlib import Path
ROOT=Path(__file__).resolve().parents[2];sys.path[:0]=[str(ROOT/'aj'),str(ROOT/'aj/bench')]
from sage.all import load,save,matrix
from certificate_811_local import OUT

def main():
    start=time.perf_counter();network=load(str(OUT/'network_flat_state.sobj'));K=network['field'];gs=list(map(K,K.ring().gens()));v=gs[0]
    def shift(f,d):
        xs=list(gs);xs[d+2 if d<3 else 1]*=v
        return K(f.numerator()(*xs))/f.denominator()(*xs)
    # Mj shifted along i times Mi is the actual column-state pullback for
    # first i, then j. Reverse matrix composition is essential here too.
    actual=[M*network['scalar_index_ratios'][i] if i<3 else M*network['scalar_color_ratio'] for i,M in enumerate(network['transports'])];records=[]
    for i in range(4):
        for j in range(i+1,4):
            left=actual[j].apply_map(lambda f:shift(f,i))*actual[i]
            right=actual[i].apply_map(lambda f:shift(f,j))*actual[j]
            curvature=left-right;nonzero=[(a,b) for a in range(16) for b in range(16) if curvature[a,b]]
            rec=dict(first_direction=i,second_direction=j,coefficient_order='sigma_i(Mj)*Mi - sigma_j(Mi)*Mj',nonzero_positions=nonzero,identically_zero=not nonzero,seconds=time.perf_counter()-start)
            records.append(dict(report=rec,left=left,right=right,curvature=curvature));save(dict(original_actual_weighted_transports=actual,original_denominators=[[f.denominator() for f in M.list()] for M in actual],records=records,partial=len(records)<6),str(OUT/'actual_weighted16_curvature.sobj'));print(json.dumps(rec),flush=True)
    report=dict(status='all_mixed_curvatures_identically_zero' if all(r['report']['identically_zero'] for r in records) else 'nonzero_curvature_source_constraints_found',pairs=[r['report'] for r in records],characteristic_zero=True,formal_variables=list(map(str,K.ring().gens())),actual_full16_source=True,no_state_independence_assumed=True,source_quotient_curvature_not_tested=True,source_boundary_relations_unresolved=True,ann_all_proved=False,seconds=time.perf_counter()-start)
    (OUT/'actual_weighted16_curvature.json').write_text(json.dumps(report,indent=2)+'\n');print(json.dumps(report),flush=True)
if __name__=='__main__':main()

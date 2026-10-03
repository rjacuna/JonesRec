"""Mixed curvature constraints of the actual integrated affine56 source.

A nonzero rational row is a possible actual-source relation, not a free-state
independence assumption. Formal matrices and original guards are retained;
actual finite source annihilation is tested on valid transport ranges only.
"""
import json,sys,time
from itertools import combinations
from pathlib import Path
ROOT=Path(__file__).resolve().parents[2];sys.path[:0]=[str(ROOT/'aj'),str(ROOT/'aj/bench')]
from sage.all import GF,load,save,matrix
from certificate_811_local import OUT

def main():
    start=time.perf_counter();data=load(str(OUT/'actual_integrated_first_affine56.sobj'));M=data['transports'];K=data['field'];v,N,Y,Z=map(K,K.ring().gens());records=[];F=GF(1000003)
    def shift(f,d):
        xs=[v,v*N if d==3 else N,v**2*Y if d==1 else Y,v**2*Z if d==2 else Z]
        return K(f.numerator()(*xs))/f.denominator()(*xs)
    def ev(f,xs):
        den=f.denominator().change_ring(F)(*xs)
        if not den:raise ArithmeticError('curvature denominator guard failed')
        return F(f.numerator().change_ring(F)(*xs))/den
    for i,j in combinations([1,2,3],2):
        C=M[j].apply_map(lambda f:shift(f,i))*M[i]-M[i].apply_map(lambda f:shift(f,j))*M[j];positions=[(a,b) for a in range(56) for b in range(56) if C[a,b]];actualchecks=0
        for source in data['actual_source_states']:
            n=source['n'];k2=source['k2'];k3=source['k3']
            if (1 in [i,j] and k2>=n) or (2 in [i,j] and k3>=n):continue
            xs=[F(4),F(4)**n,F(4)**(2*k2),F(4)**(2*k3)]
            if any(C.apply_map(lambda f:ev(f,xs)).change_ring(F)*source['state']):raise ArithmeticError('actual integrated curvature does not kill checked source')
            actualchecks+=1
        rank=int(C.apply_map(lambda f:ev(f,[F(2),F(3),F(5),F(7)])).change_ring(F).rank());rec=dict(directions=[i,j],nonzero_entries=len(positions),nonzero_rows=sorted({a for a,b in positions}),nonzero_columns=sorted({b for a,b in positions}),identically_zero_characteristic_zero=not positions,rank_at_generic_modular_point=rank,actual_source_checks=actualchecks,seconds=time.perf_counter()-start);records.append(dict(report=rec,curvature=C,original_denominators=[f.denominator() for f in C.list()]));save(dict(records=records,actual_original_transports=M,source_definition=data['source_definition'],partial=len(records)<3),str(OUT/'actual_integrated_affine56_curvature.sobj'));print(json.dumps(rec),flush=True)
    report=dict(status='nonzero_actual_source_curvature_constraints' if any(r['report']['nonzero_entries'] for r in records) else 'integrated_affine56_is_rationally_flat',pairs=[r['report'] for r in records],characteristic_zero_matrices=True,generic_point_ranks_not_char0_rank_proofs=True,actual_state_independence_not_assumed=True,source_constraints_kernel_binding_complete=False,other_born_strata_retained_separately=True,ann_all_proved=False,seconds=time.perf_counter()-start);(OUT/'actual_integrated_affine56_curvature.json').write_text(json.dumps(report,indent=2)+'\n');print(json.dumps(report),flush=True)
if __name__=='__main__':main()

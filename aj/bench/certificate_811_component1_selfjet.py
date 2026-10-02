"""Exact full self-jet inverse avoiding arbitrary residual pivot poles."""
import json,sys,time
from pathlib import Path
ROOT=Path(__file__).resolve().parents[2];sys.path[:0]=[str(ROOT/'aj'),str(ROOT/'aj/bench')]
from sage.all import load,save,matrix,block_matrix
from certificate_811_local import OUT


def main():
    start=time.perf_counter();r=load(str(OUT/'component1_residual_universal.sobj'))
    K=r['field'];v,N=map(K,K.ring().gens());x0=v**2*N**2;A=1-x0
    S1,S2=r['matrix_decomposition'][2:];Sinv=S2.inverse();L1=A*S1+v**2*S2
    CZ1=x0/(v**2*A)*Sinv;CZ2=-x0/(v**2*A**2)*Sinv*L1*Sinv
    inverse=block_matrix([[CZ1/x0,CZ1],[Sinv/A+CZ2/x0,CZ2]])
    forward=block_matrix([[r['linear_maps'][2],r['linear_maps'][3]],
                          [r['zero_maps'][2],r['zero_maps'][3]]])
    if forward*inverse!=matrix.identity(K,16) or inverse*forward!=matrix.identity(K,16):
        raise ArithmeticError('self-jet inverse failed exact symbolic replay')
    factors=set()
    for f in inverse.list():
        for p,m in f.denominator().factor():factors.add(p)
    guards=[]
    for p in factors:
        support=list(p.dict());tops=[e for e in support if all(e==a or(e[0]>a[0] and e[1]>=a[1]) for a in support)]
        guards.append(dict(terms=[[list(map(int,e)),str(c)] for e,c in p.dict().items()],
           dominant_exponent=list(map(int,tops[0])) if tops else None,
           Nat_specialized_unique_leading_term=bool(tops)))
    report=dict(parameters_formal=['v','N'],selfjet_size=16,exact_two_sided_inverse_verified=True,
      distinct_denominator_factors=len(guards),denominator_term_counts=[len(g['terms']) for g in guards],
      all_denominators_Nat_dominant=all(g['Nat_specialized_unique_leading_term'] for g in guards),
      actual_kernel_guards_proved=False,fixed_Ahat_conditions_checked=False,ann_all_proved=False,
      seconds=time.perf_counter()-start)
    save(dict(field=K,self2_inverse=Sinv,selfjet_forward=forward,selfjet_inverse=inverse,
      denominator_guards=guards,report=report),str(OUT/'component1_selfjet_universal.sobj'))
    (OUT/'component1_selfjet_universal.json').write_text(json.dumps(dict(report=report,guards=guards),indent=2)+'\n')
    print(json.dumps(report),flush=True)


if __name__=='__main__':main()

"""Inventory every coefficient denominator of the complete closure source bank.

Exact factor products are retained for kernel reflection. A producer replay
does not discharge the Lean coefficient bindings or actual-source identities.
"""
import json,sys,time
from pathlib import Path
ROOT=Path(__file__).resolve().parents[2];sys.path[:0]=[str(ROOT/'aj'),str(ROOT/'aj/bench')]
from sage.all import QQ,PolynomialRing,lcm
from certificate_811_target_symbolic_closure_probe import source_bank
OUT=ROOT/'out/holonomic_source/parallel_811'


def terms(p):return [[list(map(int,e)),str(c.numerator()),str(c.denominator())] for e,c in sorted(p.dict().items())]


def main():
    started=time.perf_counter();rows,inputs,labels=source_bank();R=PolynomialRing(QQ,names=('v','N'));v,N=R.gens()
    atoms=[('v_ne',v),('N_ne',N),('plus',v+1),('minus',v-1),('colorPlus',v*N+1),('colorMinus',v*N-1),
        ('color2Plus',v**2*N+1),('color2Minus',v**2*N-1),('oddPlus',v**3*N**2+1),('oddMinus',v**3*N**2-1),
        ('frame',2*v**2*N**2-1),('half',2*N**2-1),('indexHalf',v**2-2),('mixedHalf',v**4*N**2-2),
        ('evenPlus',v**2*N**2+1),('extra',v**4*N**2-v**2+1),('extra2',v**4*N**4-v**2*N**2-N**2+1)]
    unique=[];lookup={};references=[]
    for i,row in enumerate(rows):
        for j,f in enumerate(row):
            if not f:continue
            den=R(f.denominator())
            if den not in lookup:
                scale=lcm([c.denominator() for c in den.coefficients()]);integer=den*scale;rest=integer;factors=[]
                for k,(_,p) in enumerate(atoms):
                    exponent=0
                    while True:
                        quotient,remainder=rest.quo_rem(p)
                        if remainder:break
                        rest=quotient;exponent+=1
                    if exponent:factors.append([k,exponent])
                if not rest.is_constant() or not rest:raise ArithmeticError('unproved denominator factor: '+str(rest))
                unit=QQ(rest);replay=R(unit)
                for k,e in factors:replay*=atoms[k][1]**e
                if replay!=integer:raise ArithmeticError('literal denominator product failed')
                lookup[den]=len(unique);unique.append(dict(index=len(unique),literal_terms=terms(integer),
                    clearing_scale=str(scale),rational_unit=[str(unit.numerator()),str(unit.denominator())],multiplicities=factors))
            references.append([i,j,lookup[den]])
    report=dict(status='exact_complete_closure_source_denominator_inventory',variables=['v','N'],source_rows=len(rows),
        source_labels=labels,atoms=[dict(field=name,literal_terms=terms(p)) for name,p in atoms],denominators=unique,
        coordinate_references=references,inputs=inputs,exact_factor_products_checked=True,
        coefficient_denominators_kernel_bound=False,actual_source_relations_kernel_bound=False,
        generic_target_closure_proved=False,seconds=time.perf_counter()-started)
    path=OUT/'actual_raw9_complete_source_denominator_inventory.json'
    if path.exists():raise ValueError('immutable denominator inventory already exists')
    path.write_text(json.dumps(report,indent=2)+'\n')
    print(json.dumps(dict(status=report['status'],source_rows=len(rows),unique_denominators=len(unique),
        coefficient_references=len(references),seconds=report['seconds'])),flush=True)


if __name__=='__main__':main()

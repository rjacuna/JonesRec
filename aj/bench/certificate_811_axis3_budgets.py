"""Exact individual-column polynomial budgets (not fixed target budgets)."""
import json,sys,time
from pathlib import Path
ROOT=Path(__file__).resolve().parents[2];sys.path[:0]=[str(ROOT/'aj'),str(ROOT/'aj/bench')]
from sage.all import load,lcm,ZZ
from certificate_811_local import OUT


def main():
    start=time.perf_counter();d=load(str(OUT/'axis3_normalized_columns_partial.sobj'));rows=[]
    for col in d['columns']:
        fs=sum(col['defect_coefficients'],[]);P=d['field'].ring();xs=P.gens()
        polys=[f.numerator() for f in fs]+[f.denominator() for f in fs]
        # q/v and N Laurent exponents have already been cleared in each
        # normalized fraction. Rational coefficient clearing is separate.
        scales=[lcm([c.denominator() for c in p.coefficients()]) for p in polys]
        masses=[sum(abs(ZZ(c*s)) for c in p.coefficients()) for p,s in zip(polys,scales)]
        record=dict(color=col['color'],numerator_degree_box=[max([0]+[int(f.numerator().degree(x)) for f in fs]) for x in xs],
          denominator_degree_box=[max([0]+[int(f.denominator().degree(x)) for f in fs]) for x in xs],
          max_numerator_monomials=max(len(f.numerator().dict()) for f in fs),
          max_denominator_monomials=max(len(f.denominator().dict()) for f in fs),
          max_integral_numerator_l1=str(max(masses[:32])),max_integral_denominator_l1=str(max(masses[32:])),
          max_rational_clearing_scale=str(max(scales)),all_exponents_even=all(all(all(int(e)%2==0 for e in exponent) for exponent in p.dict()) for p in polys))
        rows.append(record)
    report=dict(parameters=['v','N'],colors_completed=len(rows),column_budgets=rows,
      common_denominator_computed=False,fixed_target_numerator_budgets_available=False,
      characteristic_zero_fixed_target_zero_proved=False,ann_all_proved=False,seconds=time.perf_counter()-start)
    (OUT/'axis3_normalized_column_budgets.json').write_text(json.dumps(report,indent=2)+'\n')
    print(json.dumps(report),flush=True)


if __name__=='__main__':main()

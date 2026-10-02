"""Independent plain-Python exact polynomial bindings and tamper check.

Fraction coefficients and sparse dictionaries replay all cleared zeros
and original rational cross identities without Sage or the producer DAG.
Recorded pre-product denominator guards are retained, not proved here.
"""
import json,time
from pathlib import Path
from fractions import Fraction

OUT=Path(__file__).resolve().parents[2]/'out/holonomic_source/parallel_811'
def polynomial(rows):return {tuple(e):Fraction(n)/Fraction(d) for e,n,d in rows}
def add(a,b):
    c=dict(a)
    for e,x in b.items():c[e]=c.get(e,0)+x
    return {e:x for e,x in c.items() if x}
def multiply(a,b):
    c={}
    for e,x in a.items():
        for f,y in b.items():
            z=tuple(i+j for i,j in zip(e,f));c[z]=c.get(z,0)+x*y
    return {e:x for e,x in c.items() if x}
def main():
    st=time.perf_counter();a=json.loads((OUT/'component4_residual_portable.json').read_text());cross=zero=guards=0
    scaling_checks=0;guard_scaling_checks=0
    for r in a['identities']:
        D=polynomial(r['denominator']);scale=Fraction(r['integer_clearing_scale']);ps=[polynomial(z) for z in r['cleared_integer_polynomials']];s={}
        for term,original,factor in zip(r['terms'],r['original_rational_terms'],r['term_integer_scales']):
            factor=int(factor)
            if factor<=0:raise AssertionError('term scaling not positive')
            for field in ['numerator','denominator']:
                scaled={e:c*factor for e,c in polynomial(original[field]).items()}
                if scaled!=polynomial(term[field]):raise AssertionError('original rational term scaling provenance')
                if any(c.denominator!=1 for c in polynomial(term[field]).values()):raise AssertionError('term coefficient nonintegral')
            scaling_checks+=1
        for guard,original,factor in zip(r['source_factor_denominator_guards'],r['source_factor_denominator_original_guards'],r['source_factor_denominator_integer_scales']):
            factor=int(factor)
            if factor<=0 or polynomial(guard)!={e:c*factor for e,c in polynomial(original).items()}:raise AssertionError('original source guard scaling provenance')
            guard_scaling_checks+=1
        for term,cleared in zip(r['terms'],ps):
            s=add(s,cleared);left=multiply(cleared,polynomial(term['denominator']));right={e:c*scale for e,c in multiply(polynomial(term['numerator']),D).items()}
            if left!=right:raise AssertionError('original-term cross identity')
            cross+=1
        if s:raise AssertionError('cleared polynomial notzero')
        zero+=1;guards+=len(r['source_factor_denominator_guards'])
    r=a['identities'][0];term=r['terms'][0];bad=add(polynomial(term['numerator']),{(0,0,0,0,0):Fraction(1)})
    left=multiply(polynomial(r['cleared_integer_polynomials'][0]),polynomial(term['denominator']))
    right={e:c*Fraction(r['integer_clearing_scale']) for e,c in multiply(bad,polynomial(r['denominator'])).items()}
    if left==right:raise AssertionError('tampered original numerator accepted')
    report=dict(independent_sparse_rational_coefficient_replay=True,exact_cleared_zeros=zero,
        exact_original_term_cross_checks=cross,explicit_preproduct_source_guards=guards,
        exact_term_integer_scaling_checks=scaling_checks,exact_source_guard_integer_scaling_checks=guard_scaling_checks,
        original_numerator_tamper_rejected=True,lean_kernel_checked=False,ann_all_proved=False,seconds=time.perf_counter()-st)
    (OUT/'component4_residual_portable_audit.json').write_text(json.dumps(report,indent=2)+'\n');print(json.dumps(report))
if __name__=='__main__':main()

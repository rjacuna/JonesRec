"""Reproduce the figure-eight telescope and compare the stored CRT operator.

Run with Sage. This reports exact algebra and finite checks, not a completed
all-color knot certificate. --braid checks the normalization in four colors.
"""
import sys,json,argparse
from pathlib import Path
ROOT=Path(__file__).resolve().parents[3]
sys.path[:0]=[str(ROOT/'aj'),str(ROOT)]
from telescoping import *
from reduce_sage import coefficients


def term(n,k):
    t=K(1)
    for j in range(1,k+1):
        t*=K(q)**n+K(q)**(-n)-K(q)**j-K(q)**(-j)
    return t


def value(n):
    return sum(term(n,k) for k in range(n))


def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--braid',action='store_true')
    args=ap.parse_args()
    r=search(*figure_eight_ratios(),2,2)
    a,b=r['coefficients'],r['certificate']
    h=-K(b(1))
    p=homogenize(a,h)
    # Stored A acts on index n with color N=n+1.
    p=[shifted(x,1) for x in p]
    data=json.loads((ROOT/'out/qholo/4_1_ahat.json').read_text())
    g=coefficients({tuple(row[:3]):row[3] for row in data['coefficients']})
    assert len(p)==len(g) and all(x*g[-1]==y*p[-1] for x,y in zip(p,g))
    braid=[]
    if args.braid:
        from skein.recoupling import A,coloured_jones_le,qint
        for n in range(1,5):
            f=value(n)
            expected=f.numerator()(A**(-4),1)/f.denominator()(A**(-4),1)
            assert expected==coloured_jones_le([1,-2,1,-2],3,n)/qint(n)
            braid.append(n)
    report=dict(status='algebra_and_finite_validation_only',
        inhomogeneous_order=len(a)-1,homogeneous_order=len(p)-1,
        boundary=rational_json(h),homogeneous_coefficients=[rational_json(x) for x in p],
        stored_candidate=str(ROOT/'out/qholo/4_1_ahat.json'),
        exact_proportionality=True,color_index_shift=1,braid_colors_checked=braid,
        all_color_knot_certificate=False,
        outstanding=['formal summand shift/support/specialization proofs',
                     'all-color identification of the sum with the braid invariant'])
    out=ROOT/'out/telescoping/figure_eight_comparison.json'
    out.parent.mkdir(parents=True,exist_ok=True)
    out.write_text(json.dumps(report,indent=2)+'\n')
    print('Order 2 inhomogeneous -> order 3 homogeneous; exact match with CRT Ahat after N=n+1.')
    print('All-color knot certificate: still requires the source bridge.')

if __name__=='__main__':
    main()

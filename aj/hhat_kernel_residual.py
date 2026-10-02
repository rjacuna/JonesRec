"""Combine Hhat shifts before expanding the Jones source inside Habiro inversion.

w(k+1,i)/w(k,i) = -q^2 Q Z / ((Z-q Q)(1-q^3 Q Z)),
Q=q^k, Z=q^i, q=A^-4. The formula holds on overlapping nonzero
kernel support. Boundary points must be handled by cleared identities.
A nonzero residual weight does NOT mean Hhat C is nonzero: summation and
Jones-source cancellations remain. Modular profiles are diagnostics only.
"""
import argparse,json,time
from pathlib import Path


def kernel_ratio(q,Q,Z):
    return -q**2*Q*Z/((Z-q*Q)*(1-q**3*Q*Z))


def residual_at(operator,q_value,Q_value,prime):
    """Exact cleared residual in GF(p)[Z], specialized only in q and Q.

    Coefficients use the stored C(k) convention, with no color-N shift.
    Z and therefore the inverse-transform index remain symbolic.
    """
    from sage.all import GF,PolynomialRing
    F=GF(prime)
    if not F.is_prime_field(): raise ValueError('prime field required')
    q,Q=F(q_value),F(Q_value)
    if not q or not Q: raise ValueError('nonzero q and Q required')
    S=PolynomialRing(F,'Z');Z=S.gen()
    if not operator: raise ValueError('nonzero operator required')
    order=max(b for b,j,e in operator)
    es={e for b,j,e in operator};js={j for b,j,e in operator}
    qps={e:q**e for e in es};Qps={j:Q**j for j in js}
    coefficients=[F(0)]*(order+1)
    for (b,j,e),c in operator.items(): coefficients[b]+=F(c)*qps[e]*Qps[j]
    factors=[(Z-q**(s+1)*Q)*(1-q**(s+3)*Q*Z) for s in range(order)]
    suffix=[S(1)]*(order+1)
    for s in range(order-1,-1,-1): suffix[s]=factors[s]*suffix[s+1]
    numerator=sum(coefficients[b]*(-1)**b*q**(b*(b+3)//2)*Q**b*Z**b*suffix[b]
                  for b in range(order+1))
    return numerator,suffix[0]


def main(argv=None):
    from pretty import load
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('knot')
    parser.add_argument('--prime',type=int,default=8388593)
    parser.add_argument('--q',type=int,default=2)
    parser.add_argument('--Q',type=int,default=3)
    parser.add_argument('--output',type=Path,required=True)
    args=parser.parse_args(argv)
    op,_=load(args.knot,'C');start=time.perf_counter()
    num,den=residual_at(op,args.q,args.Q,args.prime)
    result=dict(knot=args.knot,seconds=time.perf_counter()-start,
                prime=args.prime,q=args.q,Q=args.Q,Z='q^i remains symbolic',
                numerator_degree=int(num.degree()),denominator_degree=int(den.degree()),
                numerator_coefficients=list(map(int,num.list())),
                pointwise_weight_zero=not bool(num),
                all_index_annihilation_certified=False,
                status='specialized_inverse_kernel_residual; Jones-source summation remains')
    args.output.parent.mkdir(parents=True,exist_ok=True)
    args.output.write_text(json.dumps(result,indent=2)+'\n')
    print(json.dumps(result,indent=2))
    return result


if __name__=='__main__': main()

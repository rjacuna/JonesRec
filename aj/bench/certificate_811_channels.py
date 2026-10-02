"""Search local shift laws for 8_11's two-incident-index Newton channels.

The source is explicit and independently evaluable. No output annihilator is
assumed. Source support and endpoint regularization remain separate tasks.
"""
import argparse
import json
from pathlib import Path
import sys
import time
ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT/'aj'))
from sage.all import QQ, PolynomialRing, lcm, save
from multitelescoping import Problem
from certificate_811_local import OUT


def setup(alpha):
    B = PolynomialRing(QQ, names=('v','N','V','W'))
    K = B.fraction_field()
    R = PolynomialRing(K, 'D')
    L = R.fraction_field()
    T = PolynomialRing(QQ, names=('v','N','V','W','D'))
    F = T.fraction_field()
    v,N,V,W,D = map(F,T.gens())
    qi = lambda x: (x-1/x)/(v-1/v)
    rk = qi(v*D*V)*qi(D/V)
    rd = (-1 if alpha % 2 else 1)*v**(2*alpha)*D**(2*alpha)*qi(v**3*D**2)/qi(v*D**2)
    for x in [V,W]:
        rd *= qi(v*D*x)/qi(v*D/x)
    def nest(f):
        f = F(f)
        def poly(p):
            return sum((K(c*prod_base(es))*R.gen()**es[4] for es,c in p.dict().items()), R(0))
        def prod_base(es):
            out = B(1)
            for x,e in zip(B.gens(),es[:4]):
                out *= x**e
            return out
        return L(poly(f.numerator()))/poly(f.denominator())
    rk,rd = map(nest, [rk,rd])
    v,N,V,W = B.gens()
    D = R.gen()
    def sn(f):
        f = L(f)
        def poly(p):
            return R({e:K(c.numerator()(v,N,v*V,W))/c.denominator()(v,N,v*V,W)
                      for e,c in p.dict().items()})
        return L(poly(f.numerator()))/poly(f.denominator())
    def sk(f):
        f = L(f)
        return L(f.numerator()(v*D))/f.denominator()(v*D)
    problem = Problem(R,rk,[rd],sn,[sk])
    gauge = L(D**2-V**2)*(D**2-W**2)*(D-v*N)/(v**2*D**4-1)*L(D)**(-2*alpha)
    return problem,gauge


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--alpha',type=int,choices=[-1,2],default=-1)
    ap.add_argument('--order',type=int)
    ap.add_argument('--degree',type=int)
    ap.add_argument('--exact',action='store_true')
    args = ap.parse_args()
    OUT.mkdir(parents=True, exist_ok=True)
    p,gauge = setup(args.alpha)
    parameters = dict(v=2,N=3,V=5,W=7)
    records = []
    for order in ([args.order] if args.order is not None else [1,2,3,4]):
        rel,_ = p.relative(order)
        d = p.L(lcm([x.denominator() for x in rel]))/gauge
        degrees = ([args.degree] if args.degree is not None else [8,16,24])
        for degree in degrees:
            start = time.perf_counter()
            if args.exact:
                result = p.search(order,degree,[d],kernel_method='bareiss')
                record = dict(order=order,degree=degree,status='bounded_ansatz_failed' if result is None
                              else 'exact_two_index_channel_identity_verified')
                if result:
                    if not p.verify(result['coefficients'],result['certificates']):
                        raise ArithmeticError('exact local channel replay failed')
                    save(result,str(OUT/f'channel_{args.alpha}_order{order}_degree{degree}.sobj'))
                    record['matrix_shape'] = list(map(int,result['matrix_shape']))
            else:
                record = p.probe(order,degree,parameters,1000003,[d])
            record.update(alpha=args.alpha,seconds=time.perf_counter()-start,
                          boundaries_certified=False,fixed_Ahat_certified=False)
            records.append(record)
            print(json.dumps(record),flush=True)
    name=f'channel_{args.alpha}_'+('exact' if args.exact else 'probes')+'.json'
    (OUT/name).write_text(json.dumps(records,indent=2)+'\n')


if __name__ == '__main__':
    main()

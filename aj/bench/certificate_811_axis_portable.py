"""Portable cleared polynomial identities for the scalar quotient stage."""
import json
from pathlib import Path
import sys
import time
ROOT=Path(__file__).resolve().parents[2]
sys.path[:0]=[str(ROOT/'aj'),str(ROOT/'aj/bench')]
from sage.all import QQ,ZZ,PolynomialRing,load,lcm
from certificate_811_local import OUT


def main():
    start=time.perf_counter();r=load(str(OUT/'axis1_quotient_formal.sobj'))
    T=PolynomialRing(QQ,names=('v','N','X1','X2','X3'));F=T.fraction_field()
    v,N,X1,X2,X3=map(F,T.gens())
    def coefficient(c):return F(c.numerator()(v,N,X2,X3))/c.denominator()(v,N,X2,X3)
    def poly(p):return sum((coefficient(c)*X1**i for i,c in enumerate(p)),F(0))
    def flatten(f):return poly(f.numerator())/poly(f.denominator())
    def encoded(p):
        return [[list(map(int,e)),str(c.numerator()),str(c.denominator())] for e,c in p.dict().items()]
    rho=flatten(r['first_axis_ratio']);p2=1/(v**4*N**2);identities=[]
    for direction,records in zip(['k2','k3','n'],r['records']):
        for component,rec in enumerate(records):
            b=flatten(rec['flux']);shifted=b.numerator()(v,N,v**2*X1,X2,X3)/\
                b.denominator()(v,N,v**2*X1,X2,X3)
            terms=[flatten(rec['source_basis']),-rho*shifted,b,
                   -coefficient(rec['remainder'][0]),-coefficient(rec['remainder'][1])/(X1-p2)]
            denominator=lcm([f.denominator() for f in terms]);polys=[T(f*denominator) for f in terms]
            if sum(polys,T(0)):raise ArithmeticError('portable quotient cleared polynomial replay failed')
            scale=lcm([c.denominator() for p in polys for c in p.coefficients()])
            integers=[p*scale for p in polys]
            budget=[max([0]+[int(p.degree(x)) for p in integers if p]) for x in T.gens()]
            identity=dict(direction=direction,component=component,
                          terms=[dict(numerator=encoded(f.numerator()),denominator=encoded(f.denominator())) for f in terms],
                          denominator=encoded(denominator),integer_clearing_scale=str(scale),
                          cleared_integer_polynomials=[encoded(p) for p in integers],
                          degree_box=budget,height_bound=str(max([0]+[abs(int(c)) for p in integers for c in p.coefficients()])),
                          l1_height_bound=str(sum(abs(int(c)) for p in integers for c in p.coefficients())),
                          monomial_counts=[len(p.dict()) for p in integers],exact_polynomial_replay=True)
            identities.append(identity)
    artifact=dict(schema='JonesRec.scalar_quotient.polynomial.v1',variables=list(T.variable_names()),
                  coordinate_order=['1','1/(X1-1/(v^4*N^2))'],
                  identity_convention='source_basis-rho1*shift_k1(flux)+flux-remainder0-remainder1/(X1-p2)=0',
                  source_network='actual 8_11 scalar component0 of triangular four-vertex tensor state',
                  source_artifact='axis1_quotient_formal.sobj',identities=identities,
                  unresolved=['finite support boundary sums','pole regularization at support corners',
                              'remaining scalar axes','all16 fixed Ahat flux components'],
                  lean_kernel_export_checked=False,ann_all_proved=False,seconds=time.perf_counter()-start)
    (OUT/'axis1_quotient_portable.json').write_text(json.dumps(artifact,indent=2)+'\n')
    print(json.dumps(dict(identities=len(identities),degree_boxes=[i['degree_box'] for i in identities],
                          monomial_counts=[i['monomial_counts'] for i in identities],
                          height_bounds=[i['height_bound'] for i in identities],seconds=artifact['seconds'])),flush=True)


if __name__=='__main__':main()

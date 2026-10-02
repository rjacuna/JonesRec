"""Portable exact cleared identities for the universal third zero-orbit map."""
import json,sys,time
from pathlib import Path
ROOT=Path(__file__).resolve().parents[2]
sys.path[:0]=[str(ROOT/'aj'),str(ROOT/'aj/bench')]
from sage.all import QQ,PolynomialRing,load,lcm
from certificate_811_local import OUT


def main():
    start=time.perf_counter();r=load(str(OUT/'axis3_zero_orbit_formal.sobj'))
    T=PolynomialRing(QQ,names=('v','N','X1','X2','X3'));F=T.fraction_field()
    v,N,X1,X2,X3=map(F,T.gens());p=1/(v**4*N**2);s=1/v**2;x0=v**2*N**2
    def coefficient(c):return F(c.numerator()(v,N))/c.denominator()(v,N)
    def flatten(f):
        def poly(p):return sum((coefficient(c)*X3**i for i,c in enumerate(p)),F(0))
        return poly(f.numerator())/poly(f.denominator())
    def encoded(p):
        return [[list(map(int,e)),str(c.numerator()),str(c.denominator())] for e,c in p.dict().items()]
    identities=[];M=r['connection'];Z=r['zero_pole_constraint'];maps=r['residual_maps']
    for row in range(8):
        for coordinate in range(8):
            # Preserve each original rational summand denominator, including
            # the connection entry, flux shift, and the original support poles.
            shiftb=1/(v**2*X3)-1/x0;b=1/X3-1/x0
            terms=[shiftb*flatten(M[row,coordinate]),-b if row==coordinate else F(0),
                   -coefficient(Z[row,coordinate])/X3,-coefficient(maps[0][row,coordinate]),
                   -coefficient(maps[1][row,coordinate])/(X3-p),
                   -coefficient(maps[2][row,coordinate])/(X3-s),
                   -coefficient(maps[3][row,coordinate])/(X3-s)**2]
            denominator=lcm([f.denominator() for f in terms]);polys=[T(f*denominator) for f in terms]
            if sum(polys,T(0)):raise ArithmeticError('universal zero-map portable replay failed')
            scale=lcm([c.denominator() for p in polys for c in p.coefficients()]);integers=[p*scale for p in polys]
            budget=[max([0]+[int(p.degree(x)) for p in integers if p]) for x in T.gens()]
            identities.append(dict(direction=f'ZROW{row}',component=coordinate,
                terms=[dict(numerator=encoded(f.numerator()),denominator=encoded(f.denominator())) for f in terms],
                denominator=encoded(denominator),integer_clearing_scale=str(scale),
                cleared_integer_polynomials=[encoded(p) for p in integers],degree_box=budget,
                height_bound=str(max([0]+[abs(int(c)) for p in integers for c in p.coefficients()])),
                l1_height_bound=str(sum(abs(int(c)) for p in integers for c in p.coefficients())),
                monomial_counts=[len(p.dict()) for p in integers],exact_polynomial_replay=True))
    artifact=dict(schema='JonesRec.scalar_quotient.polynomial.v1',variables=list(T.variable_names()),
        coordinate_order=['constant e0','constant e1','base e0','base e1','self e0','self e1','self2 e0','self2 e1'],
        identity_convention='shift_k3(B_row)*M3-B_row-zeroCoeff/X3-constant-base/(X3-p)-self/(X3-s)-self2/(X3-s)^2=0',
        source_network='actual 8_11 scalar quotient; arbitrary coefficient row C before fixed-target matching',
        source_artifact='axis3_zero_orbit_formal.sobj',identities=identities,
        zero_pole_constraint_rank=6,admissible_row_space_dimension=2,
        unresolved=['fixed Ahat coefficient conditions over QQ(v,N)','actual full16 state certificate',
                    'finite support boundary sums','regularization at support corners'],
        lean_kernel_export_checked=False,ann_all_proved=False,seconds=time.perf_counter()-start)
    (OUT/'axis3_zero_orbit_portable.json').write_text(json.dumps(artifact,indent=2)+'\n')
    print(json.dumps(dict(identities=len(identities),max_degree_box=[max(i['degree_box'][j] for i in identities) for j in range(5)],
        max_height=max(int(i['height_bound']) for i in identities),max_l1=max(int(i['l1_height_bound']) for i in identities),
        total_monomials=sum(sum(i['monomial_counts']) for i in identities),seconds=artifact['seconds'])),flush=True)


if __name__=='__main__':main()

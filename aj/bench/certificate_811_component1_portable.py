"""Portable128 characteristic-zero resonant residual identities for coordinate1."""
import json,sys,time
from pathlib import Path
ROOT=Path(__file__).resolve().parents[2];sys.path[:0]=[str(ROOT/'aj'),str(ROOT/'aj/bench')]
from sage.all import QQ,PolynomialRing,load,lcm
from certificate_811_local import OUT


def main():
    start=time.perf_counter();r=load(str(OUT/'component1_residual_universal.sobj'))
    T=PolynomialRing(QQ,names=('v','N','X1','X2','X3'));F=T.fraction_field();v,N,X1,X2,X3=map(F,T.gens())
    s=1/v**2;x0=v**2*N**2
    def coeff(c):return F(c.numerator()(v,N))/c.denominator()(v,N)
    def flatten(f):
        def poly(p):return sum((coeff(c)*X3**i for i,c in enumerate(p)),F(0))
        return poly(f.numerator())/poly(f.denominator())
    def encoded(p):return [[list(map(int,e)),str(c.numerator()),str(c.denominator())] for e,c in p.dict().items()]
    identities=[]
    for rec in r['records']:
        i=rec['coordinate'];kind=rec['kind'];maps=r['linear_maps'] if kind=='linear' else r['zero_maps']
        b=X3-x0 if kind=='linear' else 1/X3-1/x0
        sb=v**2*X3-x0 if kind=='linear' else 1/(v**2*X3)-1/x0
        for j in range(8):
            terms=[sb*flatten(r['connection'][i,j]),-b if i==j else F(0),
                -coeff(maps[0][i,j])/X3,-coeff(maps[1][i,j]),
                -coeff(maps[2][i,j])/(X3-s),-coeff(maps[3][i,j])/(X3-s)**2]
            D=lcm([f.denominator() for f in terms]);ps=[T(f*D) for f in terms]
            if sum(ps,T(0)):raise ArithmeticError('component1 portable identity failed')
            scale=lcm([c.denominator() for p in ps for c in p.coefficients()]);ps=[p*scale for p in ps]
            identities.append(dict(direction=('CLROW' if kind=='linear' else 'CZROW')+str(i),component=j,
                terms=[dict(numerator=encoded(f.numerator()),denominator=encoded(f.denominator())) for f in terms],
                denominator=encoded(D),integer_clearing_scale=str(scale),cleared_integer_polynomials=[encoded(p) for p in ps],
                degree_box=[max([0]+[int(p.degree(x)) for p in ps if p]) for x in T.gens()],
                height_bound=str(max([0]+[abs(int(c)) for p in ps for c in p.coefficients()])),
                l1_height_bound=str(sum(abs(int(c)) for p in ps for c in p.coefficients())),
                monomial_counts=[len(p.dict()) for p in ps],exact_polynomial_replay=True))
    artifact=dict(schema='JonesRec.scalar_quotient.polynomial.v1',variables=list(T.variable_names()),
        source_artifact='component1_residual_universal.sobj',coordinate_order=['constant e0','constant e1','base e0','base e1','self e0','self e1','self2 e0','self2 e1'],
        identity_convention='shift_k3(B_kind,row)*M1-B_kind,row-zeroCoeff/X3-constant-self/(X3-s)-self2/(X3-s)^2=0',
        source_network='actual8_11 statecoordinate1 quotient; arbitraryconstant coefficient rows',identities=identities,
        unresolved=['fixed Ahat coefficient matching overQQ(v,N)','allactualsupport denominator guards','remaining14statecomponents','finite-sum boundaries'],
        lean_kernel_export_checked=False,ann_all_proved=False,seconds=time.perf_counter()-start)
    (OUT/'component1_residual_portable.json').write_text(json.dumps(artifact,indent=2)+'\n')
    report=dict(identities=len(identities),max_degree_box=[max(i['degree_box'][j] for i in identities) for j in range(5)],
        max_height=max(int(i['height_bound']) for i in identities),max_l1=max(int(i['l1_height_bound']) for i in identities),
        total_monomials=sum(sum(i['monomial_counts']) for i in identities),seconds=artifact['seconds'])
    print(json.dumps(report),flush=True)


if __name__=='__main__':main()

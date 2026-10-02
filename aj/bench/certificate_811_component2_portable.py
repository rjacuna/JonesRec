"""Portable cleared identities for the two homogeneous source flux rows."""
import argparse,json,sys,time
from pathlib import Path
ROOT=Path(__file__).resolve().parents[2]
sys.path[:0]=[str(ROOT/'aj'),str(ROOT/'aj/bench')]
from sage.all import QQ,PolynomialRing,load,lcm
from certificate_811_local import OUT


def main():
    ap=argparse.ArgumentParser(description=__doc__);ap.add_argument('--include-chart',action='store_true')
    args=ap.parse_args();start=time.perf_counter();data=load(str(OUT/'component2_corrected_chart.sobj'))
    P=PolynomialRing(QQ,names=('v','N','X1','X2','X3'));F=P.fraction_field();v,N,X1,X2,X3=map(F,P.gens())
    def coeff(f):return F(f.numerator()(v,N,X3))/f.denominator()(v,N,X3)
    def flat(f):
        def pol(p):return sum((coeff(c)*X2**i for i,c in enumerate(p.list())),F(0))
        return pol(f.numerator())/pol(f.denominator())
    def encoded(p):return [[list(map(int,e)),str(c.numerator()),str(c.denominator())] for e,c in p.dict().items()]
    def shifted(f):return F(f.numerator()(v,N,X1,v**2*X2,X3))/f.denominator()(v,N,X1,v**2*X2,X3)
    old=load(str(OUT/'component2_third_chart.sobj'));basis=old['chart_basis'];M=data['second_axis_connection'];identities=[]
    def add_identity(direction,coordinate,terms):
            denominator=lcm([f.denominator() for f in terms]);cleared=[P(f*denominator) for f in terms]
            if sum(cleared,P(0)):raise ArithmeticError('homogeneous source relation portable replay failed')
            scale=lcm([c.denominator() for p in cleared for c in p.coefficients()]);integers=[p*scale for p in cleared]
            identities.append(dict(direction=direction,component=coordinate,
                terms=[dict(numerator=encoded(f.numerator()),denominator=encoded(f.denominator())) for f in terms],
                denominator=encoded(denominator),integer_clearing_scale=str(scale),
                cleared_integer_polynomials=[encoded(p) for p in integers],
                degree_box=[max([0]+[int(p.degree(x)) for p in integers if p]) for x in P.gens()],
                height_bound=str(max([0]+[abs(int(c)) for p in integers for c in p.coefficients()])),
                l1_height_bound=str(sum(abs(int(c)) for p in integers for c in p.coefficients())),
                monomial_counts=[len(p.dict()) for p in integers],exact_polynomial_replay=True))
    for row,rec in enumerate(data['homogeneous_relation_records']):
        for coordinate in range(4):
            terms=[shifted(flat(rec['flux'][i]))*flat(M[i,coordinate]) for i in range(4)]+[-flat(rec['flux'][coordinate])]
            terms.extend(-coeff(c)*flat(basis[i][coordinate]) for i,c in enumerate(rec['row']))
            add_identity(f'C2HROW{row}',coordinate,terms)
    if args.include_chart:
        original=old['third_axis_original_connection'];newbasis=data['chart_basis']
        for row,rec in enumerate(data['third_axis_flux_records']):
            for coordinate in range(4):
                terms=[flat(newbasis[row][j])*flat(original[j,coordinate]) for j in range(4)]
                terms.extend(-shifted(flat(rec['correction_flux'][j]))*flat(M[j,coordinate]) for j in range(4))
                terms.append(flat(rec['correction_flux'][coordinate]))
                terms.extend(-coeff(c)*flat(newbasis[i][coordinate]) for i,c in enumerate(rec['remainder']))
                add_identity(f'C2TROW{row}',coordinate,terms)
    report=dict(identities=len(identities),max_degree_box=[max(i['degree_box'][j] for i in identities) for j in range(5)],
        max_height=max(int(i['height_bound']) for i in identities),max_l1=max(int(i['l1_height_bound']) for i in identities),
        total_monomials=sum(sum(i['monomial_counts']) for i in identities),seconds=time.perf_counter()-start)
    artifact=dict(schema='JonesRec.scalar_quotient.polynomial.v1',variables=list(P.variable_names()),
        coordinate_order=['scalar firstaxis e0','scalar firstaxis e1','middle-top firstaxis e0','middle-top firstaxis e1'],
        identity_convention='shift_k2(B)*M2-B-homogeneous_relation_row dot ambient18basis=0',
        source_artifact='component2_corrected_chart.sobj',source_network='actual 8_11 coupled coordinates0/2 first-axis quotient',
        identities=identities,report=report,unresolved=['fixed Ahat characteristic-zero lift','actual source/chart identification',
            'full16 equations','lower and created upper finite-sum faces'],lean_kernel_export_checked=False,ann_all_proved=False)
    (OUT/'component2_homogeneous_relations_portable.json').write_text(json.dumps(artifact,indent=2)+'\n')
    print(json.dumps(report),flush=True)


if __name__=='__main__':main()

"""Export48 exact characteristic-zero negative-channel residual identities."""
import json,sys,time
from pathlib import Path
ROOT=Path(__file__).resolve().parents[2];sys.path[:0]=[str(ROOT/'aj'),str(ROOT/'aj/bench')]
from sage.all import QQ,ZZ,PolynomialRing,load,lcm,gcd
from certificate_811_local import OUT

def main():
    start=time.perf_counter();r=load(str(OUT/'component4_residual_universal.sobj'));P=PolynomialRing(QQ,names=('v','N','X1','X2','X3'));F=P.fraction_field();v,N,X1,X2,Z=map(F,P.gens());p=1/(v**4*N**2);s=1/v**2;h=F(1)/2
    def coeff(f):return F(f.numerator()(v,N))/f.denominator()(v,N)
    def flatten(f,shift=False):
        x=v**2*Z if shift else Z
        def pol(a):return sum((coeff(c)*x**i for i,c in enumerate(a.list())),F(0))
        return pol(f.numerator())/pol(f.denominator())
    def encoded(a):return [[list(map(int,e)),str(c.numerator()),str(c.denominator())] for e,c in a.dict().items()]
    def integer_pair(f):
        factor=lcm([c.denominator() for q in [f.numerator(),f.denominator()] for c in q.coefficients()])
        n=P(f.numerator()*factor);d=P(f.denominator()*factor)
        if not factor or F(n)/d!=f:raise ArithmeticError('portable term integer scaling changes rational value')
        if any(c.denominator()!=1 for q in [n,d] for c in q.coefficients()):raise ArithmeticError('portable term not integral after retained scaling')
        return dict(numerator=encoded(n),denominator=encoded(d)),str(factor)
    identities=[]
    for rec in r['records']:
        for j in range(6):
            shifted_flux=[flatten(rec['flux'][i],True) for i in range(6)];connection_entries=[flatten(r['connection'][i,j]) for i in range(6)];lhs=sum((a*b for a,b in zip(shifted_flux,connection_entries)),F(0));source_guards=[f.denominator() for f in shifted_flux+connection_entries if f];cs=[coeff(row[j]) for row in rec['coefficient_rows']]
            terms=[lhs,-flatten(rec['flux'][j]),-cs[0],-cs[1]/Z,-cs[2]/(Z-p),-cs[3]/(Z-s),-cs[4]/(Z-s)**2,-cs[5]/(Z-h)]
            D=lcm([f.denominator() for f in terms]);D*=lcm([c.denominator() for c in D.coefficients()]);D/=gcd([ZZ(c) for c in D.coefficients()]);ps=[P(f*D) for f in terms];scale=lcm([c.denominator() for q in ps for c in q.coefficients()]);ps=[q*scale for q in ps]
            if sum(ps,P(0)):raise ArithmeticError('portable characteristic-zero residual identity differs')
            integral_terms=[];term_scales=[]
            for f in terms:
                term,integer_scale=integer_pair(f);integral_terms.append(term);term_scales.append(integer_scale)
            guard_scales=[lcm([c.denominator() for c in q.coefficients()]) for q in source_guards]
            integral_guards=[P(q*factor) for q,factor in zip(source_guards,guard_scales)]
            if any(not factor for factor in guard_scales):raise ArithmeticError('source guard integer scale is zero')
            identities.append(dict(direction=('C4ZROW' if rec['kind']=='zero' else 'C4HROW')+str(rec['basis_index']),component=j,source_factor_denominator_guards=[encoded(q) for q in integral_guards],source_factor_denominator_original_guards=[encoded(q) for q in source_guards],source_factor_denominator_integer_scales=list(map(str,guard_scales)),source_factor_guard_convention='pre-product shifted flux and source connection entry denominators; integer scaling is retained with original guards',terms=integral_terms,term_integer_scales=term_scales,original_rational_terms=[dict(numerator=encoded(f.numerator()),denominator=encoded(f.denominator())) for f in terms],integer_scaling_equality_char0_checked=True,denominator=encoded(D),integer_clearing_scale=str(scale),cleared_integer_polynomials=[encoded(q) for q in ps],degree_box=[max([0]+[int(q.degree(x)) for q in ps if q]) for x in P.gens()],height_bound=str(max([0]+[abs(int(c)) for q in ps for c in q.coefficients()])),l1_height_bound=str(sum(abs(int(c)) for q in ps for c in q.coefficients())),monomial_counts=[len(q.dict()) for q in ps],exact_polynomial_replay=True))
    artifact=dict(schema='JonesRec.scalar_quotient.polynomial.v1',variables=list(P.variable_names()),source_artifact='component4_residual_universal.sobj',coordinate_order=['constant6','zero6','base6','self1_6','self2_6','half6'],identity_convention='shift(B)*T6-B-const-zero/X3-base/(X3-beta2)-self1/(X3-s)-self2/(X3-s)^2-half/(X3-1/2)=0',source_network='actual0/4 invariant14-function quotient, six forced rows, original rational guards retained',identities=identities,unresolved=['fixed-Ahat characteristic-zero coefficient matching','actual first/second quotient source kernel binding','Nat support and all faces','original full16 tensor closure'],lean_kernel_export_checked=False,ann_all_proved=False)
    (OUT/'component4_residual_portable.json').write_text(json.dumps(artifact,indent=2)+'\n');all_scales=[int(s) for i in identities for s in i['term_integer_scales']];report=dict(identities=len(identities),rational_terms_integer_scaled=len(all_scales),nontrivial_term_scalings=sum(s!=1 for s in all_scales),term_scales=sorted(set(all_scales)),max_degree_box=[max(i['degree_box'][j] for i in identities) for j in range(5)],max_height=max(int(i['height_bound']) for i in identities),max_l1=max(int(i['l1_height_bound']) for i in identities),total_monomials=sum(sum(i['monomial_counts']) for i in identities),seconds=time.perf_counter()-start);print(json.dumps(report),flush=True)

if __name__=='__main__':main()

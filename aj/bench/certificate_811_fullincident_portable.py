"""Portable characteristic-zero laws of the closed firstincident module.

Keep every pre-product source/flux/basis guard and original rational
encoding. Joint integer scaling is literal and replayed. The full physical source
physical input/source tensor recipes remain explicit provenance; kernel
source binding and finite-sum faces are separate obligations.
"""
import argparse,json,sys,time
from pathlib import Path
ROOT=Path(__file__).resolve().parents[2];sys.path[:0]=[str(ROOT/'aj'),str(ROOT/'aj/bench')]
from sage.all import QQ,ZZ,PolynomialRing,load,lcm,gcd
from certificate_811_local import OUT

def main():
    ap=argparse.ArgumentParser(description=__doc__);ap.add_argument('--chart',choices=['regular12','boundary13'],default='boundary13');args=ap.parse_args();stem='fullincident_'+args.chart+'_quotient';st=time.perf_counter();data=load(str(OUT/(stem+'_formal.sobj')))
    P=PolynomialRing(QQ,names=('v','N','X1','X2','X3'));F=P.fraction_field();v,N,X,Y,Z=map(F,P.gens())
    def coefficient(f):
        def pol(a):return P({(int(aa),int(b),0,int(c),int(d)):z for (aa,b,c,d),z in a.dict().items()})
        return F(pol(f.numerator()))/pol(f.denominator())
    def flattened(f,shift=False):
        x=v**2*X if shift else X
        def pol(a):return sum((coefficient(c)*x**i for i,c in enumerate(a.list())),F(0))
        return pol(f.numerator())/pol(f.denominator())
    def encoded(a):return [[list(map(int,e)),str(c.numerator()),str(c.denominator())] for e,c in a.dict().items()]
    def integer_pair(f):
        scale=lcm([c.denominator() for a in [f.numerator(),f.denominator()] for c in a.coefficients()]);n=P(f.numerator()*scale);d=P(f.denominator()*scale)
        if not scale or F(n)/d!=f:raise ArithmeticError('original rational joint integer scaling failed')
        return dict(numerator=encoded(n),denominator=encoded(d)),str(scale)
    identities=[];M=data['incident_connection'];S=data['incident_basis']
    for rec in data['local_records']:
        for j in range(4):
            terms=[flattened(rec['source'][j])];guards=[terms[0].denominator()]
            for i in range(4):
                a=flattened(rec['flux'][i],True);b=flattened(M[i,j]);terms.append(-a*b)
                if a:guards.append(a.denominator())
                if b:guards.append(b.denominator())
            terms.append(flattened(rec['flux'][j]))
            for i,c in enumerate(rec['coefficients']):
                a=coefficient(c);b=flattened(S[i,j]);terms.append(-a*b)
                if a:guards.append(a.denominator())
                if b:guards.append(b.denominator())
            D=lcm([f.denominator() for f in terms]);D*=lcm([c.denominator() for c in D.coefficients()]);D/=gcd([ZZ(c) for c in D.coefficients()])
            ps=[P(f*D) for f in terms];scale=lcm([c.denominator() for p in ps for c in p.coefficients()]);ps=[p*scale for p in ps]
            if sum(ps,P(0)):raise ArithmeticError('closed actual firstincident portable source law fails')
            normalized=[];scales=[]
            for f in terms:
                term,s=integer_pair(f);normalized.append(term);scales.append(s)
            guardscales=[lcm([c.denominator() for c in p.coefficients()]) for p in guards]
            identities.append(dict(direction=('FULLINCIDENT_K2_' if rec['direction']==1 else 'FULLINCIDENT_N_')+str(rec['basis_index']),component=j,
                terms=normalized,term_integer_scales=scales,original_rational_terms=[dict(numerator=encoded(f.numerator()),denominator=encoded(f.denominator())) for f in terms],
                source_factor_denominator_guards=[encoded(a*s) for a,s in zip(guards,guardscales)],source_factor_denominator_original_guards=[encoded(a) for a in guards],source_factor_denominator_integer_scales=list(map(str,guardscales)),
                integer_scaling_equality_char0_checked=True,denominator=encoded(D),integer_clearing_scale=str(scale),cleared_integer_polynomials=[encoded(p) for p in ps],
                degree_box=[max([0]+[int(p.degree(x)) for p in ps if p]) for x in P.gens()],height_bound=str(max([0]+[abs(int(c)) for p in ps for c in p.coefficients()])),l1_height_bound=str(sum(abs(int(c)) for p in ps for c in p.coefficients())),
                monomial_counts=[len(p.dict()) for p in ps],exact_polynomial_replay=True))
    boundary_records=[];upper_identity_count=0
    for rec in data['physical_records']:
        entries=[]
        for upper,value,f in zip(rec['upper_factors'],rec['lower_flux_values'],rec['first_axis_correction_flux_full16']):
            if not f:continue
            order=upper['normalization_order'];factor=flattened(upper['factor']);flux=flattened(f)
            if flux!=(X-v**2*N**2)**order*factor:raise ArithmeticError('exact upper factorization mismatch')
            evalpoint=[v,N,v**2*N**2,Y,Z]
            if not factor.denominator()(*evalpoint):raise ArithmeticError('upper factor singular on formal createdface')
            divided=flattened(f,True)/(X-N**2)
            if order==2 and divided.numerator()(*[v,N,N**2,Y,Z]):raise ArithmeticError('divided pretransport flux does not vanish')
            entries.append(dict(original_tensor_coordinate=upper['original_tensor_coordinate'],upper_vanish_order=order,
                flux=integer_pair(flux)[0],factor=integer_pair(factor)[0],factorization_char0_checked=True,
                factor_upper_value=integer_pair(F(factor.numerator()(*evalpoint))/factor.denominator()(*evalpoint))[0],
                factor_regular_at_upper=True,lower_flux_value=integer_pair(coefficient(value))[0],
                shifted_divided_by_X1_minus_N2_vanishes=order==2,
                actual_weighted_face_correction_kernel_bound=False))
            upper_identity_count+=1
        boundary_records.append(dict(direction=rec['direction'],basis_index=rec['basis_index'],nonzero_flux_entries=entries))
    physical_basis=[[dict(original_tensor_coordinate=i,value=integer_pair(flattened(f))[0]) for i,f in enumerate(row) if f] for row in data['physical_full16_basis'].rows()]
    artifact=dict(schema='JonesRec.scalar_quotient.polynomial.v1',variables=list(P.variable_names()),source_artifact=stem+'_formal.sobj',chart_version=data['report']['chart_version'],
        coordinate_order=['incident0','incident4','incident8','incident12'],source_network='actual complete firstincident4 module and all4 physical tailsectors; source quotient corrections carry every original16 component',
        identity_convention='actual local source row - shift_k1(flux)*actualM1 + flux - quotientRow*incidentBasis = 0',identities=identities,
        physical_full16_basis=physical_basis,full_source_recipe=f"k2:T{S.nrows()}⊗positiveMiddleIndex⊗Ilast; k3:I{S.nrows()}⊗actualTail4; color:outsideGauge*T{S.nrows()}color⊗actualTailColor4",
        full_actual_physical_source_replay=data['report'],
        boundary_flux_factor_ledger=boundary_records,lower_face_aggregate_zero_proved=False,birth_shell_aggregate_zero_proved=False,
        unresolved=['kernel literal matrix/basis/source-factor bindings','fixed Ahat remainingaxis certificate','all lower/upper/birth faces'],lean_kernel_export_checked=False,ann_all_proved=False)
    (OUT/(stem+'_portable.json')).write_text(json.dumps(artifact,indent=2)+'\n')
    report=dict(chart_version=data['report']['chart_version'],exact_nonzero_upper_factorizations=upper_identity_count,identities=len(identities),rational_terms=sum(len(i['terms']) for i in identities),max_degree_box=[max(i['degree_box'][j] for i in identities) for j in range(5)],max_height=max(int(i['height_bound']) for i in identities),max_l1=max(int(i['l1_height_bound']) for i in identities),total_monomials=sum(sum(i['monomial_counts']) for i in identities),seconds=time.perf_counter()-st)
    (OUT/(stem+'_portable_report.json')).write_text(json.dumps(report,indent=2)+'\n');print(json.dumps(report),flush=True)

if __name__=='__main__':main()

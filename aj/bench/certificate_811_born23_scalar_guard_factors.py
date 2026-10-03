"""Original selected scalar denominator factors and actual flux comparisons.

Keep the nineteen original fractions separately from the raw preproduct
guards. Factor the scalar term denominators and common polynomial at X2=1;
none is divided through the singular terminal edge-index denominator.
"""
import hashlib
import json
import sys
import time
from pathlib import Path

ROOT=Path(__file__).resolve().parents[2]
sys.path[:0]=[str(ROOT/'aj'),str(ROOT/'aj/bench')]
from sage.all import QQ,PolynomialRing
from certificate_811_local import OUT


def main():
    start=time.perf_counter()
    source=ROOT/'aj/bench/fixtures/8_11_born23_original_scalar_source.json'
    original=json.loads(source.read_text())
    fluxpath=OUT/'actual_integrated_born23_flux_factors.json'
    flux=json.loads(fluxpath.read_text())
    P=PolynomialRing(QQ,names=original['variables']);K=P.fraction_field()
    v,N,X,Y,Z=map(K,P.gens())
    def decode(xs):return P({tuple(e):QQ(a)/QQ(b) for e,a,b in xs})
    def terms(p):return [[list(map(int,e)),str(c.numerator()),str(c.denominator())] for e,c in sorted(p.dict().items())]
    def sub(p,x=X):return P(p(v,N,x,K(1),Z))
    def rat(f):return K(sub(decode(f['numerator'])))/sub(decode(f['denominator']))
    def exported_rat(f):return K(decode(f['numerator']['terms']))/decode(f['denominator']['terms'])
    def frac(f):return dict(numerator=terms(f.numerator()),denominator=terms(f.denominator()),expression=str(f))
    def factor(p):
        if not p:return dict(unit='0',factors=[],expression='0')
        fac=p.factor()
        if P(fac)!=p:raise ArithmeticError('original scalar factor reconstruction fails')
        return dict(unit=str(fac.unit()),factors=[dict(polynomial=terms(q),expression=str(q),multiplicity=int(m)) for q,m in fac],expression=str(fac))
    named={'S':P(v**2-1),'T':P(v**4*N**2-1),'C':P(v**6*N**4-1),
           'J':P(v**6*N**2-1),'R':P(v**2*X-1),'B':P(v**4*N**2-X),
           'v':P(v),'N':P(N)}
    def named_factor(p):
        rest=P(p);parts=[]
        if not rest:return dict(unit='0',factors=[],expression='0')
        for name,q in named.items():
            m=0
            while True:
                quotient,remainder=rest.quo_rem(q)
                if remainder:break
                rest=quotient;m+=1
            if m:parts.append(dict(name=name,multiplicity=m))
        if not rest.is_constant():raise ArithmeticError(('unlisted specialized scalar guard',rest))
        expression='*'.join([str(rest)]+[p['name']+(f"^{p['multiplicity']}" if p['multiplicity']>1 else '') for p in parts])
        return dict(unit=str(rest),factors=parts,expression=expression)
    matrix=[[exported_rat(f) for f in row] for row in flux['cleared_selected_incident_connection2']]
    records=[]
    for index in [61,63,87,99]:
        item=original['identities'][str(index)]
        rec=next(r for r in flux['records'] if r['original_record_index']==index//4)
        coordinate=0 if item['component']==1 else 1
        c=[exported_rat(f) for f in rec['divided_shifted_flux_vector2']]
        polynomials=[];lookup={}
        def intern(raw):
            p=sub(decode(raw));key=tuple((e,a) for e,a in sorted(p.dict().items()))
            if key not in lookup:
                lookup[key]=len(polynomials)
                face=sub(p,N**2)
                polynomials.append(dict(specialized_original_terms=terms(p),
                                        specialized_factorization=factor(p),
                                        specialized_named_factorization=named_factor(p),
                                        terminal_terms=terms(face),terminal_factorization=factor(face),
                                        terminal_not_identically_zero=bool(face)))
            return lookup[key]
        denominator_indices=[intern(f['denominator']) for f in item['original_rational_terms']]
        common_index=intern(item['denominator'])
        if not all(p['terminal_not_identically_zero'] for p in polynomials):
            raise ArithmeticError('scalar rational term guard has a singular terminal factor')
        comparisons=[]
        for term,column in [(2,0),(4,1)]:
            actual=rat(item['original_rational_terms'][term])
            expected=c[column]*matrix[column][coordinate]
            if actual!=expected:
                raise ArithmeticError(('original rational transport term mismatch',index,term))
            comparisons.append(dict(original_term_index=term,selected_flux_coordinate=column,
                                    expected_recipe=f'+c[{column}]*unweightedSelectedIndexMatrix[{column},{coordinate}]',
                                    original_fraction=item['original_rational_terms'][term],
                                    compact_fraction=frac(expected),
                                    characteristic_zero_checked=True))
        records.append(dict(original_scalar_index=index,original_record_index=index//4,
                            original_direction=item['direction'],original_component=item['component'],
                            original_denominator_circuit_polynomial_indices=denominator_indices,
                            original_common_polynomial_index=common_index,
                            unique_specialized_guard_polynomials=polynomials,
                            original_flux_comparisons=comparisons,
                            original_preproduct_source_guards=item['source_factor_denominator_original_guards'],
                            source_preproduct_guards_not_inferred_from_scalar_term_guards=True))
        print(json.dumps(dict(index=index,unique_polynomials=len(polynomials),
                              named_factor_expressions=[p['specialized_named_factorization']['expression'] for p in polynomials],
                              terminal_original_scalar_denominators_regular=True)),flush=True)
    result=dict(schema='actual.integrated.born23.scalar.original.guard.factors.v1',
                source_path=str(source),source_sha256=hashlib.sha256(source.read_bytes()).hexdigest(),
                original_portable_sha256=original['original_source_sha256'],
                flux_source_path=str(fluxpath),flux_source_sha256=hashlib.sha256(fluxpath.read_bytes()).hexdigest(),
                variables=original['variables'],specialization='X2=1; original integer term numerators/denominators separately',
                named_guard_factors={name:terms(p) for name,p in named.items()},
                records=records,sign_convention='original scalar terms2/4 are -bs_j*weightedIndexMatrix_jc=+c_j*unweightedIndexMatrix_jc; canonical transported row is -c*unweightedIndexMatrix',
                raw_preproduct_source_guards_retained=True,source_kernel_binding_complete=False,
                ann_all_proved=False,seconds=time.perf_counter()-start)
    path=OUT/'actual_integrated_born23_scalar_guard_factors.json'
    path.write_text(json.dumps(result,separators=(',',':'))+'\n')
    print(json.dumps(dict(path=str(path),bytes=path.stat().st_size,
                          sha256=hashlib.sha256(path.read_bytes()).hexdigest(),seconds=result['seconds'])),flush=True)


if __name__=='__main__':main()

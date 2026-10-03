"""Exact elementary q-binomial primitive for the actual lower-first self row.

Pure Python integer-polynomial export.  Both endpoints of the finite first
box are retained.  The output is a source-proof recipe, not a kernel proof.
"""
import hashlib
import json
from fractions import Fraction
from pathlib import Path

from certificate_811_terminal_first_difference4_readback import add, mul, quotient
from certificate_811_lower_qbinomial_color_readback import equal, fraction, neg

ROOT = Path(__file__).resolve().parents[2]
OUT = ROOT/'out/holonomic_source/parallel_811'
EXACT_PIN = 'bb4fef8133689d87150f683ee7188c5d78a55700b9bddf0f4a755ddfc2c9856f'
COLOR_PIN = '355be246d1f0c648da329ea06eaa4f0d5c8aa5c00f181a91f0d97ed921a6d0b9'
DEST = OUT/'actual_lower_first_self_qbinomial_primitive.json'
ONE = {(0,0,0):Fraction(1)}


def mono(a,b=0,c=0):
    return {(a,b,c):Fraction(1)}


def terms(p):
    if any(c.denominator != 1 for c in p.values()):
        raise ValueError('noninteger primitive coefficient')
    return [[list(e),str(c.numerator),'1'] for e,c in sorted(p.items())]


ATOMS = [('v',mono(1)),('J',mono(0,1)),('W',mono(0,0,1))]
for name,p in [('J',mono(0,1)),('vJ',mono(1,1)),('W',mono(0,0,1)),
               ('vW',mono(1,0,1)),('v2W',mono(2,0,1)),('vJW',mono(1,1,1))]:
    for sign in [-1,1]:
        ATOMS.append((name+('-' if sign < 0 else '+')+'1',add(p,ONE,sign)))
ATOMS += [('J-W',add(mono(0,1),mono(0,0,1),-1)),
          ('J+W',add(mono(0,1),mono(0,0,1)))]


def factors(p):
    if not p:
        return dict(unit_numerator='0',unit_denominator='1',factors=[])
    remainder = dict(p)
    records = []
    for name,atom in ATOMS:
        count = 0
        while remainder:
            try:
                q = quotient(remainder,atom)
            except ValueError:
                break
            count += 1
            remainder = q
        if count:
            records.append(dict(name=name,polynomial=terms(atom),multiplicity=count))
    if set(remainder) != {(0,0,0)}:
        raise ValueError('primitive factor inventory is incomplete')
    unit = remainder[(0,0,0)]
    return dict(unit_numerator=str(unit.numerator),unit_denominator=str(unit.denominator),factors=records)


def encoded(f):
    return dict(numerator=terms(f[0]),denominator=terms(f[1]),
                exact_signed_numerator_factor_recipe=factors(f[0]),
                exact_signed_denominator_factor_recipe=factors(f[1]))


def main():
    sources = []
    for path,pin in [(OUT/'actual_lower_qbinomial_color_first8_char0.json',EXACT_PIN),
                     (OUT/'actual_lower_first_color_three_rows_recipe.json',COLOR_PIN)]:
        raw = path.read_bytes()
        sha = hashlib.sha256(raw).hexdigest()
        if sha != pin:
            raise ValueError('immutable source/color recipe changed')
        sources.append(dict(path=str(path),sha256=sha,bytes=len(raw)))
    J2,W2 = mono(0,2),mono(0,0,2)
    Jminus = add(J2,ONE,-1)
    vJminus = add(mono(2,2),ONE,-1)
    Wminus = add(W2,ONE,-1)
    vWminus = add(mono(2,0,2),ONE,-1)
    v2Wminus = add(mono(4,0,2),ONE,-1)
    vJWminus = add(mono(2,2,2),ONE,-1)
    JminusW = add(J2,W2,-1)
    common = mul(mul(W2,Jminus),vJminus)
    next_cleared = mul(vJWminus,JminusW)
    negative_old_cleared = mul(mul(J2,Wminus),vWminus)
    if add(next_cleared,negative_old_cleared) != common:
        raise ValueError('interior quantum polynomial identity fails')
    R = ({e:-c for e,c in negative_old_cleared.items()},common)
    Rplus = ({e:-c for e,c in mul(mul(J2,vWminus),v2Wminus).items()},mul(mono(2,0,2),mul(Jminus,vJminus)))
    term_ratio = ({e:-c for e,c in mul(mono(2),mul(vJWminus,JminusW)).items()},mul(mul(J2,vWminus),v2Wminus))
    product = (next_cleared,common)
    if mul(mul(Rplus[0],term_ratio[0]),product[1]) != mul(product[0],mul(Rplus[1],term_ratio[1])):
        raise ValueError('canceled primitive-next product differs')
    # Specialized at W=1 and W=J, R is exactly 0 and -1.
    def at(p,end):
        out = {}
        for (v,j,k),c in p.items():
            out = add(out,{(v,j+(k if end=='J' else 0),0):c})
        return out
    if at(R[0],'1') or at(R[0],'J') != {e:-c for e,c in at(R[1],'J').items()}:
        raise ValueError('literal primitive endpoint normalization differs')
    exact = json.loads((OUT/'actual_lower_qbinomial_color_first8_char0.json').read_text())
    lam = neg(fraction(exact['pure_lower8_exact_coefficient']))
    B = add(mono(2),ONE,-1)
    T = add(mono(4,2),ONE,-1)
    C = add(mono(6,4),ONE,-1)
    formula = (mul(mono(7,4),B),mul(T,C))
    if not equal(lam,formula):
        raise ValueError('finite-source normalization changes the previously retained row')
    report = dict(
        schema='actual.lower.first.self.qbinomial.primitive.v1',variables=['v','J','W'],
        substitutions=dict(J='v^j',W='v^k',j='n+1'),sources=sources,
        primitive_fractions3=dict(old_multiplier=encoded(R),next_multiplier=encoded(Rplus),
                                  actual_term_forward_ratio=encoded(term_ratio),
                                  canceled_next_multiplier_times_forward_ratio=encoded(product)),
        interior_polynomials3=dict(common_denominator=terms(common),
                                   next_cleared_numerator=terms(next_cleared),
                                   negative_old_cleared_numerator=terms(negative_old_cleared)),
        interior_identity='(v^2*J^2*W^2-1)*(J^2-W^2)+J^2*(W^2-1)*(v^2*W^2-1)=W^2*(J^2-1)*(v^2*J^2-1)',
        interior_quantum_identity='qn(j+k+1)*qn(j-k)+qn(k)*qn(k+1)=qn(j)*qn(j+1)',
        actual_term='t(j,k)=(-1)^k*qfac(j+k)*rf(k)*rf(k+1)*rf(j-k)',
        primitive='G(j,k)=R(j,k)*t(j,k), R=-qn(k)*qn(k+1)/(qn(j)*qn(j+1))',
        actual_forward_ratio='t(j,k+1)/t(j,k)=-qn(j+k+1)*qn(j-k)/(qn(k+1)*qn(k+2))',
        local_telescope='G(j,k+1)-G(j,k)=t(j,k), for j>0 and 0<=k<j',
        lower_endpoint='G(j,0)=0 because qn(0)=0; no division by qn(0)',
        upper_endpoint='G(j,j)=-t(j,j), because R(j,j)=-1',
        finite_sum='sum k=0..j-1 t(j,k)=(-1)^(j-1)*qfac(2*j)/(qfac(j)^2*qn(j+1))',
        source_normalization=dict(
            face='actual k2=0 lower-first8 self moment, all natural n',
            self5='sum k=0..n H(n,k)*top_2(n,[k])*Z_-1(n,[k,0])*v^2/(v^(2*k+2)-1)',
            negative_weight_kernel='LowerQBinomialSource811.negative_weight',
            reduction='self5=g(n)*weight_2(j)*qn(2*j+1)*v/(v-v^-1)*sum k=0..j-1 t(j,k), j=n+1',
            g='(-1)^n*v^(-n^2-2*n)',weight2='v^(2*j*(j+1))',
            genuine_child7='U(n)*top_2(n,[])*top_-1(n,[0])',
            U='(-1)^(n+1)*qfac(2*n+2)/qfac(n+1)^2',
            top2='v^(2*j*(j+1))*qn(2*j+1)',
            top_negative='(-1)^j*v^(-j*(j+1))*qn(2*j+1)',
            normalization_exponent_identity='(n+1)*(n+2)-n^2-2*n=n+2',
            lambda_quantum='v^(n+3)/((v-v^-1)*qn(n+2)*qn(2*n+3))',
            lambda_rational='v^7*N^4*(v^2-1)/((v^4*N^2-1)*(v^6*N^4-1)), N=v^n',
            exact_lambda_fraction2=exact['pure_lower8_exact_coefficient'],
            retained_fraction_sign=-1,
            actual_source_identity='self5=lambda(v,v^n)*genuine_child7',
            original_source_and_child_not_replaced=True,
            no_extra_qn_n1_square=True,
        ),
        index_guards=[
            'n natural, j=n+1>0, 0<=k<j for local difference',
            'v != 0 and v^2 != 1 from QGeneric',
            'J=v^j and W=v^k are nonzero, including k=0',
            'J^2-1 and v^2*J^2-1 have positive exponents 2*j and 2*j+2',
            'v^2*W^2-1 and v^4*W^2-1 have positive exponents 2*k+2 and 2*k+4',
            'qn(j), qn(j+1), qn(k+1), qn(k+2) are nonzero; j-k>=1 in the strict interior',
            'all factorial denominator arguments are nonnegative in 0<=k<=j; qfac(0)=1',
            'source shape denominator v^(2*k+2)-1 is nonzero for every natural k',
            'normalization qn(n+2) and qn(2*n+3) are nonzero, including n=0',
        ],
        generic_integer_polynomial_identity_complete=True,original_endpoints_retained=True,
        strict_transport_not_evaluated_at_first_endpoint=True,
        kernel_finite_source_binding_complete=False,independent_source_zero_premise=False,
        raw_operator_sha256='519d965781e0b759779bf7441195fb1c772c1f720234c913b773ef84d55c3b41',
        raw_operator_literal_rows=457100,raw_target_divided=False,ann_all_proved=False,
    )
    if DEST.exists():
        raise ValueError('preserve immutable lower-first self primitive')
    DEST.write_text(json.dumps(report,indent=2)+'\n')
    print(json.dumps(dict(path=str(DEST),sha256=hashlib.sha256(DEST.read_bytes()).hexdigest(),
                         bytes=DEST.stat().st_size,primitive_fractions=4,
                         cleared_polynomial_monomials=[len(common),len(next_cleared),len(negative_old_cleared)])),flush=True)


if __name__=='__main__':
    main()

"""Bounded rational q-telescoper search; run with Sage.

Input ratios describe a bivariate term, not the summed sequence. Output is
an algebraic certificate only: support, specialization and endpoint proofs
must still be supplied to Ore.Telescoping. No completeness claim is made.
"""
from sage.all import QQ, PolynomialRing, matrix, lcm
from reduce_sage import K, q, Q, shifted

RV = PolynomialRing(K, 'V')
V = RV.gen()
L = RV.fraction_field()


def shift_n(f, i=1):
    f = L(f)
    return L(f.numerator().map_coefficients(lambda c: shifted(c, i))) / L(
        f.denominator().map_coefficients(lambda c: shifted(c, i)))


def shift_k(f):
    f = L(f)
    return L(f.numerator()(q * V)) / L(f.denominator()(q * V))


def anchored_ratios(ratio_n, ratio_k, order):
    """t(N+i,k)/t(N+order,k), and k ratio of the anchor term.

    Actual term identities at zeros/poles are separate proof obligations.
    """
    rn, rk = L(ratio_n), L(ratio_k)
    if not rn or not rk or order < 0:
        raise ValueError('nonzero ratios and nonnegative order required')
    if rn * shift_n(rk) != rk * shift_k(rn):
        raise ValueError('incompatible commuting shift ratios')
    relative = [L(1)] * (order + 1)
    for i in range(order - 1, -1, -1):
        relative[i] = relative[i + 1] / shift_n(rn, i)
    return relative, shift_n(rk, order)


def verify(relative, rho, coefficients, certificate):
    return (len(relative) == len(coefficients) and any(coefficients) and
            sum(L(a) * t for a, t in zip(coefficients, relative)) ==
            L(rho) * shift_k(certificate) - L(certificate))


def search(ratio_n, ratio_k, order, degree, *, denominator=None, min_power=0):
    """Search a_i(q,Q), b=sum_j c_j V^j/D with fixed finite ansatz.

    None means this ansatz failed, never that a telescoper does not exist.
    The anchor prevents dividing by the unshifted term at a moving endpoint.
    """
    if degree < min_power:
        raise ValueError('empty certificate ansatz')
    relative, rho = anchored_ratios(ratio_n, ratio_k, order)
    D = RV(denominator) if denominator is not None else lcm([x.denominator() for x in relative])
    if not D:
        raise ValueError('zero denominator')
    basis = [L(V)**j / D for j in range(min_power, degree + 1)]
    expressions = relative + [-(rho * shift_k(b) - b) for b in basis]
    common = lcm([x.denominator() for x in expressions])
    polys = [RV(x * common) for x in expressions]
    height = max(1, 1 + max(p.degree() for p in polys))
    M = matrix(K, [[p[j] for p in polys] for j in range(height)])
    for row in M.right_kernel().basis():
        a = list(row[:order + 1])
        if not any(a):
            continue
        b = sum(c * x for c, x in zip(row[order + 1:], basis))
        scale = next(x for x in a if x)
        a, b = [x / scale for x in a], b / scale
        if not verify(relative, rho, a, b):
            raise ArithmeticError('telescoper verification failed')
        return dict(relative=relative, rho=rho, coefficients=a, certificate=b)
    return None


def homogenize(coefficients, boundary):
    """Given A F=h, return (h E-sigma(h)) A, which annihilates F.

    Boundary h must be a proved rational function of q,Q. An arbitrary
    sequence endpoint is not accepted by this interface.
    """
    a, h = list(map(K, coefficients)), K(boundary)
    if not h:
        return a
    out = [K(0)] * (len(a) + 1)
    for i, c in enumerate(a):
        out[i] -= shifted(h, 1) * c
        out[i + 1] += h * shifted(c, 1)
    return out


S = PolynomialRing(QQ, names=('q', 'Q', 'V'))

def flatten(f):
    """Embed K(V) into QQ(q,Q,V) for independent exported identities."""
    f = L(f)
    x, y, z = S.gens()
    def poly(p):
        return sum(S.fraction_field()(c.numerator()(x,y)) /
                   c.denominator()(x,y) * z**j for j,c in enumerate(p.list()))
    return S.fraction_field()(poly(f.numerator()) / poly(f.denominator()))


def lean_poly(p):
    terms = []
    for powers, c in sorted(S(p).dict().items()):
        scalar = f'({c.numerator()} : K)' if c.denominator() == 1 else f'(({c.numerator()} : K) / {c.denominator()})'
        factors = [scalar] + [v if e == 1 else f'{v} ^ {e}'
                               for v,e in zip(('q','Q','V'),powers) if e]
        terms.append(' * '.join(factors))
    return '(' + ' + '.join(terms) + ')' if terms else '(0 : K)'


def lean_identity(result, namespace='TelescoperIdentity'):
    """Export the rational identity with explicit nonzero denominators.

    This checks algebra, not the interpretation as a sequence identity.
    """
    import re
    if not re.fullmatch('[A-Za-z][A-Za-z0-9_]*', namespace):
        raise ValueError('invalid namespace')
    terms = [flatten(a * t) for a,t in zip(result['coefficients'], result['relative'])]
    terms += [-flatten(result['rho'] * shift_k(result['certificate'])), flatten(result['certificate'])]
    denoms = list(dict.fromkeys(t.denominator() for t in terms if t.denominator() != 1))
    hypotheses = '\n'.join(f'    (h{i} : {lean_poly(d)} ≠ 0)' for i,d in enumerate(denoms))
    def term(t):
        return f'({lean_poly(t.numerator())} / {lean_poly(t.denominator())})'
    expression = ' +\n      '.join(map(term, terms))
    common = S(lcm([t.denominator() for t in terms]))
    numerators = [S(t * common) for t in terms]
    denominator = lean_poly(common)
    equalities = []
    for i,(t,num) in enumerate(zip(terms,numerators)):
        hi = f'h{denoms.index(t.denominator())}' if t.denominator() != 1 else 'one_ne_zero'
        equalities.append(f"  have e{i} : {term(t)} = {lean_poly(num)} / {denominator} := by\n"
                          f"    apply (div_eq_div_iff {hi} hd).2\n    ring")
    proof = '\n'.join(equalities)
    proof += '\n  rw [' + ', '.join(f'e{i}' for i in range(len(terms))) + ']'
    proof += '\n  simp only [← add_div]'
    summed = ' + '.join(map(lean_poly,numerators))
    proof += f'\n  have hz : {summed} = (0 : K) := by ring\n  rw [hz, zero_div]'
    return f'''import Mathlib
namespace {namespace}
set_option maxRecDepth 100000
set_option maxHeartbeats 0
/-- Rational telescoping identity; specialization and boundaries are separate. -/
theorem algebra {{K : Type*}} [Field K] [CharZero K] (q Q V : K)
{hypotheses}
    (hd : {denominator} ≠ 0) :
    {expression} = 0 := by
{proof}
#print axioms algebra
end {namespace}
'''


def figure_eight_ratios():
    """Ratios of prod_{j=1}^k (q^N+q^-N-q^j-q^-j), N>=1.

    The identification of this sum with the braid invariant is NOT a theorem
    of this producer. Keep that bridge separate from the certificate.
    """
    return (L((1-Q)*(1-q*Q*V)/((V-Q)*(1-q*Q))),
            L(Q+1/Q-q*V-1/(q*V)))


def rational_json(f):
    f = flatten(f)
    def rows(p):
        return [[*map(int, powers), str(c)] for powers,c in sorted(p.dict().items())]
    return {'numerator': rows(f.numerator()), 'denominator': rows(f.denominator())}


def read_rational(data):
    def poly(rows):
        out = S(0)
        for e,j,k,c in rows:
            if any(type(x) is not int or x < 0 for x in (e,j,k)):
                raise ValueError('polynomial exponents must be nonnegative integers')
            out += QQ(c) * S.gen(0)**e * S.gen(1)**j * S.gen(2)**k
        return out
    num,den = poly(data['numerator']),poly(data['denominator'])
    if not den:
        raise ValueError('zero denominator')
    def lift(p):
        return sum(L(c)*L(q)**e*L(Q)**j*L(V)**k for (e,j,k),c in p.dict().items())
    return lift(num)/lift(den)


def main():
    import argparse,json,subprocess
    from pathlib import Path
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('input',type=Path,help='JSON ratio_n, ratio_k, order, degree')
    ap.add_argument('--output',type=Path,required=True)
    ap.add_argument('--lean',type=Path)
    ap.add_argument('--check-lean',action='store_true')
    args = ap.parse_args()
    if args.check_lean and not args.lean:
        ap.error('--check-lean requires --lean')
    data=json.loads(args.input.read_text())
    result=search(read_rational(data['ratio_n']),read_rational(data['ratio_k']),
                  data['order'],data['degree'],min_power=data.get('min_power',0))
    output={'status':'ansatz_exhausted','kernel_checked':False}
    if result:
        output.update(status='algebraic_certificate',
            coefficients=[rational_json(a) for a in result['coefficients']],
            certificate=rational_json(result['certificate']),
            obligations=['term shift identities including zeros',
                         'denominator nonvanishing on summation domain',
                         'common finite support for all shifted terms',
                         'both endpoint values',
                         'identification with the requested sequence'])
        if args.lean:
            args.lean.parent.mkdir(parents=True,exist_ok=True)
            args.lean.write_text(lean_identity(result))
            if args.check_lean:
                proc=subprocess.run(['lake','env','lean',str(args.lean.resolve())],
                    cwd=Path(__file__).resolve().parents[1]/'lean',capture_output=True,text=True)
                if proc.returncode or 'sorryAx' in proc.stdout+proc.stderr:
                    raise RuntimeError(proc.stdout+proc.stderr)
                output['kernel_checked']=True
    args.output.parent.mkdir(parents=True,exist_ok=True)
    args.output.write_text(json.dumps(output,indent=2)+'\n')
    print(output['status'], 'algebra kernel checked:',output['kernel_checked'])


if __name__=='__main__':
    main()

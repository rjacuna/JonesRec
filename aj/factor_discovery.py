"""Exact whole-family annihilator discovery under the pointwise premise P F=0.

Run with Sage. ``decide_coefficient_space`` decides a supplied finite Q(q)-linear
space of polynomial Ore operators, including families of arbitrary nullity.
It does not assert that the supplied space covers every right factor. Its
universal residual recurrence is constructed from P, not assumed for F.
"""
from sage.all import QQ, PolynomialRing, matrix, lcm
from reduce_window import operator, multiply
from reduce_sage import K, R, q, Q, coefficients, shifted, polynomial_rows

A = PolynomialRing(QQ, 't')
t = A.gen()
C = A.fraction_field()


def _trim(a):
    while a and not a[-1]:
        a.pop()
    return a


def _divide(a, p):
    """Ore right division a=u*p+r over Q(q,Q)."""
    a, p = _trim(list(a)), _trim(list(p))
    if not p:
        raise ValueError('nonzero divisor required')
    u = [K(0)] * max(0, len(a)-len(p)+1)
    while len(a) >= len(p):
        j = len(a)-len(p)
        z = a[-1]/shifted(p[-1], j)
        u[j] += z
        for i, pi in enumerate(p):
            a[j+i] -= z*shifted(pi, j)
        _trim(a)
    return _trim(u), a


def _clear(a):
    d = R(lcm([z.denominator() for z in a]))
    polynomials = [R(K(d)*z) for z in a]
    scalar = lcm([c.denominator() for p in polynomials for c in p.coefficients()])
    return polynomial_rows([scalar*p for p in polynomials])


def backward_residual_metadata(recurrence, onset):
    """Remove a leading shift and bound regularity of the trailing coefficient.

    If R u(n)=0 for n>=onset, the returned S satisfies S u(N)=0 for
    N>=onset+shift, by the exact identity R=E^shift*S. A nonzero residual
    at/after backward_onset therefore excludes eventual zero as well as
    all-index zero. This metadata is discovery evidence until kernel-checked.
    """
    recurrence = operator(recurrence)
    if not recurrence or onset < 0:
        raise ValueError('nonzero recurrence and nonnegative onset required')
    shift = min(b for b,j,e in recurrence)
    unshifted = {(b-shift,j,e-shift*j):c for (b,j,e),c in recurrence.items()}
    if multiply({(shift,0,0):1},unshifted) != recurrence:
        raise ArithmeticError('backward recurrence shift identity failed')
    trailing = [(j,e) for b,j,e in unshifted if b == 0]
    regular = (max(e for j,e in trailing)-min(e for j,e in trailing)+1
               if len({j for j,e in trailing}) > 1 else 0)
    return dict(backward_recurrence=unshifted, backward_shift=shift,
                backward_onset=max(onset+shift,regular))


def universal_residual_recurrence(P, basis):
    """Return exact R B_i=U_i P, with order(R)<=order(P)*len(basis).

    Simultaneous Ore remainder vectors have dimension at most order(P)*s.
    Their linear dependence constructs one nonzero R for every member of the
    space, independently of its unknown rational-q scalar coefficients.
    """
    P = operator(P)
    basis = [operator(B) for B in basis]
    if not P or not basis:
        raise ValueError('nonzero P and nonempty coefficient-space basis required')
    p = coefficients(P)
    m = len(p)-1
    rows = []
    relation = None
    for j in range(m*len(basis)+1):
        row = []
        for B in basis:
            a = [K(0)]*j + [shifted(z, j) for z in coefficients(B)]
            _, rem = _divide(a, p)
            row.extend(rem+[K(0)]*(m-len(rem)))
        rows.append(row)
        kernel = matrix(K, len(rows), m*len(basis), sum(rows, [])).left_kernel()
        if kernel.dimension():
            relation = list(kernel.basis()[0])
            break
    if relation is None:
        raise ArithmeticError('finite-dimensional dependence failed')
    recurrence = _clear(relation)
    identities = []
    for B in basis:
        u, rem = _divide(coefficients(multiply(recurrence, B)), p)
        if rem:
            raise ArithmeticError('universal recurrence identity failed')
        # Clear each quotient independently, preserving the left scaling.
        d = R(lcm([z.denominator() for z in u]))
        polynomials = [R(K(d)*z) for z in u]
        scalar = lcm([c.denominator() for z in [d]+polynomials for c in z.coefficients()])
        U = polynomial_rows([scalar*z for z in polynomials])
        scale = polynomial_rows([scalar*d])
        if multiply(scale, multiply(recurrence, B)) != multiply(U, P):
            raise ArithmeticError('cleared identity failed')
        identities.append(dict(multiplier=U, scale=scale))
    d = max(b for b,j,e in recurrence)
    leading = [(j,e) for b,j,e in recurrence if b == d]
    start = (max(e for j,e in leading)-min(e for j,e in leading)+1
             if len({j for j,e in leading}) > 1 else 0)
    # Quotient denominator clearing may introduce Q-polynomials vanishing
    # at early indices. The residual recurrence is therefore only guaranteed
    # after every clearing scale becomes nonzero. Keep all earlier rows.
    onset = 0
    for identity in identities:
        terms = [(j,e) for b,j,e in identity['scale']]
        if len({j for j,e in terms}) > 1:
            onset = max(onset, max(e for j,e in terms)-min(e for j,e in terms)+1)
    start = max(start, onset)
    return dict(recurrence=recurrence, identities=identities,
                recurrence_onset=onset,
                window_start=start, window_length=d, cutoff=start+d,
                **backward_residual_metadata(recurrence,onset))


def _value(v):
    if isinstance(v, dict):
        return sum((C(c)*C(t)**int(e) for e,c in v.items()), C(0))
    return C(v)


def _candidate(basis, weights):
    z = {}
    for B, weight in zip(basis, weights):
        for (b,j,e), c in B.items():
            z[b,j] = z.get((b,j), C(0))+C(c)*C(t)**e*weight
    den = A(lcm([a.denominator() for a in z.values()]))
    z = {k:A(den*a) for k,a in z.items()}
    scalar = lcm([a.denominator() for p in z.values() for a in p.coefficients()])
    out = {}
    for (b,j), poly in z.items():
        for e,c in (scalar*poly).dict().items():
            if c:
                out[b,j,int(e)] = int(c)
    return operator(out)


def decide_coefficient_space(P, basis, value):
    """Return the ENTIRE rational-q parameter kernel for pointwise annihilation.

    ``value(n)`` returns an exact rational function or Laurent coefficient dict.
    The finite kernel equals all weights c_i in Q(q) with (sum c_i B_i)F=0
    at every index, conditional on P F=0 at every index. Prefix rows are
    included, so no finite exceptional values are discarded. Kernel vectors
    are also exported as integer-polynomial operators after scalar clearing.
    Scalar clearing preserves pointwise zeros since q is indeterminate.
    ``complete_factor_cover`` is always False: global factor degree bounds
    and class coverage are separate obligations.
    """
    basis = [operator(B) for B in basis]
    certificate = universal_residual_recurrence(P, basis)
    cache = {}
    def at(n):
        if n not in cache:
            cache[n] = _value(value(n))
        return cache[n]
    rows = []
    for n in range(certificate['cutoff']):
        rows.append([sum((C(c)*C(t)**(e+j*n)*at(n+b)
                          for (b,j,e),c in B.items()), C(0)) for B in basis])
    M = matrix(C, len(rows), len(basis), sum(rows, []))
    kernel = M.right_kernel()
    weights = [list(v) for v in kernel.basis()]
    return dict(status='conditional_pointwise_space_decided',
                premise='P F=0 at every index; exact supplied values equal F',
                complete_factor_cover=False, certificate=certificate,
                parameter_dimension=int(kernel.dimension()),
                parameter_basis=weights, operators=[_candidate(basis,v) for v in weights],
                residual_matrix=M, values=cache)


def rectangular_space(order, q_degree):
    """All polynomial-Q operators of bounded E-order and Q-degree."""
    if order < 0 or q_degree < 0:
        raise ValueError('bounds must be nonnegative')
    return [{(b,j,0):1} for b in range(order+1) for j in range(q_degree+1)]


def right_gcd_factor(P, G):
    """Exact monic right-gcd over Q(q,Q), then integer polynomial normalization.

    Both right-divisibility identities are checked after denominator clearing.
    The polynomial normalization need not annihilate every early index even
    if G does: rational Bezout coefficients can have early poles. Acceptance
    therefore goes through factor_machine's pointwise window/prefix repair.
    """
    from reduce_sage import right_factor_certificate
    P, G = operator(P), operator(G)
    if not P or not G:
        raise ValueError('nonzero operators required for right-gcd reduction')
    a, b = coefficients(P), coefficients(G)
    while b:
        _, rem = _divide(a, b)
        a, b = b, rem
    a = [z/a[-1] for z in a]
    B = _clear(a)
    proposal = right_factor_certificate(P, B)
    witness_G = right_factor_certificate(G, B)
    if proposal is None or witness_G is None:
        raise ArithmeticError('right-gcd divisibility verification failed')
    return dict(factor=B, proposal=proposal, divides_candidate=witness_G)


def discover_space_factors(P, basis, value):
    """Discover checked right-factor proposals from an entire supplied space.

    This decides the space before extracting its gcds. Rational-q parameter
    basis vectors are sufficient here because every resulting operator is
    proved pointwise in the entire parameter space, rather than chosen as an
    unverified basis vector of a Plucker solution space.
    """
    from reduce_search import order
    result = decide_coefficient_space(P, basis, value)
    factors, seen = [], set()
    for G in result['operators']:
        if not G:
            continue
        gcd = right_gcd_factor(P, G)
        B = gcd['factor']
        key = tuple(sorted(B.items()))
        if order(B) < order(P) and key not in seen:
            seen.add(key)
            factors.append(dict(candidate=G, **gcd))
    result['factors'] = factors
    return result


def reduce_in_rectangle(P, value, e_order, q_degree):
    """Iterate bounded-space discovery and independently verified reduction.

    P F=0 pointwise is the initial premise. Each retained gcd factor is tested
    by the pointwise backend; finite prefix scalar repair is enabled. Search
    exhaustion certifies only this chosen polynomial rectangle, never global
    minimality. Missing exact values are reported without invented samples.
    """
    from factor_machine import reduce_pointwise
    from reduce_search import order
    rectangular_space(e_order, q_degree)  # validate before work
    spaces, missing = [], []
    def oracle(current):
        basis = rectangular_space(min(e_order, order(current)-1), q_degree)
        try:
            space = discover_space_factors(current, basis, value)
        except LookupError as exc:
            missing.append(str(exc))
            return
        spaces.append(space)
        yield from (f['proposal'] for f in space['factors'])
    result = reduce_pointwise(P, value, oracle, repair_prefix=True)
    result['spaces'] = spaces
    result['complete_factor_cover'] = False
    result['search_scope'] = dict(e_order=e_order, q_degree=q_degree,
        scalar_field='Q(q)', global_minimality='not_certified')
    if missing:
        result.update(status='needs_values', missing=missing[-1])
    return result


def _op_rows(P):
    return [[*key, int(c)] for key,c in sorted(P.items())]


def main(argv=None):
    """Sage CLI: bounded operator-space search followed by pointwise reduction."""
    import argparse
    import json
    from pathlib import Path
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('input', type=Path, help='JSON P rows [E,Q,q,c], exact values {N:[[q,c],...]}')
    ap.add_argument('--E-order', required=True, type=int)
    ap.add_argument('--Q-degree', required=True, type=int)
    ap.add_argument('--fit-windows', type=int, help='fast untrusted fit on this many initial windows; retained factors still kernel-checked')
    ap.add_argument('--lean', type=Path, help='save the kernel-checked accepted reduction chain')
    ap.add_argument('--output', type=Path, help='write JSON discovery and pointwise reduction report')
    args = ap.parse_args(argv)
    data = json.loads(args.input.read_text())
    if data.get('valid_from', 0) != 0:
        ap.error('initial P F=0 must hold from index zero')
    def read_rows(rows, keysize):
        out = {}
        for row in rows:
            if len(row) != keysize+1:
                raise ValueError('invalid monomial row')
            key = tuple(row[:keysize]) if keysize > 1 else row[0]
            if key in out:
                raise ValueError('duplicate monomial')
            out[key] = row[-1]
        return out
    P = operator(read_rows(data['P'], 3))
    values = {int(n): read_rows(rows, 1) for n,rows in data['values'].items()}
    def value(n):
        if n not in values:
            raise LookupError(f'exact F({n}) required')
        return values[n]
    if args.fit_windows is not None:
        if args.fit_windows <= 0:
            ap.error('--fit-windows must be positive')
        from factor_fit import reduce_by_fitting
        result = reduce_by_fitting(P, value, args.E_order, args.Q_degree, range(args.fit_windows))
    else:
        result = reduce_in_rectangle(P, value, args.E_order, args.Q_degree)
    kernel_checked = False
    if result['steps']:
        from factor_machine import lean_pointwise_chain
        from factor_certificate import check_and_publish
        check_and_publish(lean_pointwise_chain(result, 'FactorDiscovery'), args.lean)
        kernel_checked = True
    spaces = []
    for s in result.get('spaces', []):
        cert = s['certificate']
        spaces.append(dict(parameter_dimension=s['parameter_dimension'],
            parameter_basis=[[str(a) for a in v] for v in s['parameter_basis']],
            recurrence=_op_rows(cert['recurrence']),
            recurrence_onset=cert['recurrence_onset'], cutoff=cert['cutoff'],
            backward_recurrence=_op_rows(cert['backward_recurrence']),
            backward_shift=cert['backward_shift'], backward_onset=cert['backward_onset'],
            candidates=[_op_rows(G) for G in s['operators']],
            factor_proposals=[dict(T=_op_rows(f['proposal'][0]),
                B=_op_rows(f['proposal'][1]), D=_op_rows(f['proposal'][2])) for f in s['factors']]))
    report = dict(status=result['status'], initial=_op_rows(result['initial']),
        result=_op_rows(result['result']), accepted_steps=len(result['steps']),
        minimality=result['minimality'], complete_factor_cover=False,
        premise='initial P F=0 at every index; supplied values are exact F',
        search_scope=result['search_scope'], spaces=spaces, kernel_checked=kernel_checked,
        accepted_chain=[dict(T=_op_rows(step['T']), B=_op_rows(step['B']),
            D=_op_rows(step['scale'] or {(0,0,0):1}),
            prefix_repaired=bool(step.get('prefix_repaired')),
            status=step['status']) for step in result['steps']])
    if 'fits' in result:
        report['finite_fits'] = [dict(windows=f['windows'], parameter_dimension=f['parameter_dimension'],
                                    status=f['status']) for f in result['fits']]
    if 'missing' in result:
        report['missing'] = result['missing']
    text = json.dumps(report, indent=2)+'\n'
    if args.output:
        args.output.write_text(text)
    else:
        print(text, end='')
    return report


if __name__ == '__main__':
    main()

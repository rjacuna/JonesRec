"""Bounded direct fixed-Ahat flux probes on the actual seven-binder source.

Factored ratio evaluation avoids multivariate expansion of the order13 target.
Random collocation is a search diagnostic, never a proof of existence or
nonexistence. Even a consistent result requires exact symbolic reconstruction,
independent rational replay, every boundary, and source identification in Lean.
"""
import argparse
import hashlib
import itertools
import json
import random
import sys
import time
from pathlib import Path
ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / 'aj'))
from sage.all import GF, matrix, vector
from knot_sum import Compiler
from knot_hypergeom import Term
from pretty import load
from certificate_811_local import WORD, OUT


class FactoredEvaluation:
    def __init__(self, term, prime, A):
        self.term = term
        self.p = prime
        self.A = A
        self.quantum_scale_inv = pow((A*A-pow(A, -2, prime)) % prime, -1, prime)
        self.ratios = {}
        for name in term.names:
            scalar, parts = term.ratio_factors(name, 1)
            self.ratios[name] = (scalar.numerator().dict(), scalar.denominator().dict(),
                                [(self.affine(p), int(e)) for p, e in parts.items()])
        self.n_denominator = [(form, -e) for form, e in self.ratios['n'][2] if e < 0]

    def affine(self, p):
        if p.total_degree() > 1:
            raise ValueError('nonlinear factorial index')
        c = p.constant_coefficient()
        es = [p.monomial_coefficient(x) for x in self.term.indices.gens()]
        if any(x.denominator() != 1 for x in [c]+es):
            raise ValueError('unresolved fractional lattice')
        return int(c), tuple(map(int, es))

    def polynomial(self, items, xs):
        p = self.p
        out = 0
        for es, c in items.items():
            if c.denominator() != 1:
                raise ValueError('unexpected rational scalar coefficient')
            value = int(c) % p
            for x, e in zip([self.A]+xs, es):
                if e:
                    value = value*pow(x, int(e), p) % p
            out = (out+value) % p
        return out

    def qi(self, form, xs):
        c, es = form
        p = self.p
        u = pow(self.A, 2*c, p)
        for x, e in zip(xs, es):
            if e:
                u = u*pow(x, 2*e, p) % p
        return (u-pow(u, -1, p))*self.quantum_scale_inv % p

    def ratio(self, name, xs):
        num, den, factors = self.ratios[name]
        p = self.p
        out = self.polynomial(num, xs)*pow(self.polynomial(den, xs), -1, p) % p
        for f, e in factors:
            out = out*pow(self.qi(f, xs), e, p) % p
        return out

    def denominator(self, xs, order):
        """Common product of the n-ratio's factorial pole factors, no expansion."""
        p = self.p
        xs = list(xs)
        out = 1
        for i in range(order):
            for form, e in self.n_denominator:
                out = out*pow(self.qi(form, xs), e, p) % p
            xs[0] = xs[0]*self.A % p
        return out


def weak_compositions(total, count):
    if count == 1:
        yield (total,)
    else:
        for i in range(total+1):
            for rest in weak_compositions(total-i, count-1):
                yield (i,)+rest


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--degree', type=int, default=0)
    ap.add_argument('--seed', type=int, default=81120261002)
    ap.add_argument('--prime', type=int, default=1000003)
    ap.add_argument('--A', type=int, default=2)
    ap.add_argument('--N', type=int, default=3, help='Xn=A^n, not physical color')
    args = ap.parse_args()
    OUT.mkdir(parents=True, exist_ok=True)
    start = time.perf_counter()
    source = Compiler().compile(WORD, 4, collapse_runs=True, simplify_support=True)
    term = Term(source).unit_lattice()
    ev = FactoredEvaluation(term, args.prime, args.A)
    op, _ = load('8_11', 'A')
    order = max(b for b, j, e in op)
    p = args.prime
    q = pow(args.A, -4, p)
    Q = pow(args.N, -4, p)
    # Stored coefficient convention: F(n)=J(n+1); no pretty-printer color offset.
    qp = {e: pow(q, e, p) for b, j, e in op}
    Qp = {j: pow(Q, j, p) for b, j, e in op}
    a = [0]*(order+1)
    for (b, j, e), c in op.items():
        a[b] = (a[b]+c*qp[e]*Qp[j]) % p
    if not any(a):
        raise ValueError('operator vanished at this specialization')
    # Numerators of total degree d in squared monomial source coordinates.
    powers = [tuple(2*e for e in es) for d in range(args.degree+1)
              for es in weak_compositions(d, len(term.names)-1)]
    unknowns = len(powers)*(len(term.names)-1)
    print(json.dumps(dict(phase='prepared', source_binders=term.names[1:],
                          target_order=order, target_terms=len(op), unknowns=unknowns,
                          preparation_seconds=time.perf_counter()-start)), flush=True)
    # Independent check of the evaluator against factorial quotients on an
    # overlapping admissible support point, for every original source shift.
    F = GF(p)
    env = dict(zip(term.names, [20, 8, 9, 34, 10, 11, 35, 36]))
    xs = [pow(args.A, env[name], p) for name in term.names]
    value = term.scalar_value(env, F(args.A))
    ratio_checks = 0
    for name in term.names:
        moved = dict(env)
        moved[name] += 1
        quotient = term.scalar_value(moved, F(args.A))/value
        if F(ev.ratio(name, xs)) != quotient:
            raise ArithmeticError(('factored ratio differs from direct factorial source', name))
        ratio_checks += 1
    rng = random.Random(args.seed)
    rows, rhs, samples = [], [], []
    skipped = 0
    target_samples = unknowns+16
    while len(rows) < target_samples:
        xs = [args.N]+[rng.randrange(2, p-1) for _ in term.names[1:]]
        try:
            shifted = list(xs)
            ratio = 1
            target = a[0]
            for i in range(1, order+1):
                ratio = ratio*ev.ratio('n', shifted) % p
                target = (target+a[i]*ratio) % p
                shifted[0] = shifted[0]*args.A % p
            D = ev.denominator(xs, order)
            Di = pow(D, -1, p)
            base = []
            for es in powers:
                m = 1
                for x, e in zip(xs[1:], es):
                    if e:
                        m = m*pow(x, e, p) % p
                base.append(m)
            row = []
            for j, name in enumerate(term.names[1:]):
                shifted = list(xs)
                shifted[j+1] = shifted[j+1]*args.A % p
                factor = ev.ratio(name, xs)*pow(ev.denominator(shifted, order), -1, p) % p
                row += [m*(factor*pow(args.A, es[j], p)-Di) % p
                        for m, es in zip(base, powers)]
        except (ValueError, ZeroDivisionError):
            skipped += 1
            continue
        rows.append(row)
        rhs.append(target)
        samples.append(xs[1:])
    M = matrix(F, rows)
    b = vector(F, rhs)
    rank = M.rank()
    augmented = M.augment(matrix(F, len(b), 1, list(b))).rank()
    report = dict(knot='8_11', word=WORD, phase='fixed_operator_collocation_probe',
                  target_order=order, target_terms=len(op),
                  target_sha256=hashlib.sha256((ROOT/'out/qholo/8_11_ahat.json').read_bytes()).hexdigest(),
                  source_binders=term.names[1:], degree_in_squared_coordinates=args.degree,
                  numerator_exponents=powers, prime=p, parameters=dict(A=args.A, Xn=args.N),
                  seed=args.seed, matrix_shape=list(map(int, M.dimensions())),
                  rank=int(rank), augmented_rank=int(augmented), consistent=rank == augmented,
                  skipped_pole_samples=skipped, independent_factorial_ratio_checks=ratio_checks,
                  denominator_strategy='product of all factorial poles of forward n shifts 0..12',
                  denominator_factors=[(c, list(es), e) for (c, es), e in ev.n_denominator],
                  operator_coefficients_specialized=a, sample_coordinates=samples,
                  seconds=time.perf_counter()-start,
                  generic_nonexistence_certified=False, exact_symbolic_certificate_found=False,
                  boundaries_certified=False, ann_all_proved=False)
    if rank == augmented:
        solution = M.solve_right(b)
        if M*solution != b:
            raise ArithmeticError('collocation solution does not replay')
        report['candidate_coefficients_mod_prime'] = list(map(int, solution))
    save_path = OUT/f'fixed_probe_degree{args.degree}_seed{args.seed}.json'
    save_path.write_text(json.dumps(report, indent=2)+'\n')
    print(json.dumps({k: v for k, v in report.items()
                      if k not in ['sample_coordinates', 'numerator_exponents', 'denominator_factors']}),
          flush=True)


if __name__ == '__main__':
    main()

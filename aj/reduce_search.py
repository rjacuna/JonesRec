"""Untrusted factor discovery and exact division for the reduction machine.

The plain-Python search is deliberately bounded: monic first-order factors
E-c*q^a*Q^j. Exhausting it is NOT a minimality certificate. Higher-order
candidates can be supplied through the same division/certificate interface.
"""
from reduce_window import operator, multiply, prepare_reduction


def order(P):
    return max((b for b, _, _ in P), default=-1)


def subtract(P, R):
    out = dict(P)
    for key, c in R.items():
        out[key] = out.get(key, 0) - c
    return {key: c for key, c in out.items() if c}


def right_divide_monic(P, B):
    """P=T*B+R over Z[q^±1,Q][E], for monic B. Never left division."""
    P, B = operator(P), operator(B)
    k = order(B)
    if k < 0 or {key: c for key, c in B.items() if key[0] == k} != {(k, 0, 0): 1}:
        raise ValueError('divisor must be monic in E')
    R, T = dict(P), {}
    while R and order(R) >= k:
        r = order(R)
        term = {(b - k, j, e): c for (b, j, e), c in R.items() if b == r}
        T = subtract(T, {key: -c for key, c in term.items()})
        R = subtract(R, multiply(term, B))
        if order(R) >= r:
            raise ArithmeticError('right division did not decrease order')
    return T, R


def discover_monomial_factors(P, q_exponents, Q_degrees, constants=(-1, 1)):
    """Find every factor in the explicitly supplied finite family."""
    if order(P) <= 1:
        return
    for j in Q_degrees:
        for a in q_exponents:
            for c in constants:
                if not c:
                    continue
                B = {(1, 0, 0): 1, (0, j, a): -c}
                T, rem = right_divide_monic(P, B)
                if not rem:
                    yield T, B


def reduce_candidates(P, values, candidates, valid_from=0):
    """Consume a candidate oracle(current P) and retain annihilating factors.

    Returns an auditable chain, with thresholds propagated after each step.
    Does not claim minimality. Candidate oracle yields (T,B) or (T,B,scale).
    Missing-value requests are returned explicitly; failed windows are kept.
    """
    initial = operator(P)
    current, threshold, steps, attempts = initial, valid_from, [], []
    while order(current) > 0:
        accepted = False
        missing = []
        for proposal in candidates(current):
            T, B = proposal[:2]
            scale = proposal[2] if len(proposal) == 3 else None
            if order(B) >= order(current) or order(B) < 0:
                continue
            try:
                check = prepare_reduction(current, T, B, values, threshold, scale)
            except ValueError as exc:
                if str(exc).startswith('missing exact F values:'):
                    missing.append(str(exc))
                    continue
                raise
            attempts.append(check)
            if check['status'] != 'conditional_zero_tail':
                continue
            steps.append(dict(P=current, T=operator(T), B=operator(B), scale=scale, check=check))
            current, threshold = operator(B), check['window_start']
            accepted = True
            break
        if not accepted:
            return dict(status='needs_values' if missing else 'search_exhausted',
                        initial=initial, result=current, valid_from=threshold,
                        steps=steps, attempts=attempts, missing=missing,
                        minimality='not_certified')
    return dict(status='zero_sequence_candidate', initial=initial, result=current,
                valid_from=threshold, steps=steps, attempts=attempts, missing=[],
                minimality='not_certified')


def first_order_witness(result, values):
    """A nonzero monomial value for a final monic E-c*q^a*Q^j factor."""
    B = result['result']
    if len(B) != 2 or B.get((1, 0, 0)) != 1:
        return None
    trailing = [key for key in B if key[0] == 0]
    if len(trailing) != 1:
        return None
    available = values
    return next((n for n in sorted(available) if n >= result['valid_from'] and
                 len({e: c for e, c in values[n].items() if c}) == 1), None)


def lean_chain(result, values, namespace='ReductionChain'):
    """Compose step proofs, retaining only the ORIGINAL annihilation premise."""
    import re
    from reduce_window import lean_reduction
    if not re.fullmatch(r'[A-Za-z][A-Za-z0-9_]*', namespace):
        raise ValueError('namespace must be a simple Lean identifier')
    steps = result['steps']
    if not steps:
        if first_order_witness(result, values) is None:
            raise ValueError('no accepted reduction or supported minimality certificate to export')
        P = result['result']
        T = {(0, 0, 0): 1}
        check = prepare_reduction(P, T, P, values, result['valid_from'])
        steps = [dict(P=P, T=T, B=P, scale=None, check=check)]
    names = [namespace + 'Step' + str(i) for i in range(len(steps))]
    sources = []
    for name, step in zip(names, steps):
        source = lean_reduction(step['P'], step['T'], step['B'], values,
                                step['check']['valid_from'], namespace=name, scale=step['scale'])
        sources.append('\n'.join(line for line in source.splitlines() if not line.startswith('import ')))
    witness = first_order_witness(result, values)
    all_indices = sorted({n for step in steps for n in step['check']['required_indices']} |
                         ({witness} if witness is not None else set()))
    def value(v):
        return ' + '.join(f'({c} : RatFunc ℚ) * (RatFunc.X ^ ' + (str(e) if e >= 0 else f'({e} : ℤ)') + ')'
                          for e, c in sorted(v.items()) if c) or '0'
    valexpr = '0'
    for n in reversed(all_indices):
        valexpr = f'if N = {n} then ({value(values[n])}) else ({valexpr})'
    proof = []
    for i, (name, step) in enumerate(zip(names, steps)):
        idx = step['check']['required_indices']
        proof.append(f'  have hv{i} : ∀ N ∈ ({{{", ".join(map(str, idx))}}} : Finset ℕ), f N = {name}.values N := by')
        if not idx:
            proof.append('    simp')
        else:
            proof += ['    intro N hN', '    simp only [Finset.mem_insert, Finset.mem_singleton] at hN']
            if len(idx) == 1:
                proof.append('    subst N')
                proof.append(f'    simpa [{name}.values, {name}.q, values] using hvalues {idx[0]} (by decide)')
            else:
                proof.append('    rcases hN with ' + ' | '.join('rfl' for _ in idx))
                proof += [f'    · simpa [{name}.values, {name}.q, values] using hvalues {n} (by decide)' for n in idx]
        prev = 'hP' if i == 0 else f'htail{i-1}'
        proof.append(f'  have htail{i} := {name}.zero_tail f {prev} hv{i}')
    last = len(steps) - 1
    previous = 'hP' if last == 0 else f'htail{last-1}'
    proof.append(f'  exact ⟨htail{last}, {names[-1]}.annihilates f {previous} hv{last}⟩')
    first_start = steps[0]['check']['valid_from']
    last_start = steps[-1]['check']['window_start']
    conclusion = f'''
namespace {namespace}
open JonesRec.Ore JonesRec.Ore.PolyAction
noncomputable def values (N : ℕ) : RatFunc ℚ := {valexpr}
theorem certified (f : ℕ → RatFunc ℚ)
    (hP : ∀ N, {first_start} ≤ N → act {names[0]}.q {names[0]}.P f N = 0)
    (hvalues : ∀ N ∈ ({{{', '.join(map(str, all_indices))}}} : Finset ℕ), f N = values N) :
    (∀ N, {last_start} ≤ N → act {names[-1]}.q {names[-1]}.B f N = 0) ∧
    toOre {names[-1]}.q {names[-1]}.B • (f : Gm (RatFunc ℚ)) = 0 := by
{chr(10).join(proof)}
#print axioms certified
end {namespace}
'''
    witness = first_order_witness(result, values)
    if witness is not None:
        lastns = names[-1]
        conclusion += f'''
namespace {namespace}
open JonesRec.Ore JonesRec.Ore.PolyAction
 theorem minimal (f : ℕ → RatFunc ℚ)
    (hP : ∀ N, {first_start} ≤ N → act {names[0]}.q {names[0]}.P f N = 0)
    (hvalues : ∀ N ∈ ({{{', '.join(map(str, all_indices))}}} : Finset ℕ), f N = values N) :
    ann (f : Gm (RatFunc ℚ)) = Submodule.span (QWeyl (RatFunc ℚ) {lastns}.q)
      {{toOre {lastns}.q {lastns}.B}} := by
  have hcert := certified f hP hvalues
  have hf : (f : Gm (RatFunc ℚ)) ≠ 0 := by
    refine germ_ne_zero_of_window f 1 {last_start} (coefficient {lastns}.q {lastns}.B)
      ?_ ?_ {witness} (by decide) ?_
    · intro N hN
      rw [← act_eq_sum {lastns}.q {lastns}.B 1 (by simp [{lastns}.B])]
      exact hcert.1 N hN
    · intro N _
      simp [coefficient, {lastns}.B, {lastns}.q, RatFunc.X_ne_zero]
    · rw [hvalues {witness} (by decide)]
      norm_num [values, RatFunc.X_ne_zero]
  have hord : ExactOrd (toOre {lastns}.q {lastns}.B) 1 := by
    constructor
    · intro i hi
      simp [toOre, {lastns}.B, SkewPolynomial.coeff_monomial, SkewPolynomial.coeff_C,
        show ¬ (i = 0) by omega, show ¬ (1 = i) by omega]
    · simp [toOre, {lastns}.B, SkewPolynomial.coeff_monomial]
  exact ann_eq_span _ 1 hord hcert.2 (fun R hR hRf => eq_zero_of_ordLT_one {lastns}.q hR hf hRf)
#print axioms minimal
end {namespace}
'''
    return ('import JonesRec.Ore.PolyAction\nimport JonesRec.Ore.SingularWindow\nimport JonesRec.Ore.Ann\n' +
            '\n'.join(sources) + conclusion)


def main(argv=None):
    import argparse
    import json
    from pathlib import Path
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('input', type=Path, help='JSON with P rows [b,j,e,c], values and optional valid_from')
    ap.add_argument('--q-min', type=int, default=-4)
    ap.add_argument('--q-max', type=int, default=4)
    ap.add_argument('--Q-max', type=int, default=2)
    ap.add_argument('--constants', default='-2,-1,1,2')
    ap.add_argument('--candidates', type=Path, help='JSON list of candidate operators (each a list of rows)')
    ap.add_argument('--rational-division', action='store_true', help='Sage: allow nonmonic supplied candidates')
    ap.add_argument('--lean', type=Path, help='export the accepted reduction chain')
    ap.add_argument('--namespace', default='ReductionChain')
    ap.add_argument('--check-lean', action='store_true', help='compile the exported chain; requires --lean')
    args = ap.parse_args(argv)
    data = json.loads(args.input.read_text())
    def read_op(rows):
        out = {}
        for b, j, e, c in rows:
            if (b, j, e) in out:
                raise ValueError('duplicate monomial')
            out[b, j, e] = c
        return operator(out)
    P = read_op(data['P'])
    values = {int(n): dict(rows) for n, rows in data['values'].items()}
    supplied = [read_op(rows) for rows in json.loads(args.candidates.read_text())] if args.candidates else []
    if args.q_min > args.q_max or args.Q_max < 0:
        raise ValueError('invalid search bounds')
    constants = [int(s) for s in args.constants.split(',')]
    def oracle(current):
        for B in supplied:
            if not (0 <= order(B) < order(current)):
                continue
            if args.rational_division:
                from reduce_sage import right_factor_certificate
                cert = right_factor_certificate(current, B)
                if cert is not None:
                    yield cert
            else:
                T, remainder = right_divide_monic(current, B)
                if not remainder:
                    yield T, B
        yield from discover_monomial_factors(current, range(args.q_min, args.q_max + 1),
                                             range(args.Q_max + 1), constants)
    result = reduce_candidates(P, values, oracle, data.get('valid_from', 0))
    if args.check_lean and not args.lean:
        ap.error('--check-lean requires --lean')
    checked = False
    if args.lean and (result['steps'] or first_order_witness(result, values) is not None):
        source = lean_chain(result, values, args.namespace)
        args.lean.parent.mkdir(parents=True, exist_ok=True)
        args.lean.write_text(source)
        if args.check_lean:
            import subprocess
            import sys
            proc = subprocess.run(['lake', 'env', 'lean', str(args.lean.resolve())],
                                  cwd=Path(__file__).resolve().parents[1] / 'lean',
                                  capture_output=True, text=True)
            if proc.returncode or 'sorryAx' in proc.stdout + proc.stderr:
                print(proc.stdout + proc.stderr, file=sys.stderr)
                raise RuntimeError('Lean rejected the reduction certificate')
            checked = True
    def rows(op):
        return [[*key, c] for key, c in sorted(op.items())]
    summary = dict(status=result['status'], initial_order=order(P), final_order=order(result['result']),
                   result=rows(result['result']), valid_from=result['valid_from'],
                   minimality=('kernel_checked_conditional' if checked and first_order_witness(result, values) is not None
                               else result['minimality']), kernel_checked=checked, missing=result['missing'],
                   checked_candidates=len(result['attempts']),
                   steps=[dict(P=rows(s['P']), T=rows(s['T']), B=rows(s['B']),
                               scale=rows(s['scale']) if s['scale'] is not None else [[0, 0, 0, 1]],
                               check=s['check']) for s in result['steps']])
    print(json.dumps(summary, indent=2))
    return 0


if __name__ == '__main__':
    raise SystemExit(main())

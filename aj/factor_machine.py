"""Conditional, pointwise Ore reduction with an exact-value provider.

The initial premise is P F=0 at EVERY index. Discovery is untrusted. A right
factor B is retained only after checking T B=D P and its sufficient zero
prefix/window. Each accepted step has a kernel-only Lean proof, conditional
on the original annihilation and exact values. Search exhaustion never implies
minimality. This backend uses Q(q) values and polynomial-in-Q operators; other
coefficient domains require an adapter with its own normalization proof.
"""
from reduce_window import operator, multiply, residual, prepare_reduction, lean_reduction
from reduce_search import order


def classify_factor(P, T, B, value, scale=None):
    """Lazy exact testing: one failed residual rejects B immediately.

    value(n) must return an exact Laurent polynomial, or raise LookupError.
    Evaluation results are cached across factors by reduce_pointwise.
    """
    P, T, B = map(operator, (P, T, B))
    if not (0 <= order(B) < order(P)):
        raise ValueError('candidate must be a proper, nonzero right factor')
    D = {(0, 0, 0): 1} if scale is None else operator(scale)
    if not D or any(b for b, _, _ in D):
        raise ValueError('denominator-clearing scale must be nonzero and order zero')
    if multiply(T, B) != multiply(D, P) or not T:
        raise ValueError('invalid exact right-factor identity')
    d = order(T)
    leading = [(j, e) for b, j, e in T if b == d]
    start = (max(e for _, e in leading) - min(e for _, e in leading) + 1
             if len({j for j, _ in leading}) > 1 else 0)
    values = {}
    for n in range(start + d):
        for b, _, _ in B:
            if n + b not in values:
                values[n + b] = value(n + b)
        r = residual(B, values, n)
        if r:
            return dict(status='rejected', index=n, residual=r,
                        values=values, window_start=start, window_length=d)
    check = prepare_reduction(P, T, B, values, scale=D, pointwise=True)
    return dict(status='proved_pointwise_under_input_premise', values=values, check=check)



def repair_prefix_factor(P, T, B, value, scale=None):
    """Repair a zero-tail factor by killing its finitely many early residuals.

    Returns an exact proposal (Tnew,S*B,Dnew), or None if the sufficient tail
    window fails. Every scalar shift is retained in the cleared Ore identity.
    The returned proposal is still checked independently by classify_factor
    and Lean; no reconstructed residual values are substituted for honest F.
    """
    P,T,B=map(operator,(P,T,B))
    D={(0,0,0):1} if scale is None else operator(scale)
    if not T or not D or any(b for b,j,e in D) or multiply(T,B)!=multiply(D,P):
        raise ValueError('invalid original factor identity')
    d=order(T)
    lc=[(j,e) for b,j,e in T if b==d]
    start=(max(e for j,e in lc)-min(e for j,e in lc)+1
           if len({j for j,e in lc})>1 else 0)
    low=min(b for b,j,e in T)
    trailing=[(j,e) for b,j,e in T if b==low]
    trailing_start=(max(e for j,e in trailing)-min(e for j,e in trailing)+1
                    if len({j for j,e in trailing})>1 else 0)
    start=max(start,trailing_start+low)
    vals={}
    def at(n):
        for b,j,e in B:
            if n+b not in vals: vals[n+b]=value(n+b)
        return residual(B,vals,n)
    if any(at(n) for n in range(start,start+d)):
        return None
    bad=[n for n in range(start) if at(n)]
    if not bad:
        return T,B,D
    S={(0,0,0):1}
    for n in bad:
        S=multiply(S,{(0,1,0):1,(0,0,n):-1})
    shifts=[{(0,j,e+b*j):c for (_,j,e),c in S.items()} for b in range(d+1)]
    U={(0,0,0):1}
    for s in shifts: U=multiply(U,s)
    Tnew={}
    for b in range(d+1):
        part={k:c for k,c in T.items() if k[0]==b}
        multiplier={(0,0,0):1}
        for a,s in enumerate(shifts):
            if a!=b: multiplier=multiply(multiplier,s)
        for k,c in multiply(multiplier,part).items():
            Tnew[k]=Tnew.get(k,0)+c
    Bnew=multiply(S,B)
    Dnew=multiply(U,D)
    if multiply(Tnew,Bnew)!=multiply(Dnew,P):
        raise ArithmeticError('prefix repair identity failed')
    return operator(Tnew),Bnew,Dnew


def reduce_pointwise(P, value, oracle, repair_prefix=True):
    """oracle(P) yields (T,B) or (T,B,D); no completeness is presumed.

    All tested factors and rejection witnesses are retained. Accepted operators
    strictly decrease E-order. Finite oracle termination is its own contract;
    an infinite enumeration is not a finite-time decision procedure.
    """
    initial = current = operator(P)
    if not initial:
        raise ValueError('input annihilator must be nonzero')
    cache, attempts, steps = {}, [], []
    def exact(n):
        if n not in cache:
            cache[n] = value(n)
        return cache[n]
    while order(current) > 0:
        accepted = False
        for proposal in oracle(current):
            T, B = proposal[:2]
            D = proposal[2] if len(proposal) == 3 else None
            try:
                result = classify_factor(current, T, B, exact, D)
            except LookupError as exc:
                return dict(status='needs_values', missing=str(exc), initial=initial,
                            result=current, steps=steps, attempts=attempts, values=cache,
                            minimality='not_certified')
            attempt = dict(P=current, T=operator(T), B=operator(B), scale=D, **result)
            attempts.append(attempt)
            if result['status'] == 'rejected':
                if not repair_prefix:
                    continue
                try:
                    repaired = repair_prefix_factor(current, T, B, exact, D)
                    if repaired is None:
                        continue
                    T, B, D = repaired
                    result = classify_factor(current, T, B, exact, D)
                except LookupError as exc:
                    return dict(status='needs_values', missing=str(exc), initial=initial,
                                result=current, steps=steps, attempts=attempts, values=cache,
                                minimality='not_certified')
                attempt = dict(P=current, T=T, B=B, scale=D, prefix_repaired=True, **result)
                attempts.append(attempt)
                if result['status'] == 'rejected':
                    raise ArithmeticError('repaired factor unexpectedly failed')
            steps.append(attempt)
            current, accepted = operator(B), True
            break
        if not accepted:
            break
    return dict(status='reduced' if steps else 'search_exhausted', initial=initial,
                result=current, steps=steps, attempts=attempts, values=cache,
                minimality='not_certified', annihilation_premise='initial P F=0 at every index')


def lean_pointwise_chain(result, namespace='PointwiseReduction'):
    """Compose accepted steps; only the original P annihilation is assumed."""
    import re
    if not re.fullmatch('[A-Za-z][A-Za-z0-9_]*', namespace):
        raise ValueError('invalid Lean namespace')
    if not result['steps']:
        raise ValueError('no accepted reductions to export')
    sources, premises, proof = [], [], []
    for i, step in enumerate(result['steps']):
        ns = f'{namespace}Step{i}'
        sources.append(lean_reduction(step['P'], step['T'], step['B'], step['values'],
                                      namespace=ns, scale=step['scale'], pointwise=True))
        premises.append(f'    (hv{i} : ∀ N ∈ ({{{", ".join(map(str, step["check"]["required_indices"]))}}} : Finset ℕ), f N = {ns}.values N)')
        prev = 'hP' if i == 0 else f'h{i-1}'
        if i:
            # Stored coefficient lists match exactly, including representation.
            proof.append(f'  have hp{i} : ∀ N, act {ns}.q {ns}.P f N = 0 := by\n    simpa [{ns}.q, {ns}.P, {namespace}Step{i-1}.q, {namespace}Step{i-1}.B] using {prev}')
            prev = f'hp{i}'
        proof.append(f'  have h{i} := {ns}.pointwise_annihilates f {prev} hv{i}')
    last = len(result['steps']) - 1
    imports = sorted({line for source in sources for line in source.splitlines() if line.startswith('import ')})
    bodies = ['\n'.join(line for line in source.splitlines() if not line.startswith('import ')) for source in sources]
    return '\n'.join(imports + bodies) + f'''
namespace {namespace}
open JonesRec.Ore.PolyAction
theorem certified (f : ℕ → RatFunc ℚ)
    (hP : ∀ N, act {namespace}Step0.q {namespace}Step0.P f N = 0)
{chr(10).join(premises)} :
    ∀ N, act {namespace}Step{last}.q {namespace}Step{last}.B f N = 0 := by
{chr(10).join(proof)}
  exact h{last}
#print axioms certified
end {namespace}
'''



def lean_rejection(attempt, namespace='FactorRejection'):
    """Kernel-check a single nonzero residual; rejects pointwise annihilation."""
    import re
    if not re.fullmatch('[A-Za-z][A-Za-z0-9_]*', namespace):
        raise ValueError('invalid Lean namespace')
    if attempt['status'] != 'rejected':
        raise ValueError('a nonzero residual witness is required')
    n, B, values = attempt['index'], attempt['B'], attempt['values']
    r = residual(B, values, n)
    if not r:
        raise ValueError('zero residual cannot reject a factor')
    emin = min(r)
    pairs = [(e-emin,c) for e,c in sorted(r.items())]
    support = '{' + ', '.join(f'({e}, 0)' for e,c in pairs) + '}'
    cexpr = '0'
    for e,c in reversed(pairs):
        cexpr = f'if t = ({e}, 0) then ({c} : ℚ) else ({cexpr})'
    def qp(e): return f'q ^ {e}' if e >= 0 else f'q ^ ({e} : ℤ)'
    def val(v): return ' + '.join(f'({c} : RatFunc ℚ) * ({qp(e)})' for e,c in sorted(v.items()) if c) or '0'
    inds = sorted({n+b for b,j,e in B})
    vexpr = '0'
    for k in reversed(inds):
        vexpr = f'if N = {k} then ({val(values[k])}) else ({vexpr})'
    op = '[' + ', '.join(f'({b}, Polynomial.C (({c} : RatFunc ℚ) * ({qp(e)})) * Polynomial.X ^ {j})' for (b,j,e),c in sorted(B.items())) + ']'
    hv = '\n'.join(f'  have hv{k} := hvalues {k} (by decide)' for k in inds)
    hvs = ', '.join(f'hv{k}' for k in inds)
    hb = ('simp only [Finset.mem_singleton] at ht\n    subst t\n    omega' if len(pairs)==1 else
          'simp only [Finset.mem_insert, Finset.mem_singleton] at ht\n    rcases ht with ' + ' | '.join('rfl' for _ in pairs) + ' <;> omega')
    unitproof = 'pow_ne_zero' if emin >= 0 else 'zpow_ne_zero'
    return f"""import JonesRec.Ore.PolyAction
import JonesRec.Ore.SingularWindow
namespace {namespace}
open JonesRec.Ore JonesRec.Ore.PolyAction
noncomputable def q : RatFunc ℚ := RatFunc.X
noncomputable def B : Op (RatFunc ℚ) := {op}
noncomputable def values (N : ℕ) : RatFunc ℚ := {vexpr}
theorem rejected (f : ℕ → RatFunc ℚ)
    (hvalues : ∀ N ∈ ({{{', '.join(map(str,inds))}}} : Finset ℕ), f N = values N) :
    act q B f {n} ≠ 0 := by
{hv}
  have hs := sparse_rat_eval_ne_zero ({support} : Finset (ℕ × ℕ))
    (fun t => {cexpr}) {max(r)-emin+1} (by
    intro t ht
    {hb}) ({pairs[0][0]}, 0) (by decide) (by norm_num)
  have hh := mul_ne_zero ({unitproof} {str(emin) if emin >= 0 else f"({emin} : ℤ)"} (show q ≠ 0 from RatFunc.X_ne_zero)) hs
  convert hh using 1 <;>
    simp [PolyAction.act, termAct, B, values, q, {hvs}, Finset.sum_insert, Finset.sum_singleton] <;>
    field_simp [RatFunc.X_ne_zero] <;> ring
#print axioms rejected
end {namespace}
"""


def main(argv=None):
    import argparse
    import json
    import subprocess
    import tempfile
    from pathlib import Path
    from reduce_search import discover_monomial_factors, right_divide_monic
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('input', type=Path, help='P, exact values, optional candidates as [E,Q,q,coefficient] rows')
    ap.add_argument('--lean', required=True, type=Path, help='accepted pointwise chain; kernel check is mandatory')
    ap.add_argument('--namespace', default='PointwiseReduction')
    ap.add_argument('--rational-division', action='store_true', help='run under Sage for nonmonic candidates')
    ap.add_argument('--no-prefix-repair', dest='repair_prefix', action='store_false', help='disable scalar-family repair; only test supplied representatives')
    ap.add_argument('--monomial-search', action='store_true', help='also search the explicitly bounded first-order family')
    ap.add_argument('--q-min', type=int, default=-4)
    ap.add_argument('--q-max', type=int, default=4)
    ap.add_argument('--Q-max', type=int, default=2)
    args = ap.parse_args(argv)
    data = json.loads(args.input.read_text())
    if data.get('valid_from', 0) != 0:
        ap.error('this pointwise procedure requires P F=0 from index zero')
    if args.q_min > args.q_max or args.Q_max < 0:
        ap.error('invalid search bounds')
    def read_op(rows):
        out = {}
        for b, j, e, c in rows:
            if (b, j, e) in out:
                raise ValueError('duplicate operator monomial')
            out[b, j, e] = c
        return operator(out)
    P = read_op(data['P'])
    values = {}
    for n, rows in data['values'].items():
        v = {}
        for e, c in rows:
            if e in v:
                raise ValueError('duplicate sequence exponent')
            v[e] = c
        values[int(n)] = v
    supplied = [read_op(rows) for rows in data.get('candidates', [])]
    def value(n):
        if n not in values:
            raise LookupError(f'exact F({n}) required')
        return values[n]
    def oracle(current):
        for B in supplied:
            if not (0 <= order(B) < order(current)):
                continue
            if args.rational_division:
                from reduce_sage import right_factor_certificate
                proposal = right_factor_certificate(current, B)
                if proposal is not None:
                    yield proposal
            else:
                T, rem = right_divide_monic(current, B)
                if not rem:
                    yield T, B
        if args.monomial_search:
            yield from discover_monomial_factors(current, range(args.q_min, args.q_max+1),
                                                 range(args.Q_max+1), (-2,-1,1,2))
    result = reduce_pointwise(P, value, oracle, repair_prefix=args.repair_prefix)
    checked = False
    rejections = [a for a in result['attempts'] if a['status'] == 'rejected']
    if result['steps'] or rejections:
        parts = ([lean_pointwise_chain(result, args.namespace)] if result['steps'] else [])
        parts += [lean_rejection(a, args.namespace + 'Reject' + str(i)) for i,a in enumerate(rejections)]
        imports = sorted({line for part in parts for line in part.splitlines() if line.startswith('import ')})
        source = '\n'.join(imports + ['\n'.join(line for line in part.splitlines() if not line.startswith('import ')) for part in parts])
        root = Path(__file__).resolve().parents[1]
        # Check a temporary artifact first; publish only accepted source.
        with tempfile.TemporaryDirectory(prefix='jr-pointwise-') as tmp:
            path = Path(tmp) / 'Certificate.lean'
            path.write_text(source)
            proc = subprocess.run(['lake','env','lean',str(path)], cwd=root/'lean',
                                  capture_output=True, text=True)
            log = proc.stdout + proc.stderr
            if proc.returncode or 'sorryAx' in log:
                raise RuntimeError('Lean rejected pointwise chain:\n' + log)
        args.lean.parent.mkdir(parents=True, exist_ok=True)
        args.lean.write_text(source)
        checked = True
    def rows(op): return [[*k,c] for k,c in sorted(op.items())]
    summary = dict(status=result['status'], initial_order=order(P), final_order=order(result['result']),
                   result=rows(result['result']), kernel_checked=checked,
                   minimality='not_certified', search_scope='supplied candidates and optional bounded monomial family',
                   annihilation_premise='P F=0 for EVERY index; supplied values equal F',
                   accepted_steps=len(result['steps']),
                   rejections=[dict(index=a['index'], factor=rows(a['B']),
                                    residual=sorted(a['residual'].items()))
                               for a in result['attempts'] if a['status']=='rejected'])
    if 'missing' in result: summary['missing'] = result['missing']
    print(json.dumps(summary, indent=2))
    return 0

if __name__ == '__main__':
    raise SystemExit(main())

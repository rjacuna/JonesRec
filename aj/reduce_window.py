"""Prepare exact zero-window certificates for proposed right-factor reductions.

Operators: {(b,j,e): c} means c*q^e*Q^j*E^b on F(N), Q F(N)=q^N F(N).
Values: {N: {e: c}} are exact Laurent polynomials F(N). No specialisation
or modular evidence is accepted as symbolic equality. For stored Ahat acting
on J(N), use pretty.to_Q first; stored rec_C needs no coordinate shift.

The optional Lean exporter proves a conditional annihilation theorem, checking
all polynomial identities and the singularity bound. The remaining premise is P F = 0
pointwise from valid_from, and the supplied values must be those of F.
"""
from numbers import Integral


def clean(poly):
    return {k: int(v) for k, v in poly.items() if v}


def operator(op):
    if any(not isinstance(k, tuple) or len(k) != 3 or
           any(not isinstance(i, Integral) for i in k) or k[0] < 0 or k[1] < 0 or
           not isinstance(c, Integral) for k, c in op.items()):
        raise ValueError('expected integer coefficients and (E-order, Q-degree, q-exponent) keys')
    return clean(op)


def multiply(left, right):
    """Exact Ore product; E^b Q^j = q^(b*j) Q^j E^b."""
    out = {}
    for (b, j, e), c in operator(left).items():
        for (a, l, f), v in operator(right).items():
            key = b + a, j + l, e + f + b * l
            out[key] = out.get(key, 0) + c * v
    return clean(out)


def residual(op, values, n):
    out = {}
    for (b, j, e), c in op.items():
        value = values[n + b]
        if any(not isinstance(t, Integral) or not isinstance(v, Integral) for t, v in value.items()):
            raise ValueError('sequence values must be exact integer Laurent polynomials')
        for t, v in value.items():
            power = e + j * n + t
            out[power] = out.get(power, 0) + c * v
    return clean(out)


def prepare_reduction(P, T, B, values, valid_from=0, scale=None, *, multiplier=None, pointwise=False):
    """Check scale*P=T*B and the sufficient zero window for B F.

    scale is a nonzero order-zero polynomial, used to clear denominators.
    Alternatively multiplier is any Ore operator U, verifying T B = U P.

    Beyond the q-exponent span D of lc(T), distinct Q-powers evaluate
    to disjoint q-exponent intervals. Thus lc(T)(q,q^N) != 0 for N>D.
    With a single Q-power the coefficient never vanishes, so start at
    valid_from. Supports order-zero T (an empty residual window).
    """
    P, T, B = map(operator, (P, T, B))
    if pointwise and valid_from != 0:
        raise ValueError("pointwise certification requires initial validity from index zero")
    if not isinstance(valid_from, Integral) or valid_from < 0:
        raise ValueError('valid_from must be a nonnegative integer')
    if not P or not T or not B:
        raise ValueError('operators must be nonzero')
    if multiplier is not None and scale is not None:
        raise ValueError('use either scale or multiplier')
    general = multiplier is not None
    scale = operator(multiplier if general else ({(0, 0, 0): 1} if scale is None else scale))
    if not general and (not scale or any(b != 0 for b, _, _ in scale)):
        raise ValueError('scale must be nonzero and order zero')
    if multiply(T, B) != multiply(scale, P):
        raise ValueError('P != T*B after the specified left scale')
    d, k = max(b for b, _, _ in T), max(b for b, _, _ in B)
    lc = {(j, e): c for (b, j, e), c in T.items() if b == d}
    powers = [e for _, e in lc]
    span = max(powers) - min(powers)
    start = max(valid_from, span + 1 if len({j for j, _ in lc}) > 1 else 0)
    test_indices = range(0 if pointwise else start, start + d)
    needed = sorted({n + b for n in test_indices for b, _, _ in B})
    missing = [n for n in needed if n not in values]
    if missing:
        raise ValueError('missing exact F values: ' + str(missing))
    checks = [(n, residual(B, values, n)) for n in test_indices]
    zero = all(not v for _, v in checks)
    return dict(status=('conditional_pointwise_zero' if pointwise else 'conditional_zero_tail') if zero else 'window_failed',
                pointwise=pointwise,
                proper_reduction=k < max(b for b, _, _ in P),
                valid_from=int(valid_from), window_start=int(start), window_length=int(d),
                candidate_order=int(k), leading_q_span=int(span), required_indices=needed,
                residuals=[{'index': n, 'terms': sorted(v.items())} for n, v in checks],
                left_scale=[[*key, c] for key, c in sorted(scale.items())],
                premise='P F = 0 pointwise for N >= valid_from; supplied values equal F(N)',
                conclusion=(('B F = 0 for all N' if pointwise else 'B F = 0 for N >= window_start') if zero else None))


def lean_reduction(P, T, B, values, valid_from=0, namespace='ReductionCertificate', scale=None, *, multiplier=None, pointwise=False):
    """Export a conditional annihilator theorem. Lean checks the Ore identity,
    the leading bound, and all residual identities independently of Python.
    """
    import re
    if not re.fullmatch(r'[A-Za-z][A-Za-z0-9_]*', namespace):
        raise ValueError('namespace must be a simple Lean identifier')
    record = prepare_reduction(P, T, B, values, valid_from, scale, multiplier=multiplier, pointwise=pointwise)
    scale = operator(multiplier if multiplier is not None else ({(0, 0, 0): 1} if scale is None else scale))
    if record['status'] not in ('conditional_zero_tail', 'conditional_pointwise_zero'):
        raise ValueError('cannot export a failed zero window')
    P, T, B = map(operator, (P, T, B))
    d, start = record['window_length'], record['window_start']
    def qp(e):
        return f'q ^ {e}' if e >= 0 else f'q ^ ({e} : ℤ)'
    def scalar(c, e):
        return f'({c} : RatFunc ℚ) * ({qp(e)})'
    def polyop(op):
        terms = [f'({b}, Polynomial.C ({scalar(c, e)}) * Polynomial.X ^ {j})'
                 for (b, j, e), c in sorted(op.items())]
        return '[' + ', '.join(terms) + ']'
    def value(v):
        return ' + '.join(scalar(c, e) for e, c in sorted(v.items()) if c) or '0'
    indices = record['required_indices']
    valexpr = '0'
    for n in reversed(indices):
        valexpr = f'if N = {n} then ({value(values[n])}) else ({valexpr})'
    lc = [(j, e, c) for (b, j, e), c in sorted(T.items()) if b == d]
    emin = min(e for j, e, c in lc)
    single = len({j for j, e, c in lc}) == 1
    pairs = [(e - emin, 0 if single else j, c) for j, e, c in lc]
    supp = '{' + ', '.join(f'({e}, {j})' for e, j, c in pairs) + '}'
    cexpr = '0'
    for e, j, c in reversed(pairs):
        cexpr = f'if t = ({e}, {j}) then ({c} : ℚ) else ({cexpr})'
    boundN = str(max(e for e, j, c in pairs) + 1) if single else 'N'
    w = pairs[0]
    unit = qp(emin) + (f' * (q ^ N) ^ {lc[0][0]}' if single else '')
    unitproof = f"({'pow_ne_zero' if emin >= 0 else 'zpow_ne_zero'} _ hq)"
    if single: unitproof = f'mul_ne_zero {unitproof} (pow_ne_zero _ (pow_ne_zero _ hq))'
    splits = ' | '.join('rfl' for _ in pairs)
    hbound = ('simp only [Finset.mem_singleton] at ht\n    subst t\n    omega' if len(pairs) == 1 else
              f'simp only [Finset.mem_insert, Finset.mem_singleton] at ht\n    rcases ht with {splits} <;> omega')
    hv = '\n'.join(f'  have hv{n} := hvalues {n} (by decide)' for n in indices)
    hvs = ', '.join(f'hv{n}' for n in indices)
    window = ('  omega' if d == 0 else
              hv + f'\n  interval_cases j <;> simp [PolyAction.act, termAct, B, values' +
              (', ' + hvs if hvs else '') + '] at * <;> field_simp [q_ne_zero, RatFunc.X_ne_zero] <;> ring')
    pointwise_proof = ''
    if pointwise:
        prefix = ('    omega' if start == 0 else
                  '\n'.join('    ' + line.strip() for line in hv.splitlines()) +
                  '\n    interval_cases N <;> simp [PolyAction.act, termAct, B, values' +
                  (', ' + hvs if hvs else '') + '] at * <;> field_simp [q_ne_zero, RatFunc.X_ne_zero] <;> ring')
        pointwise_proof = f'''
theorem pointwise_annihilates (f : ℕ → RatFunc ℚ)
    (hP : ∀ N, act q P f N = 0)
    (hvalues : ∀ N ∈ ({{{', '.join(map(str, indices))}}} : Finset ℕ), f N = values N) :
    ∀ N, act q B f N = 0 := by
  intro N
  by_cases hN : {start} ≤ N
  · exact zero_tail f (fun n _ => hP n) hvalues N hN
  · have hn : N < {start} := by omega
{prefix}
#print axioms pointwise_annihilates
'''
    return f'''-- Generated by aj.reduce_window.lean_reduction. No native_decide.
import JonesRec.Ore.PolyAction
import JonesRec.Ore.SingularWindow

namespace {namespace}
open JonesRec.Ore JonesRec.Ore.PolyAction
noncomputable def q : RatFunc ℚ := RatFunc.X
instance : QGeneric q := JonesRec.Ore.qGeneric_X
theorem q_ne_zero : q ≠ 0 := RatFunc.X_ne_zero
noncomputable def P : Op (RatFunc ℚ) := {polyop(P)}
noncomputable def T : Op (RatFunc ℚ) := {polyop(T)}
noncomputable def B : Op (RatFunc ℚ) := {polyop(B)}
noncomputable def U : Op (RatFunc ℚ) := {polyop(scale)}
noncomputable def values (N : ℕ) : RatFunc ℚ := {valexpr}

theorem product_action (f : ℕ → RatFunc ℚ) (N : ℕ) :
    act q (mul q T B) f N = act q (mul q U P) f N := by
  have hq := q_ne_zero
  simp [PolyAction.act, mul, termMul, termAct, P, T, B, U, Polynomial.eval_comp, pow_add]
  <;> field_simp [q_ne_zero, RatFunc.X_ne_zero] <;> ring

theorem leading_regular (N : ℕ) (hN : {start} ≤ N) :
    coefficient q T {d} N ≠ 0 := by
  have hq := q_ne_zero
  have hs := sparse_rat_eval_ne_zero ({supp} : Finset (ℕ × ℕ))
    (fun t => {cexpr}) ({boundN}) (by
    intro t ht
    {hbound}) ({w[0]}, {w[1]}) (by decide) (by norm_num)
  have hu : ({unit} : RatFunc ℚ) ≠ 0 := by
    exact {unitproof}
  have hh := mul_ne_zero hu hs
  convert hh using 1 <;>
    simp [coefficient, T, q, Finset.sum_insert, Finset.sum_singleton] <;>
    field_simp [q_ne_zero, RatFunc.X_ne_zero] <;> ring

theorem zero_tail (f : ℕ → RatFunc ℚ)
    (hP : ∀ N, {valid_from} ≤ N → act q P f N = 0)
    (hvalues : ∀ N ∈ ({{{', '.join(map(str, indices))}}} : Finset ℕ), f N = values N) :
    ∀ N, {start} ≤ N → act q B f N = 0 := by
  apply reduction_zero_tail q T B {d} {start} (by simp [T]) f
  · intro N hN
    rw [product_action, act_mul]
    exact act_zero_tail q U (act q P f) {valid_from} hP N (by omega)
  · exact leading_regular
  · intro j hj
{chr(10).join('    ' + l[2:] if l.startswith('  ') else '    '+l for l in window.splitlines())}

theorem annihilates (f : ℕ → RatFunc ℚ)
    (hP : ∀ N, {valid_from} ≤ N → act q P f N = 0)
    (hvalues : ∀ N ∈ ({{{', '.join(map(str, indices))}}} : Finset ℕ), f N = values N) :
    toOre q B • (f : Gm (RatFunc ℚ)) = 0 := by
  rw [toOre_smul, germ_eq_zero_iff, Filter.eventually_atTop]
  exact ⟨{start}, zero_tail f hP hvalues⟩

#print axioms annihilates
{pointwise_proof}
end {namespace}
'''


def main(argv=None):
    import argparse
    import json
    from pathlib import Path
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('input', type=Path, help='JSON: P,T,B rows [b,j,e,c]; values map N to rows [e,c]')
    ap.add_argument('--lean', type=Path, help='write a conditional kernel-checkable Lean certificate')
    ap.add_argument('--namespace', default='ReductionCertificate')
    args = ap.parse_args(argv)
    data = json.loads(args.input.read_text())
    def rows_op(rows):
        op = {}
        for row in rows:
            if len(row) != 4 or any(not isinstance(v, int) for v in row):
                raise ValueError('operator rows must contain four integers')
            b, j, e, c = row
            if (b, j, e) in op:
                raise ValueError('duplicate operator monomial')
            op[b, j, e] = c
        return operator(op)
    ops = [rows_op(data[name]) for name in ('P', 'T', 'B')]
    values = {}
    for n, rows in data['values'].items():
        val = {}
        for e, c in rows:
            if not isinstance(e, int) or not isinstance(c, int) or e in val:
                raise ValueError('value rows need distinct integer exponents and integer coefficients')
            val[e] = c
        values[int(n)] = val
    start = data.get('valid_from', 0)
    scale = rows_op(data['scale']) if 'scale' in data else None
    record = prepare_reduction(*ops, values, start, scale)
    if args.lean:
        source = lean_reduction(*ops, values, start, namespace=args.namespace, scale=scale)
        args.lean.parent.mkdir(parents=True, exist_ok=True)
        args.lean.write_text(source)
    print(json.dumps(record, indent=2))
    return 0 if record['status'] == 'conditional_zero_tail' else 1


if __name__ == '__main__':
    raise SystemExit(main())

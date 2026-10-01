"""Constructive polynomial finite-state descriptions of q-holonomic sequences.

v(N+1)=M(q,q^N)v(N), F(N)=c(q,q^N)v(N). Supports addition, termwise
products, shifts, polynomial weighting, and prefix sums. The Lean exporter
proves the scalar recurrence from the transition system and discharges the
candidate certificate's initial-value premises. No fitted recurrence is
assumed. Rational-in-Q systems and general multisum telescoping are not yet
supported by this concrete exporter.
"""
from sage.all import matrix, vector, block_diagonal_matrix, QQ
from reduce_sage import K, R, q, Q, shifted, coefficients
from ann_cert import clear_lists, residual_recurrence, plan, zero_source
from reduce_window import prepare_reduction, lean_reduction


class State:
    def __init__(self, transition, initial, readout):
        self.M = matrix(K, transition)
        self.v0, self.c = vector(K, initial), vector(K, readout)
        if self.M.nrows() == 0 or self.M.nrows() != self.M.ncols() or len(self.v0) != self.M.nrows() or len(self.c) != len(self.v0):
            raise ValueError('positive square state dimension required')
        # Current proof exporter supports Q-polynomials with Laurent-q coefficients.
        for a in list(self.M.list()) + list(self.c) + list(self.v0):
            terms(a)
        if any(j for a in self.v0 for e,j,c in terms(a)):
            raise ValueError('initial values cannot depend on Q')

    @staticmethod
    def hypergeometric(ratio, initial=1):
        return State([[ratio]], [initial], [1])

    def add(self, other):
        return State(block_diagonal_matrix(self.M, other.M), list(self.v0)+list(other.v0), list(self.c)+list(other.c))

    def product(self, other):
        return State(self.M.tensor_product(other.M),
                     [a*b for a in self.v0 for b in other.v0],
                     [a*b for a in self.c for b in other.c])

    def shift(self, k=1):
        if not isinstance(k, int) or k < 0:
            raise ValueError('nonnegative shift required')
        row = self.c
        for _ in range(k):
            row = vector(K, [shifted(a,1) for a in row]) * self.M
        return State(self.M, self.v0, row)

    def weight(self, a):
        return State(self.M, self.v0, self.c*K(a))

    def prefix_sum(self):
        n = len(self.v0)
        M = matrix(K,n+1,n+1)
        for i in range(n):
            for j in range(n): M[i,j]=self.M[i,j]
        for j in range(n): M[n,j]=self.c[j]
        M[n,n]=1
        return State(M,list(self.v0)+[0],[0]*n+[1])

    def recurrence(self):
        rows, row = [], self.c
        for _ in range(len(self.v0)+1):
            rows.append(row)
            ker = matrix(K, rows).left_kernel()
            if ker.dimension():
                coeffs = list(ker.basis()[0]); last = coeffs[-1]
                assert last
                P, = clear_lists([x/last for x in coeffs])
                return P, rows
            row = vector(K,[shifted(a,1) for a in row]) * self.M
        raise ArithmeticError('state dependence not found')

    def values(self, count):
        v, out = self.v0, {}
        for N in range(count):
            evaluate = lambda x: K(x.numerator()(q,q**N))/K(x.denominator()(q,q**N))
            f = sum(evaluate(a)*b for a,b in zip(self.c,v))
            out[N] = laurent_value(f)
            v = matrix(K,self.M.nrows(),self.M.ncols(),[evaluate(x) for x in self.M.list()])*v
        return out


def terms(a):
    a=K(a); den=a.denominator().dict()
    if len(den)!=1:
        raise ValueError('export requires Laurent q, polynomial Q coefficients')
    (de,dj),dc=next(iter(den.items()))
    if dj:
        raise ValueError('export does not yet support Q denominators')
    return [(int(e-de),int(j),QQ(c/dc)) for (e,j),c in a.numerator().dict().items()]


def laurent_value(a):
    out={}
    for e,j,c in terms(a):
        if j or c.denominator()!=1:
            raise ValueError('current exact-value format requires integer Laurent values')
        if c: out[e]=int(c)
    return out


def lean_expr(a, N='N'):
    def power(e):
        return f'q ^ {e}' if e>=0 else f'q ^ ({e} : ℤ)'
    return ' + '.join(f'(({c.numerator()} : RatFunc ℚ) / {c.denominator()}) * ({power(e)}) * (q ^ {N}) ^ {j}' for e,j,c in terms(a)) or '0'


def lean_vector(v,N='N'):
    return '!['+', '.join(lean_expr(a,N) for a in v)+']'


def certify(state,G,namespace='ConstructedAnn'):
    """Return a report and a complete Lean source, or a failed residual report."""
    from reduce_window import operator
    G = operator(G)
    if not G:
        return dict(status='constructed_certificate',premise='none: zero annihilates every sequence',
                    pointwise=True,state_dimension=len(state.v0)),zero_source(namespace)
    P, rows = state.recurrence()
    cert = plan(P,G)
    # A germ may have a nonzero finite prefix. Go past BOTH end-coefficient
    # singularities, including a possible initial power of E in T.
    T = cert['T']
    lowest = min(b for b,j,e in T)
    def singular_bound(b):
        terms_ = [(j,e) for a,j,e in T if a == b]
        return (max(e for j,e in terms_)-min(e for j,e in terms_)+1
                if len({j for j,e in terms_})>1 else 0)
    safe_start = lowest + max(singular_bound(lowest),singular_bound(max(b for b,j,e in T)))
    start = max(cert['window_start'],safe_start)
    cert.update(valid_from=safe_start,window_start=start,
                required_indices=sorted({N+b for N in range(start,start+cert['window_length']) for b,j,e in G}))
    vals=state.values(max(cert['required_indices'],default=-1)+1)
    check=prepare_reduction(P,cert['T'],G,vals,cert['valid_from'],multiplier=cert['U'])
    if check['status']!='conditional_zero_tail':
        return check,None
    source=lean_reduction(P,cert['T'],G,vals,cert['valid_from'],namespace=namespace,multiplier=cert['U'])
    source='import JonesRec.Ore.StateSequence\n'+source
    n=len(state.v0); r=len(rows)-1
    rows_expr=lean_vector([0]*n)
    for i,row in reversed(list(enumerate(rows))):
        rows_expr=f'if i = {i} then {lean_vector(row)} else ({rows_expr})'
    M='!['+', '.join(lean_vector(row) for row in state.M.rows())+']'
    algebra='simp [rows, M, c, coefficient, P, Matrix.vecMul, dotProduct, Fin.sum_univ_succ, Finset.sum_range_succ, pow_succ] <;> (try field_simp [q_ne_zero]) <;> ring'
    idx=check['required_indices']
    if idx:
        values_proof='''  intro N hN
  simp only [Finset.mem_insert, Finset.mem_singleton] at hN
'''
        values_proof += ('  subst N\n' if len(idx)==1 else '  rcases hN with '+' | '.join('rfl' for _ in idx)+'\n')
        values_proof += '  all_goals norm_num [F, StateSequence.output, StateSequence.state, M, v0, c, values, Matrix.mulVec, dotProduct, Fin.sum_univ_succ] <;> field_simp [q_ne_zero] <;> ring\n'
    else:
        values_proof='  simp\n'
    # Tail annihilation alone does not imply membership in the pointwise
    # annihilator: singular recurrences may leave a nonzero finite prefix.
    from reduce_window import residual
    prefix_values = state.values(start + max(b for b,j,e in G))
    prefix_failures = [N for N in range(start) if residual(G, prefix_values, N)]
    pointwise = ''
    if not prefix_failures:
        prefix_proof = ''
        if start:
            prefix_proof = f'''
  by_cases h : {start} ≤ N
  · exact zero_tail F (fun n _ => source_recurrence n) source_values N h
  · have hN : N < {start} := by omega
    interval_cases N <;>
      norm_num [PolyAction.act, termAct, B, F, StateSequence.output,
        StateSequence.state, M, v0, c, coefficient, Matrix.mulVec,
        dotProduct, Fin.sum_univ_succ] <;>
      (try field_simp [q_ne_zero]) <;> ring
'''
        else:
            prefix_proof = '  exact zero_tail F (fun n _ => source_recurrence n) source_values N (by omega)\n'
        pointwise = '''
theorem certified_pointwise : ∀ N, act q B F N = 0 := by
  intro N
''' + prefix_proof + '''
#print axioms certified_pointwise
'''
    source+=f'''
namespace {namespace}
open JonesRec.Ore JonesRec.Ore.PolyAction Matrix
noncomputable def M (N : ℕ) : Matrix (Fin {n}) (Fin {n}) (RatFunc ℚ) := {M}
noncomputable def v0 : Fin {n} → RatFunc ℚ := {lean_vector(state.v0,'0')}
noncomputable def c (N : ℕ) : Fin {n} → RatFunc ℚ := {lean_vector(state.c)}
noncomputable def rows (i N : ℕ) : Fin {n} → RatFunc ℚ := {rows_expr}
noncomputable def F : ℕ → RatFunc ℚ := StateSequence.output M v0 c

theorem source_recurrence : ∀ N, act q P F N = 0 := by
  have h := StateSequence.recurrence M v0 c rows {r} (coefficient q P)
    (by intro N; simp [rows, c])
    (by
      intro i hi N
      interval_cases i <;> ext j <;> fin_cases j <;> {algebra})
    (by
      intro N
      ext j
      fin_cases j <;> {algebra})
  intro N
  rw [act_eq_sum q P {r} (by simp [P])]
  exact h N

theorem source_values : ∀ N ∈ ({{{', '.join(map(str,idx))}}} : Finset ℕ), F N = values N := by
{values_proof}
theorem certified : toOre q B • (F : Gm (RatFunc ℚ)) = 0 :=
  annihilates F (fun N _ => source_recurrence N) source_values
#print axioms source_recurrence
#print axioms certified
{pointwise}
end {namespace}
'''
    return dict(check, status='constructed_certificate',state_dimension=n,source_order=r,
                pointwise=not prefix_failures, prefix_nonzero_indices=prefix_failures,
                conclusion=('B F = 0 for every N' if not prefix_failures else
                            'B F = 0 for N >= window_start; nonzero prefix exists'),
                premise='none: source recurrence and exact values proved from the defined state system'),source


def from_json(spec):
    """Parse the constructive sequence DSL without evaluating input code.

    Scalar rows are [Q-degree, q-exponent, integer coefficient].
    """
    def scalar(rows):
        total=K(0)
        for j,e,c in rows:
            if any(not isinstance(a,int) for a in (j,e,c)) or j<0:
                raise ValueError('scalar rows require nonnegative Q degree and integer data')
            total+=c*K(q)**e*K(Q)**j
        return total
    kind=spec['type']
    if kind=='hypergeometric':
        return State.hypergeometric(scalar(spec['ratio']),scalar(spec.get('initial',[[0,0,1]])))
    if kind=='state':
        return State([[scalar(x) for x in row] for row in spec['transition']],
                     [scalar(x) for x in spec['initial']], [scalar(x) for x in spec['readout']])
    if kind in ('sum','product'):
        a,b=from_json(spec['left']),from_json(spec['right'])
        return a.add(b) if kind=='sum' else a.product(b)
    a=from_json(spec['sequence'])
    if kind=='shift': return a.shift(spec.get('amount',1))
    if kind=='weight': return a.weight(scalar(spec['factor']))
    if kind=='prefix_sum': return a.prefix_sum()
    raise ValueError('unsupported constructive sequence type: '+kind)


def main():
    import argparse,json,subprocess
    from pathlib import Path
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('input',type=Path)
    ap.add_argument('--lean',type=Path,required=True)
    ap.add_argument('--check-lean',action='store_true')
    ap.add_argument('--namespace',default='ConstructedAnn')
    args=ap.parse_args()
    data=json.loads(args.input.read_text())
    G={}
    for b,j,e,c in data['G']:
        if (b,j,e) in G: raise ValueError('duplicate operator monomial')
        G[b,j,e]=c
    result,source=certify(from_json(data['sequence']),G,args.namespace)
    result['kernel_checked']=False
    if source is not None:
        args.lean.parent.mkdir(parents=True,exist_ok=True)
        args.lean.write_text(source)
        if args.check_lean:
            proc=subprocess.run(['lake','env','lean',str(args.lean.resolve())],
                cwd=Path(__file__).resolve().parents[1]/'lean',capture_output=True,text=True)
            if proc.returncode or 'sorryAx' in proc.stdout+proc.stderr:
                raise RuntimeError(proc.stdout+proc.stderr)
            result['kernel_checked']=True
    print(json.dumps(result,indent=2))


if __name__=='__main__': main()

# Lean formalisation

What the Python test suite can check is finitely many colours; what this directory adds is the quantifier.
`skein/test_identities_exact.py` verifies the engine's arithmetic identities symbolically over `ℚ(A)` for colours 1
to 10, which makes each one a theorem for those colours. The statements here are proved for **every** colour, by
induction, with Mathlib as the ambient library.

* `JonesRec/QuantumInteger.lean`
  * `qint_mul_eq` — the balanced sum the engine uses really is `(A^(2n) - A^(-2n)) / (A^2 - A^(-2))`, for all `n`
    (a telescoping sum).
  * `qint_rec` — the three-term recursion `[n+2] = (A^2 + A^(-2)) [n+1] - [n]`, for all `n`.
  * `twist_mul_inv` — a crossing and its reverse are inverse, for **all** labels, so the framing factor is a unit.
  * `kink_eq_twist_inv` — the kink factor `(-1)^n A^(n(n+2))` that the stabilisation check measures is exactly the
    inverse twist in the trivial channel, for all `n`.

* `JonesRec/SixJ.lean`
  * `sixj_orthogonality`, `sixj_inverse` — the identity the engine's `σ₂` is built on, for **every** colour and every
    pair of labels: the recoupling matrix is inverted by its transpose weighted by the two families of norms.

All of them depend on nothing beyond Lean's three standard axioms; each file prints its own `#print axioms`.

* `JonesRec/KauffmanLins.lean`
  * `orth_Y`, `orth_E` — the two fusion bases are orthogonal, with the squared norms `θ(x,n,y) θ(y,n,z) / Δ y` and
    `θ(x,e,z) θ(n,n,e) / Δ e`, **derived** from the local moves rather than posited.
  * `sixj_inverse_of_moves` — the engine's identity from the bubble move, the theta net and the recoupling theorem.

* `JonesRec/JonesWenzl.lean` — **the Jones–Wenzl idempotents**, from the Temperley–Lieb relations alone, in any
  algebra where `e 1, …, e (N-1)` satisfy them (`TL`) — so in every model at once. `f` is Wenzl's recursion
  `f (n+1) = f n - (Δ (n-1) / Δ n) • f n e n f n`, and for every `n` whose loop values are nonzero:
  * `key` — `e n f n e n = (Δ n / Δ (n-1)) • f (n-1) e n`, the one real step of the induction;
  * `main` — `f n` is idempotent and every cap–cup `e i` (`1 ≤ i < n`) kills it from either side;
  * `f_comm`, `absorb` — `f n` commutes with the `e j` it does not touch and swallows every smaller `f m`;
  * `unique` — it is the only element of the form `1 + (ideal of the cap–cups)` that the cap–cups kill;
  * `A_mul_f` — the `n`-strand algebra acts on `f n` by scalars, the fact the bubble move rests on;
  * `trace_f` — for any Markov trace, the closure of `f n` is the loop value: `δ ^ n τ (f n) = Δ n`;
  * `Δ_eq_loop` — with `δ = -(A² + A⁻²)` those loop values are the engine's `loop A n = (-1)^n [n+1]`.

* `JonesRec/BlockedElimination.lean` — why `rref_mod`'s deferred trailing-block update is exact: the panel's
  transformation has the shape `1 + U E`, that shape is closed under products (`mulOfForm`, `ofForm_prod`), and
  `(1 + U E) X = X + U (E X)` (`blocked_update`). `ofForm_lift` connects the elementary operations, stated with a
  rank-one selector, to the panel's selector. And the code's own bookkeeping is a theorem: the record `Z` with the
  meaning *true block = stored block + Z·S* is preserved by the three rules `rref_mod` applies to it — `Z[r] *= s;
  Z[r, kk] += s − 1` for a scaling (`meaning_scale`), `Z[i] −= m·Z[r]; Z[i, kk] −= m` for an elimination
  (`meaning_add`), a simultaneous row permutation of the stored block and `Z` (`meaning_swap`) — and read off by the
  final `A += Z·S` (`meaning_flush`); `meaning_iff_form` says this is `blocked_update` seen from the data structure.

* `JonesRec/Engine/` — **the algorithm itself**, `skein/modjones.py`'s per-colour computation, as an executable
  specification with its optimisations proved.
  * `TraceWord.lean` — `traceWord_eq`, `traceWord_runs`: the engine's `trace_word` — runs of equal letters as
    powers, diagonal generators carried as vectors that scale rows or columns, and the trace read off the last
    factor as `Σ_ab R_ab M_ba` without forming the product — equals the trace of the plain product, for every word.
  * `SigmaPower.lean` — `sigma_pow`: `σ₂ = U diag(t·g) Uᵀ diag(D)` satisfies `σ₂ʳ = U diag(tʳ·g) Uᵀ diag(D)` for
    every `r ≥ 1`, given `Uᵀ diag(D) U diag(g) = 1` — one product per run, whatever its length.
  * `RowRecurrence.lean` — the 6j tables by the three-term row recurrence, `sixj_rows_fast` row for row:
    `cramerCoeff_eq` (with a nonsingular sample system Cramer's rule returns the true coefficients — uniqueness),
    `Da_eq` (the `Da == 0` guard is exactly the vanishing of the leading coefficient), `rec_colscale` (the column
    scaling the fast path applies afterwards leaves the recurrence unchanged), and `rowsRec_eq`: the table the
    construction produces — sample columns, propagation, verification column, fallbacks — equals the directly computed
    one, every row and every column, whichever branch each row took.
  * `Bridge.lean` — `sixj_inverse_matrix`, `sigma_pow_of_recoupling`: the hypothesis of `sigma_pow` is the 6j
    inverse relation of `SixJ.lean` in matrix form, so the power collapse holds for the generator built from any
    square recoupling.
  * `Algorithm.lean` — quantum integers, factorials, loop values, `θ`, `Tet`, the recoupling coefficients, twists,
    the 6j tables directly (`sixjDirect`) and by recurrence (`sixjRec`), the generators, the Markov closure and the
    normalisation to `J(N)/[N]`, as computable definitions over any field with a chosen `A`; `sixjRec_eq` (the
    recurrence table is the direct table under `Tridiag`); and an evaluation layer that carries every matrix as a
    materialised value (`Tbl`, `toTbl`/`ofTbl`, `sixjRecTbl`, `sigma2Tbl`, `wordTbl`, `closureEval`, `jonesEval`),
    each piece proved equal to the definition it evaluates. That layer exists because of two measured facts about
    Lean's compiler — a `let` before a `fun` is re-evaluated on every call, and a definition returning a function
    type is eta-expanded — which turned a lazily evaluated product of matrices into hours; as values it is seconds.
  * `Tridiagonal.lean` — **`Tridiag` proved** (layer 5 of the recoupling plan, from layer 4). `OrthPoly.three_term`:
    rows that are orthogonal with nonzero norms and are `φ · P_r(x)` with `deg P_r = r` satisfy a three-term
    recurrence with column-independent coefficients, by the orthogonal-polynomial argument over the finite set of
    columns (a vector orthogonal to every row is zero; `x · U[r]` pairs to zero with every row two or more away).
    `tridiag_of_facts` applies it to the engine's table, and `sixjRec_eq_of_facts` makes the recurrence-built table
    equal to the direct one from `SixJFacts` alone: (O) the inverse relation for `sixjDirect` with `normG`, `normD`,
    and (P) the q-Racah polynomial structure of the explicit formula in `casimirVec`. `skein/` has checked both
    exactly over `ℚ` at `A = 3/2`, for `n ≤ 5` and every total label (61 rows, 0 failures).
  * `Check.lean` — the `#eval`s, deliberately outside the library build so that `lake build` is proofs only: runs
    all of the above over `ZMod 65537` at `A = 2376`, and `skein/test_lean_engine.py` (the `lean` layer of
    `tests/run.py`) compares every printed value with the Python engine at the same point.

### What `Engine/` assumes, and what it proves

Tridiagonality — that the Casimir of strands (2, 3), diagonal on the `e`-basis with eigenvalue
`x(e) = A^{2e+2} + A^{-2e-2}`, is **tridiagonal** in the `c`-basis, the hypothesis `Tridiag` — is no longer assumed:
`Tridiagonal.lean` proves it from the layer-4 facts `SixJFacts` (orthogonality and polynomiality of the 6j table).
What follows describes `rowsRec_eq`, which is stated under `Tridiag`. The engine does not take this on faith at run time:
it verifies one further column of every row and falls back to the direct formula if that fails; `rowsRec_eq` says
that under the assumption the fallback never fires and the table is exact, and the verification therefore guards the
assumption and the arithmetic, not the algebra. Also assumed, as in `SixJ.lean`: the recoupling theorem and the
bubble and theta moves behind the inverse relation.

Proved: everything the engine does *with* those inputs — the Cramer solve and its uniqueness, the row propagation,
the column scaling, the power collapse, the trace bookkeeping, and that the evaluators are the definitions. The
Markov closure `Σ_j Δ_j tr ρ_j(word)`, the framing correction and the division by `[N]` are the **definition** of the
algorithm's output here; that this quantity is the coloured Jones polynomial is the Reshetikhin–Turaev theory the
Python test suite checks against Sage and the exact `ℚ(A)` engine, and is not rebuilt in Lean.

Nothing above depends on evaluation: the theorems are checked when the files elaborate. The evaluation in
`Check.lean` serves a different claim — that `skein/modjones.py` *is* this algorithm — which no theorem can reach,
since there is no Lean semantics of numpy. The definitions are written to mirror the Python line for line so that the
correspondence can be audited by reading, and the differential test checks the audit: the same numbers at the same
point of the same finite field, for every layer from `[n]` to `J(N)/[N]` on three braid words. That is evidence, not
proof, and it is as strong as "implements" gets without a verified compiler in the loop.

### What `SixJ.lean` assumes, and what it proves

Assumed, as published Kauffman–Lins theory and deliberately not rebuilt: the recoupling theorem (the two fusion trees
are bases of one space, related by the 6j matrix) and the bubble identity (each basis is orthogonal for the network
pairing, with squared norms `θ(x,n,y) θ(y,n,z) / Δ y` and `θ(x,e,z) θ(n,n,e) / Δ e`).  These are the hypotheses of the
`Recoupling` structure.

Proved: the inverse relation itself.  The content is that orthogonality plus a change of basis forces the matrix to be
inverted by its weighted transpose — which is exactly why the engine may use `w` and `D` as the inverse recoupling,
and it holds for all colours, not only the ten the Python suite reaches.

`KauffmanLins.lean` then pushes the first assumption down a level.  Instead of positing that the bases are orthogonal
with those particular norms, it assumes only the two local moves of the calculus — the bubble move (gluing two
`(a,b;c)` and `(a,b;c')` vertices gives zero unless `c = c'`, and then `θ a b c / Δ c` times the identity edge) and
the theta net (closing a glued pair evaluates to `θ a b c`) — and *computes* the norms from them.  So the only things
taken on published authority are the two local moves and the recoupling theorem; the shape `θ θ / Δ` that the engine
divides by is a consequence, not an input.

The Jones–Wenzl idempotents themselves are now formalised (`JonesWenzl.lean`): idempotence, annihilation by every
cap–cup, absorption, uniqueness, the scalar action of the `n`-strand algebra on `f n`, and the closure `Δ n`, which is
the engine's `loop`. What is still not formalised is the next layer: trivalent vertices built from those idempotents,
and the local moves proved from them. The bubble move is the scalar action (`A_mul_f`) applied to a morphism
between different numbers of strands, and the theta net is a trace of three idempotents. Both need morphisms between
different strand counts, meaning a model of the Temperley–Lieb category, which this repository does not have yet.

## Building

Mathlib is not vendored in git, but it is on disk: `.lake/packages` is JonesRec's own copy of the packages pinned in
`lake-manifest.json` (Mathlib `v4.32.2`, Lean `v4.32.2`), made as an APFS clone of an already-built checkout — instant
and costing no space until a file diverges. It used to be a symlink into another project's `.lake/packages`; that
shared one `lake` lock between two projects, so a build in either could hang the other's `lake` without ever
spawning `lean`. Each project now has its own.

    cd lean && lake build                       # everything, including the engine specification's #eval block

On a machine without a built checkout to clone, `lake exe cache get` fetches Mathlib's prebuilt oleans for the
pinned revision.

## Directive

Mathlib constructs are preferred over bespoke ones, and published mathematics may be assumed rather than rebuilt: the
Kauffman–Lins recoupling theory is taken as given, and what is formalised is the arithmetic this implementation rests
on, where the induction is the whole content.

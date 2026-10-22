# Informal correctness proof of the minimality certification algorithm

Source review: 2026-10-21. The active implementation is the `minimality/`
package, together with the independent modular witness checker
`aj/mincert_check.py`. The obsolete `aj/certify_minimal.py` has been removed;
the modular generator uses the current `minimality.numeric` arithmetic.

## Statement and scope

Write

\[
 F=\mathbb Q(q,Q),\qquad \sigma(a(q,Q))=a(q,qQ),\qquad
 \mathcal R=F[E;\sigma].
\]

Thus \(Ef(n)=f(n+1)\), \(Qf(n)=q^nf(n)\), and \(EQ=qQE\).
The algorithm takes an arbitrary operator–sequence pair over the stated
coefficient domain. The knot input adapter is one instance, supplying
\(f(n)=J_K(n+1)\); its knot interpretation is not used by the minimality proof.
Older modular certificate documentation uses `x` for our \(Q\), and some
stored-operator notation uses `Q` for our \(E\); this is only a notation conversion.

Assume that the supplied nonzero operator \(P\) annihilates the intended
sequence from the supplied certified starting index, and that the independent
sequence anchors are correct. An annihilation result already established by
the preceding certifier can supply this premise. An explicitly assumed
annihilation input instead gives a conditional minimality result, as enforced
by `inputs.conditional_result`.

**Claim.** Subject to the stated complete factor-search algorithms, a successful
minimality result certifies that the returned `final_operator` annihilates the
sequence germ and has least possible \(E\)-order among its nonzero annihilators
in \(\mathcal R\). If a proper annihilating factor was found, this statement is
about the returned factor, not the original input operator. Equality of germs
means equality from some finite index onward; singular initial indices are
not silently included in the conclusion.

This is a mathematical source-correspondence argument, with the same scope as
the diagram producer review. Exact field and polynomial operations denote their
usual mathematical operations. It does not formalize the execution semantics
of Python, Sage, Mathematica, the file system, or the operating system.
Unsupported searches may return `open`; success on every input is unnecessary
for soundness. The termination distinction at the end is material.

## Operations being certified

| Source | Mathematical operation |
| --- | --- |
| `algebra.sigma`, `product`, `divide`, `verify_product` | Ore automorphism, multiplication, right Euclidean division, coefficientwise identity checking |
| `algebra.ordinary` | Remove an initial power of the invertible shift on sequence germs, then normalize by a nonzero coefficient |
| `sequence.regular_from`, `Sequence` | Find a nonsingular tail, evaluate the known recurrence, decide a factor's residual on that tail |
| `algebra.classical` | Normalize at \(q=1\), then use degree-preserving specialization to restrict factor orders |
| `factors.direct_class`, `adjoint_class` | Resolve complete rational families of first-order factors and their adjoint counterparts |
| `algebra.verify_universal`, `factors.cyclic_lift` | Certify the exterior-power observation and recover/check a decomposable invariant subspace |
| `numeric.run` | Exclude factors after an order-preserving rational specialization \(q=g\) |
| `aj/mincert_check.py` | Independently check finite modular order-exclusion witnesses |
| `pipeline.run` | Reduce to a smaller annihilator or require exclusion of every remaining proper order |

## 1. Why excluding right factors proves minimality

The annihilators of a sequence germ form a left ideal of \(\mathcal R\).
Right Euclidean division is available because \(F\) is a field and \(\sigma\)
is an automorphism. Choose a monic annihilator \(G\) of least order. Dividing
any annihilator \(P\) gives \(P=TG+R\), with \(\operatorname{ord}R<
\operatorname{ord}G\). Applying this identity to the sequence shows \(Rf=0\),
so minimality forces \(R=0\). Hence \(G\) right-divides \(P\).

A nonzero order-zero coefficient is invertible on a sufficiently late tail.
It cannot kill a nonzero germ. Therefore a nonzero germ and exclusion of all
proper positive orders prove that \(P\) itself is minimal. This is the final
contradiction used by the checker; irreducibility of \(P\) is sufficient but
is not required.

`product` uses \(E^ia=\sigma^i(a)E^i\). In `divide`, subtraction of the
appropriate shifted multiple cancels the leading coefficient and strictly
lowers the remainder degree. These are right-factor tests in precisely the
orientation required above. Normalization by a nonzero scalar preserves
annihilation. Removing a left power of \(E\) preserves annihilation of germs.

## 2. Why the finite sequence tests suffice

Suppose an exact division gives \(P=TB\), and set \(h=Bf\). The known
annihilation theorem gives \(Th=0\). This is an independently justified
recurrence for the residual, not a recurrence inferred from a zero sample.

Choose a tail on which all relevant coefficients are defined and both endpoint
coefficients of \(T\) are nonzero. If \(d=\operatorname{ord}T\), then \(d\)
consecutive zero values of \(h\) imply a zero tail by forward recurrence.
Conversely, any nonzero value in that window precludes an eventual zero tail:
the trailing coefficient lets an eventual zero tail propagate backwards to
the window. For \(d=0\), the invertible scalar \(T\) already forces \(h=0\).
This proves the decision performed by `Sequence.test`.

`regular_from` supplies a finite bound rather than guessing one. A polynomial
coefficient evaluated at \(Q=q^n\) is a sum of terms \(c_{e,j}q^{e+jn}\).
For \(n\) greater than the spread of the finitely many \(e\)'s, terms with
different \(j\)'s cannot have equal exponents. After canonical collection,
terms with the same \(j\) cannot cancel the entire polynomial either.
The code checks every earlier possible collision exactly, for numerator and
denominator. The specialized implementation instead checks exact polynomial
roots of the form \(g^n\). Both establish the nonsingular tail used above.

The same backwards argument justifies `Sequence.nonzero`: a nonzero value on
the regular tail proves that the germ is nonzero. Values beyond the supplied
anchors are obtained only using the already known annihilator.

## 3. The classical order filter

Normalize the coefficients of \(P\) by their common \((q-1)\)-valuation.
When both endpoint coefficients attain that minimum, the Newton polygon is
horizontal. Factorization respects Newton polygons, so both factors are
horizontal too; their reductions at \(q=1\) retain their orders.
Consequently, the order of a right factor must be a subset sum, with
multiplicity, of the positive \(E\)-degrees of the irreducible classical
factors. `classical` computes exactly this finite set. When the endpoint
condition fails, it conservatively retains every proper order.

In particular, a full-degree irreducible classical specialization proves
generic irreducibility. These are the standard Newton-polygon and
specialization results in Garoufalidis–Koutschan, Lemma 4.2 and Proposition
4.3 ([paper](https://arxiv.org/html/1211.6020)). The paper's \(L,M\) are our
\(E,Q\).

## 4. First-order families and adjoints

A complete hypergeometric search returns classes
\(h\,\mathrm{span}_{\mathbb Q(q)}(b_1,\ldots,b_s)\), where
\(\sigma(h)/h=a\) and the \(b_i\) are rational functions. A nonzero
\(b=\sum c_ib_i\) gives the first-order operator
\(E-a\sigma(b)/b\). Rational coboundary testing merges equivalent classes;
linear independence is over the constant field \(\mathbb Q(q)\), not over
\(F\).

For a direct class, the least common left multiple of the basis operators
annihilates the whole class. If this multiple does not annihilate \(f\), no
member of the class can be \(f\). If it does, independent basis solutions
and a regular initial window recover the constant coordinates of \(f\).
The resulting first-order candidate is again checked by exact division and
the residual test. This covers the entire parameter family.

The adjoint construction converts first-order factors into order-\(r-1\)
right factors of \(P\). The code verifies the resulting product
\(P=(1-a_iE)B_i\) exactly. Multiplying \(B_if\) by its rational basis factor
makes all these residuals satisfy the same first-order recurrence. Thus one
regular row gives the constant linear conditions on a combination that kills
\(f\). A nonzero solution gives a smaller annihilator, checked again exactly;
absence of such a solution excludes the whole family.

There is also a structural shortcut. If \(P=XB\), \(\operatorname{ord}X=1\),
and \(Bf\ne0\), any order-\(m\) annihilating right factor \(G\) of \(P\)
has \(\operatorname{ord}\operatorname{gcrd}(B,G)=m-1\): the image of
\(B\) on the \(m\)-dimensional solution space of \(G\) has dimension at
most one, and is nonzero because it contains \(Bf\). Structural exclusion
of that factor of \(B\) therefore excludes \(G\). Merely excluding a
first-order factor that kills this particular sequence would not suffice.
The code explicitly distinguishes these two statements.

## 5. Middle orders and universal exterior observations

An order-\(k\) right factor supplies an invariant \(k\)-dimensional solution
space. Its top exterior power is an invariant line, hence a first-order
factor of the corresponding exterior equation. This is the standard
exterior-power criterion (Garoufalidis–Koutschan, Theorem 4.8 in the same
[paper](https://arxiv.org/html/1211.6020)).

The code computes universal solution rows from independent initial symbols
and forms every \(k\)-minor. Modular sampling and CRT only propose a scalar
operator \(W\). `verify_universal` then checks the identity over \(F\) in
**every minor coordinate**. Thus \(W\) annihilates every required exterior
observation; it need not be the minimal such operator. Accidental identities
on a sampled solution cannot pass this check.

For a cyclic observation, its observation matrix is invertible. A proposed
scalar first-order ratio therefore determines a unique exterior vector.
`cyclic_lift` checks its semilinear invariance and all Plücker coordinates,
then extracts a factor and checks exact right division. These checks decide
whether the candidate comes from a genuine invariant \(k\)-plane. Cyclicity
ensures that a genuine plane cannot be invisible to the observation.
Noncyclic cases and unresolved parameter families return `open`.
Complementary orders can be treated through the adjoint, with exact product
verification when translating back. Any recovered factor is tested on \(f\)
before becoming a reduction or a sequence-specific exclusion.

## 6. Rational specialization and modular witnesses

At \(q=g\), normalize by the minimum \((q-g)\)-valuation. If the endpoint
valuations equal that minimum, the valuation/Gauss argument preserves the
orders of a hypothetical factorization. A generic annihilating factor can
therefore be specialized, after normalization, to an annihilating factor of
the same order for the specialized sequence. Here the sequence values must
be regular at \(q=g\); the intended Laurent-polynomial Jones values satisfy
this for the nonzero \(g\)'s used by the checker. The checker separately proves
that this specialized sequence is a nonzero germ. Excluding all such factors
then proves generic minimality. A factor found only at \(q=g\) does **not**
prove a generic factor exists; `numeric.run` does not use it as a generic
reduction.

The independent modular checker supplies three finite exclusion routes:

* **Curvature:** recompute the scaled companion product over a complete
  finite-field \(g\)-orbit and its characteristic polynomial. A surviving
  order-\(k\) factor would give a degree-\(k\) invariant quotient, whose
  characteristic polynomial divides this polynomial. Absence of the
  corresponding factor-degree subset sum excludes it.
* **Degree squeeze:** independently compute the characteristic-zero local
  degree bound and prove the modular factor is unique. Exact division checks
  that factor. If its reduced numerator degree exceeds the bound, a lift is
  impossible. The final inequality is exact; printed floating-point bounds
  are not used as proof.
* **Bounded exterior systems:** regenerate all local classes and their pole
  and degree bounds. For every class, a recomputed full-rank modular system
  excludes a characteristic-zero solution. A specially resolved residual
  class is allowed only with the checked nonzero-residual argument.

These routes use the valuation, local-bound, and exterior-system results
specified in `aj/MINCERT_FORMAT.md` and represented in the repository's
`Ore`, `DCurv`, and `Sys` Lean developments. The checker must cover **every**
admissible order and, for the system route, every regenerated class. A partial
order check, a stored status string, or a matching hash is not that conclusion.
Hashes bind operands; the arithmetic and completeness checks prove exclusion.

## 7. Composition and termination

Maintain the invariant: the current ordinary operator annihilates the same
nonzero sequence germ, and its cached values agree with the independent
anchors and the known recurrence. Every accepted reduction preserves this
invariant by the exact residual argument and strictly lowers the order.
There can therefore be only finitely many reductions. At a successful final
stage, each proper order is either excluded by the classical filter or by
one of the exhaustive checks above. Section 1 now proves minimality.

Negative first-order searches rely on the advertised **complete** search:
the generic backend uses full qHyper mode, and the rational specialization
uses the pinned patched `ore_algebra` backend. Exact division validates a
returned candidate but does not, by itself, validate the completeness of an
empty list. Backend completeness is the explicitly adopted algorithmic
input; a version hash or regression test is not a proof of it. Partial,
failed, or unresolved searches do not justify exclusions.

Checking a supplied finite witness consists of finite polynomial arithmetic,
factorization, finite-dimensional linear algebra, and bounded enumeration.
Under the usual terminating exact algorithms for these primitives, it
terminates. Recurrence evaluation and the singularity-bound checks terminate
for every finite requested index. Reductions are bounded by the input order.

**The current adaptive discovery procedure has a narrower termination
statement.** `casoratian.build` increases reconstruction support and extends
prime searches; its default `max_degree=None` has no global bound. Even a
support bound alone does not bound all inner prime attempts. This review does
not establish total termination of that search or universal certificate
discovery. A supplied, exactly verified universal operator avoids that search.
This distinction leaves accepted-result soundness intact, but a claim that
the entire default search always finishes would require additional work.

## Review outcome

The principal successful branches implement the proof above, including the
necessary residual recurrence, structural factor distinction, complete-family
handling, and exact verification after modular reconstruction. This review
does not add a new assumption that the output is minimal: minimality follows
from the checked exclusions and the input annihilation theorem. Its remaining
external scope is exact-arithmetic execution and the complete solver/local
theorem inputs identified above. Universal discovery termination is not
claimed.

Validation during this review: `sage -python -m unittest
minimality.test_minimality -v` ran 25 tests, with 24 passing. The remaining
test, `test_longitude_inverse_uses_each_column_once`, expects six calls to
`semilinear_apply`. The current longitude implementation instead calls
`inverse_identity_column`. A separate exact replay confirmed six calls to
that helper and equality with the stored forward-action matrix. Thus the
failure is a stale helper-call assertion in an upstream longitude test, not
a failure of the minimality arithmetic tests. The test was left unchanged
by this proof review. Regression tests supplement this source review; they
do not replace the general arguments above or establish solver completeness.

The accepted-certificate algorithm is formalized in
`lean/JonesRec/Ore/Minimization.lean`. Its `accepted_minimal` theorem composes
every checked reduction and final order exclusion; `calls_le` proves the
order-based bound on certificate decisions. The full cyclic-observation
composition is in `lean/JonesRec/Ore/MinimizationCyclic.lean`, ending in
`OrderCheck.cyclic`. These reuse existing proofs of the
Garoufalidis–Koutschan ingredients rather than adding new axioms.
See `lean/MINIMIZATION_CERTIFIER.md` for the theorem map and the exact
distinction between certificate consumption and external discovery.

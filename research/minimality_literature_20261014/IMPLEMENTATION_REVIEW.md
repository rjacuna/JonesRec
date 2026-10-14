# Independent mathematical review of the implementation

Reviewed 14 October 2026 by a separately delegated mathematical reviewer. This review examined the implementation rather than relying on the author's conclusions. The reviewer changed no implementation files. The author corrected the identified shortcut while the review was in progress; the final hashes below identify the corrected sources.

## Verdict and scope

The corrected implementation's mathematical acceptance conditions are sound over the stated coefficient field, subject to the explicitly trusted completeness of Mathematica qHyper. The review found one concrete false-positive in the original cofactor shortcut. That shortcut has been corrected, and its targeted regression passed under an independently executed Sage test.

The review covers Ore arithmetic, adjoint translation, specialization restrictions, sequence residual arguments, complete first-order class treatment, cyclic exterior lifting, and modular Casoratian discovery versus exact certification. It does not certify the Mathematica package's internal algorithm or independently replay the five knot annihilation receipts. It does not claim that a knot minimality computation has completed.

Use throughout

\[
Ef(n)=f(n+1),\qquad Qf(n)=q^nf(n),\qquad EQ=qQE.
\]

The coefficient field is \(F=\mathbb Q(q,Q)\), with \(q\) transcendental and \(\sigma(Q)=qQ\). The constant field is \(\mathbb Q(q)\). The implementation strips any initial shift valuation before using ordinary-operator arguments; nonzero trailing coefficients are checked by the sequence and Casoratian routines.

## Identified false-positive and correction

The original `pipeline.py` shortcut inferred absence of order-two annihilators from a sequence-specific exclusion of order-one annihilators. This is invalid. If

\[
P=X B,\qquad \operatorname{ord}(X)=1,\qquad Bf\ne0
\]

on germs, an order-\(m\) annihilating right factor of \(P\) forces an order-\((m-1)\) right factor of \(B\). That induced factor need not annihilate \(f\). Consequently, excluding order-one annihilators of \(f\) does not exclude order-one factors of \(B\).

A counterexample is

\[
P=(E-1)(E-2)(E-3),\qquad f(n)=1+2^n.
\]

The sequence has a minimal order-two annihilator. Direct first-order class tests exclude every order-one annihilator of this sequence. A preliminary adjoint search can nevertheless select \(X=E-1\) or \(X=E-2\), whose right cofactor has a nonzero residual and has first-order factors. The original shortcut could then exclude order two and incorrectly label the order-three input minimal.

The corrected `pipeline.py:57` uses `no_first_order_right_factor`. At `pipeline.py:75`, that flag requires a complete direct qHyper search returning no classes. This establishes structural absence of every first-order right factor of \(P\). Since a right factor of \(B\) also right-divides \(P\), structural absence is sufficient for the cofactor shortcut. The distinction from the sequence-specific `excluded` flag is now explicit.

The regression at `test_minimality.py:91` uses

\[
P=(E-2)(E-3)(E-5),\qquad f(n)=2^n+3^n.
\]

It supplies complete exact first-order classes through a test worker. The pipeline must reduce to an order-two minimal operator while recording that sequence-specific order-one exclusion does not establish structural absence.

Independent regression command and result:

```text
sage -python -m unittest minimality.test_minimality.AlgebraTests.test_cofactor_shortcut_is_structural minimality.test_minimality.AlgebraTests.test_crt_unlucky_first_prime -v
Ran 2 tests in 0.836s
OK
```

This regression uses a test worker, not a fresh Mathematica qHyper execution.

## Components checked as mathematically sound

### Adjoint translation and complementary factors

`algebra.py:98` implements `dual_right_factor` correctly. If

\[
E^rP^*=H B_{\mathrm{dual}},\qquad s=\operatorname{ord}(B_{\mathrm{dual}}),
\]

then

\[
P=(B_{\mathrm{dual}}^*E^s)(E^{-s}H^*E^r).
\]

The coefficient shifts `j-s` and `j-r` agree with these Laurent products. The translated factorization is checked by exact Ore multiplication before the original right factor is returned. Likewise, the first-order left-factor translation is checked against the original operator rather than inferred from coefficient reversal.

### Specialization and the cofactor theorem

The common \(q-1\) valuation is removed before specialization. Equality of the endpoint valuations with the minimum establishes the required horizontal Newton polygon. The retained subset sums include multiplicity. Failure of the endpoint condition conservatively retains all proper orders.

The classical-cofactor shortcut is valid: a nonzero residual and structural absence of order \(m-1\) factors of the cofactor exclude order-\(m\) annihilating factors of the input. The corrected first-order shortcut uses structural absence as described above.

### First-order families and residuals

`factors.py` computes independence over \(\mathbb Q(q)\), rather than over \(\mathbb Q(q,Q)\). Direct classes are tested using their exact least common left multiple; a nonzero residual excludes every member of that class. An accepted reduction is separately tested against the sequence.

For adjoint families, weighted cofactor residuals share one first-order equation. Their regular initial residual row therefore decides all constant linear combinations through a kernel over \(\mathbb Q(q)\). The resulting family member is verified by exact multiplication and a further certified residual window.

The rational coboundary routine's monic polynomial orbit comparison, telescoping valuations, and final integral power of \(q\) condition are correct for this field. Equivalent classes are merged before family treatment.

`sequence.py` checks a residual window of the exact quotient recurrence after both endpoints and coefficient poles are regular. A zero window propagates forward; a nonzero value cannot become an eventual zero tail when the trailing endpoint is regular. These are germ claims, which is the correct scope.

### Cyclic exterior lifting

`factors.py:86` treats invertibility of the universal observation matrix as an exact precondition. In the cyclic case, a scalar ratio \(a\) has a unique normalized rational lift, and the implementation checks

\[
C_kv=a\sigma(v),\qquad v_{\{0,\ldots,k-1\}}=1.
\]

It reconstructs the first Plücker chart, compares all its minors with \(v\), extracts the scalar factor from the next coordinate, and verifies exact right division. Thus failure of invariance or decomposability is an exact exclusion in this cyclic setting.

A noncyclic observation remains open. A class with more than one independent rational basis member also remains open in the general exterior stage. Neither an unsuccessful finite ansatz nor a representative-only search is treated as a complete negative result.

### Casoratian discovery and certification

The modular routine propagates universal solution rows and computes every required minor coordinate. Interpolation and CRT discover a candidate; their rank profiles and samples are not treated as proof.

At `casoratian.py:164`, acceptance requires `verify_universal`, which checks the rational-function identity on every required coordinate. Consequently, bad primes, exceptional rank drops, and underdetermined interpolation can impair discovery or termination but cannot by themselves produce an accepted false certificate. A nonminimal universal annihilator is sufficient for factor exclusion. The final implementation also replaces an unlucky initial CRT profile when a later sample has greater rank or the same rank with an earlier denominator normalization pivot; the old CRT table is discarded on replacement. This does not weaken exact acceptance.

The independently executed unlucky-prime regression uses roots \(2,3,4,536870909+6\). At the initial prime \(536870909\), two distinct exterior product eigenvalues collide because \(2\cdot6=3\cdot4\), lowering the exterior observation rank. The regression checks that the generic reconstructed operator has order six, excludes the initial prime from the final CRT table, and satisfies the exact universal identity. This corrected regression passed alongside the cofactor regression. An earlier draft of the regression collided original roots instead, which can preserve rank through Jordan terms; that incorrect test assumption was identified during review and corrected without changing the acceptance mathematics.

These conclusions are consistent with the specialization and exterior-factor arguments in [Garoufalidis–Koutschan, Sections 4 and 7](https://arxiv.org/html/1211.6020). The implementation's universal identity is essential; a fit to one determinant sequence would not supply the same guarantee.

## Remaining obligations and limitations

- Negative qHyper results retain the documented trust boundary: a complete exact recorded package run is trusted. Checking returned positive factors alone does not independently establish completeness of an empty result.
- The pipeline now explicitly honors `annihilation.valid_from`, adds the stripped shift valuation, and combines the result with exact regularity bounds. Existing full-longitude replays explicitly return `valid_from=0`. The remaining input obligation is to bind the proof and independent anchors to the same sequence and to supply an honest certified starting index; omission defaults to zero. The previously identified wider validity-range limitation is thus addressed for callers supplying that metadata.
- Noncyclic exterior observations and multi-parameter exterior classes require a complete rational difference-system solver before those cases can be settled. They currently remain open conservatively.
- Adaptive interpolation has no certified complexity or termination bound. Exact acceptance remains sound; this is a performance/completion limitation.
- This review independently ran the targeted shortcut and corrected unlucky-prime regressions, not the complete test suite or the five knot certificate replays.

## Additional review: early A/B shape pruning

The subsequent worker change adds `MinimalityABAllowed` before construction of qHyper's polynomial system. Its pruning rule is sound for the current rational coefficient field, provided the allowed classical roots come from the recorded horizontal endpoint specialization.

Write qHyper's candidate ratio as

\[
a=Z(q)H\frac{\sigma(R)}R,\qquad H=A/B,
\]

where \(Z\) is independent of \(Q\). Normalize the \(q-1\) valuation of \(H\):

\[
H=(q-1)^vH_0,\qquad H_0(1,Q)=b_0(Q)\ne0.
\]

Likewise write \(R=(q-1)^wR_0\) with nonzero residue. Because \(\sigma\) fixes \(q\), sends \(Q\) to \(qQ\), and induces the identity at \(q=1\),

\[
\left.\frac{\sigma(R)}R\right|_{q=1}=1.
\]

For a genuine right factor, horizontality forces \(a\) to have valuation zero and finite nonzero residue equal to some allowed classical linear root \(L(Q)\). Hence \(Z(q)(q-1)^v\) has finite nonzero constant residue \(c\), and

\[
L(Q)=c\,b_0(Q).
\]

Therefore a pair can be discarded whenever \(\partial_Q(L/b_0)\) is proved nonzero for every allowed \(L\). A zero or undecided derivative merely retains the pair; it does not assert that a factor exists. The argument concerns generic rational functions in \(Q\), not substitution \(Q=q^n\) followed by \(q=1\).

The implemented hook faithfully follows this necessary condition:

- It runs after the candidate \(A,B\) are formed and before `polyeq` is constructed. The inspected vendor algorithm's \(Z\) is independent of \(Q\).
- An absent allowed-root restriction (`allowed===Null`) retains every pair.
- Numerator and denominator are canceled, checked for polynomial dependence on \(q,Q\), and stripped independently of their \(q-1\) factors. This correctly obtains the valuation-normalized shape even when a raw limit is zero or infinite.
- `MinimalityNonzeroRational` only certifies nonzero when the canceled derivative numerator is a polynomial in \(Q\) with exact integer/rational coefficients and at least one nonzero coefficient. Expressions outside that check remain undecided and are retained. A nonzero numerator proves the rational derivative nonzero; denominator normalization does not have to be reconstructed to certify this implication.
- Rejection requires every allowed root to pass that exact nonzero check. Empty allowed roots legitimately exclude all rational first-order factors under the horizontal hypotheses.

For example, \(H=(q-1)Q^3\) may be valid with \(Z=-(q-1)^{-1}\); the normalized shape is \(Q^3\), so the hook must retain it when \(L=-Q^3\). In contrast, \(H=Q^2\) is incompatible with \(L=Q^3\), since \(\partial_Q(L/H)=1\).

The field restriction is essential: classical linear roots over \(\mathbb Q(Q)\) suffice for excluding factors over \(\mathbb Q(q,Q)\). Any stronger claim over enlarged constants needs a complete root list over those constants. Algebraic cases outside the hook's exact normalization/nonzero checks must remain candidates. No new mathematical false-positive was found in the implemented hook. This additional review inspected the source; it did not independently execute Mathematica pruning tests.

The final worker also uses `Quadratics=False` only in positive-search mode `one`, which requests one solution and returns `partial` rather than `complete`. Every completeness search still requests `Solutions=All` with `Quadratics=True`. Vendor warnings continue to force `open`, and positive factors/classes are checked by exact Ore division before use. Restricting the preliminary positive search can miss useful factors and affect performance, but cannot justify a negative claim. It is conservative: the cofactor route needs only one verified factor with a certified nonzero residual, and an actual reduction is independently checked. This source change was reviewed statically, without a fresh Mathematica execution.

## Reviewed source hashes

SHA-256 hashes of the corrected source snapshot inspected by this review:

| File | SHA-256 |
|---|---|
| `minimality/algebra.py` | `bd67268f230df24ec8c6b78afded25f09d345661efb84023f3ac3519e4ba1025` |
| `minimality/factors.py` | `9bafde52d60ffe6044a894f435f081f667e90b2c236293bf10f375b1234e7d12` |
| `minimality/pipeline.py` | `b7c5529912e4f59f0262c360a9e8227c01312ccae19e1943fa9f8c017ef363ce` |
| `minimality/casoratian.py` | `70a50a53f6e3554e07a1e79b6ca4ef8baef8b66b9fd789e0c39dcfcde0c92c77` |
| `minimality/sequence.py` | `e73ac48e450e825c70739b819ae147d5fc9ab884b2aec906f80da1fcf402f366` |
| `minimality/qhyper.py` | `ce11a3757cb39ef6d5de00bb412fec690f1e2d0a303d850329cbdcb880579389` |
| `minimality/qhyper_worker.wl` | `b1438229e3eaa43317973d12979cad681100d0cf7b3d500c850833566629aed4` |
| `minimality/test_minimality.py` | `eae0139d5a05ea67c195a70210f94fd111e55729ee1fac9ee02a2cc7b7846678` |
| `minimality/inputs.py` | `bb7f8ff050db7f4d8b72722edcc39b4b4568bd762192b2366e001ddee086e63e` |

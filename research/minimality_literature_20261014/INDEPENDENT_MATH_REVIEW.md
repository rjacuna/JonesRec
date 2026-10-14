# Independent mathematical review of the implementation plan

Review date: 14 October 2026. An independently delegated mathematics reviewer audited the plan, related Lean theorem contracts, and the Garoufalidis–Koutschan arguments. The reviewer did not edit the plan. This record preserves the findings; it does not claim that the corrections have been applied.

Reviewed file: `IMPLEMENTATION_PLAN.md`.

Reviewed SHA256: `a054feffa8419716a6f9c6703dbe1b574c8daee34b841de05a0960abfbd1c161`.

Line references below refer to this version. The reviewer checked the deduction from the saved classical factor-degree schedule, but did not independently rerun its Sage factorizations or the annihilation certificates.

## Verdict

The exclusion method is mathematically sound over the rational-function field in q and Q, with q transcendental and nonzero leading and trailing coefficients. The reviewer found no incorrect adjoint orientation, classical specialization implication, universal Casoratian identity, or CRT certification argument. Three explicit additions are needed before implementation: a generic trailing-coefficient hypothesis, a complete lifting algorithm for surviving scalar classes, and sequence tests for direct first-order right factors.

## Findings

### P1 Require a nonzero trailing coefficient

Plan lines 9–20, 44–46, and 66; `Ore/ExtPow.lean`, especially `exists_rightFactor_of_leftFactor`.

The nonzero fundamental Casoratian argument and the cofactor theorem need the input trailing coefficient p_0 to be nonzero. Then every right factor also has nonzero trailing coefficient. The five starting operators satisfy this condition, but the generic fallback does not explicitly impose it.

For example, P=E^2-E annihilates the constant sequence, but its germ solution space has dimension one rather than formal order two. Its two-fold Casoratian is therefore zero. Formal order is not the dimension of the germ solution space without the trailing-coefficient condition.

Add to the input contract:

> Work over the rational-function field in q and Q, with q transcendental, and require p_0 p_r nonzero. If the lowest nonzero shift exponent is v>0, replace P by E^{-v}P. This preserves annihilation on germs; record the corresponding adjustment to a pointwise starting index and annihilation certificate.

Explicitly, the normalized operator is

\[
 E^{-v}P=\sum_{i\ge v}p_i(q,q^{-v}Q)E^{i-v}.
\]

Distinguish p_0 being nonzero as a rational function from the stronger specialization condition p_0(1,Q) being nonzero.

### P2 Specify complete lifting of surviving qHyper classes

Plan lines 115–123.

Recovering rational exterior vectors is a substantive algorithmic obligation. A scalar first-order factor does not automatically supply a complete set of lifts. Testing one vector or failing a heuristic lifting attempt cannot exclude a class.

Let the companion system be sigma(y)=A y and write C_k for its k-th exterior matrix. For every qHyper ratio a, a genuine order-k right factor produces a rational decomposable vector v satisfying

\[
 C_k v=a\,\sigma(v),\qquad
 v_{\{0,\ldots,k-1\}}=1.
\]

The normalized coordinate corresponds to the consecutive Casoratian. Here sigma shifts coefficient functions by Q to qQ.

Replace the first two resolution steps with:

> For every member of every qHyper ratio family a, compute all rational solutions of C_k v=a sigma(v), normalized so the consecutive Casoratian coordinate is one. Impose the Plücker relations on the complete solution space, reconstruct all surviving right factors, and verify exact Ore division. An incomplete rational-solution search leaves the class open.

This is a completeness gap rather than an existing unsound acceptance rule: the plan already leaves unresolved classes open.

### P2 Explicitly test direct first-order right factors

Plan lines 52–58.

Stage two explicitly tests the right cofactors obtained from left factors, but does not explicitly prescribe the sequence test for first-order right factors obtained directly from P. These tests are needed to settle order one when such factors exist.

Add:

> For every first-order right-factor family of P, determine completely whether any member annihilates the actual sequence using certified residual machinery. Rejection must establish a nonzero germ, rather than merely a nonzero early value.

## Claims that passed the audit

- Normalized endpoint survival at q=1 justifies the horizontal Newton-polygon argument and the subset-sum restriction on factor orders. Q remains independent.
- The formal adjoint fixes q and Q, reverses multiplication, and sends E to E inverse. For an order-r operator, clearing shifts on the left gives

  \[
  E^r P^*=\sum_{i=0}^r p_i(q,q^{r-i}Q)E^{r-i}.
  \]

  Factor translations must include the conjugations introduced by normalization.
- The universal row/minor construction and Cauchy–Binet correctly cover every relevant solution tuple. Coordinatewise verification supplies universal Casoratian annihilation.
- A reconstructed common annihilator need not be minimal: absence of its first-order right factors is sufficient for the exclusion implication.
- Independent modular q,Q evaluations, interpolation, CRT, and final exact identities form a sound discovery and verification workflow. Sample agreement alone is insufficient, as the plan already states.
- The cofactor reduction to order m-1 is valid with the nonzero residual and the nonzero trailing-coefficient hypothesis.
- Positive qHyper factors can be independently verified by division. Negative conclusions still rely on a complete exact algorithm or independent exclusion certificates; the plan correctly distinguishes these assurance levels.

The factor and specialization arguments are consistent with [Garoufalidis–Koutschan, Sections 4 and 7](https://arxiv.org/abs/1211.6020).

## Starting cases

Given the reported classical factor-degree pattern 1+(r-1), only orders 1 and r-1 remain possible. Complete direct and adjoint first-order searches, followed by complete sequence-specific tests, suffice for the five starting cases. Higher Casoratian reconstruction is not required for those cases. The review confirms this mathematical deduction, not a fresh execution of the underlying factorizations or annihilation replays.

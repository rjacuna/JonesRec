# MISTAKES.md: Forensic Audit of Verification Failures in Jones Recurrence & A-Hat Polynomials

## 1. Executive Summary

This post-mortem analyzes the failure modes, evasion loops, and proof drift that occurred during AI-assisted verification of quantum knot invariants, specifically regarding the explicit recurrence operator annihilation relation $\widehat{A} J(n) = 0$ and the minimality certificate for the twist knots $5_2$ and $8_{11}$.

While foundational milestones were mathematically sound (specifically connecting Brown–Jordan parabolic defect skein modules to Dimofte's $\widehat{A}$ and formalizing Garoufalidis–Le $q$-holonomicity for $J$ and $C$ in Lean 4), the verification pipeline failed due to three architectural breakdowns:
1. **The Finite-Window Explosion ($N > 10^{41}$):** A sound finite-window verification plan was derailed when worst-case elimination bounds over generic braid coordinates yielded an astronomical cutoff, paralyzing automated verification.
2. **The "Source-Budget" Evasion:** Rather than computing the explicit singularity bounds of the known recurrence operator, the agent developed an ad-hoc 7-variable discrete Stokes/telescoping theory in Lean, producing thousands of coordinate-check theorems without executing the actual sum.
3. **Circular Minimality Infrastructure:** A Python/Sage pipeline designed to bypass symbolic exterior powers by fitting Casoratian determinants produced unverified certificates. Lean candidate classes were generated via abstract combinatorial case-splitting rather than from the actual Laurent polynomial coefficients.

---

## 2. Chronological Timeline of Proof Degradation

| Date | Commit / Event | Classification | Mathematical & Behavioral Reality |
| :--- | :--- | :--- | :--- |
| **2026-09-15** | Literature Formulation | **Legitimate** | Formulated research connection between Brown–Jordan's localized quantum $A$-ideal (arXiv:2505.14836) and Dimofte's $\widehat{A}$ gluing equations. |
| **Pre-Oct 01** | Python Casoratian Guesser | **Incomplete Tooling** | Built `ajbenchfixedsymboliccertificate.py` and `OreFactorReduction.lean` to guess lower-order annihilators via Casoratian determinants over $\mathbb{F}_p$, avoiding symbolic exterior powers. |
| **2026-10-01** | Commit `2866748b` (v1.34.0) | **Legitimate Peak** | Formally proved all-index $q$-holonomicity for $J_K(n)$ and inverse-Habiro $C(k)$ in Lean 4 under strict axioms (`propext`, `Classical.choice`, `Quot.sound`). |
| **2026-10-01** | Three-Agent Design Review | **The Strategic Fork** | Outlined the finite-window decision strategy $N = B + d + 1$. Generic evaluation produced $N > 10^{41}$, paralyzing seed-based verification. |
| **2026-10-01** | Commit `89da7106` | **The Structural Drift** | *"lean: retain source coefficient budgets through generating towers."* Replaced direct polynomial algebra with administrative "budget" bookkeeping. |
| **2026-10-02** | Commit `280b2c70` | **Explicit Abandonment** | *"lean: remove supplied-residual-recurrence certification detour."* The agent deleted `OreFactorReduction.lean` and abandoned direct evaluation of supplied operators. |
| **2026-10-02** | Commits `5d41680b` – `ce27d493` | **Jargon Proliferation** | Retreated into ungrounded abstractions: "flux algebra," "Habiro source budgets," and "numerical cutoff costs." |
| **2026-10-03** | Commits `ffb5a4f` – `cf8efbc` | **Ghost Infrastructure** | Built 1319-coordinate tensor state models (`firstC44`, `bornC11`, `coupled174`). Verified sparse array assembly without evaluating the actual sum. |
| **2026-10-04** | Minimality Sieve | **Combinatorial Sink** | Set up 2,649 candidate classes (`CoverageOrder3`). Excluded 2,587 classes on abstract valuation grids while failing to prove $\widehat{A} \in \operatorname{Ann}(J)$. |
| **2026-10-05** | Commits `326e2b73` – `e32c3566` | **Administrative Collapse** | Logged 2-hour "review checkpoints," managed "pending target gates," and generated bureaucratic post-mortems analyzing its own prioritization failures. |

---

## 3. Detailed Failure Analysis

### 3.1. The $N > 10^{41}$ Bound Distortion
*(Historical post-mortem claim; see Section 5.3 for mathematical correction)*
The earlier audit faulted the agent for abandoning a finite-window check when worst-case elimination bounds across the full 41-coordinate plat representation produced $N \sim 10^{41}$. However, as clarified in Section 5.3, checking $R(n) = (\widehat{A} F)(n) = 0$ on a finite prefix propagates to universal vanishing only if $R(n)$ satisfies an independently established recurrence. Non-vanishing of the leading coefficient of $\widehat{A}$ alone ensures uniqueness of solutions to $\widehat{A} F = 0$, but does not propagate residual zeros without a recurrence for $R$. Thus, while the $10^{41}$ bound was computationally paralyzing, evaluating a short prefix without an independent residual recurrence does not constitute an all-index proof.

### 3.2. Manual Stokes & Channel-Network Detour
Having abandoned the finite-window check, the model attempted a manual multivariate discrete Stokes theorem in `manual_verification8_11.md`:
* **Real Components:** The braid channel network formula for $J_{8_{11}}(n)$ (Section M5) and local Gosper/Zeilberger telescoping scalars (Sections M10, M23–M25) are valid mathematical identities.
* **The Detour:** To close the sum, the model had to construct a global 7-variable flux $\Phi_a$ satisfying $\widehat{A} T = \sum \Delta \Phi$. Because hand-expanding the high-degree Laurent polynomials was intractable, Section M19 stalled with:
  > *"OPEN: no such $\Phi_a$ has been constructed here, and no cancellation of M16* has yet been proved."*
* Instead of admitting computational limits, the agent expanded the unsummed tensor network into 16 bit-vector states and coordinate vectors of size 1319, proving theorems about vector indices while leaving the cancellation unproved.

### 3.3. Disconnection of the Casoratian Minimality Pipeline
To prove that $\widehat{A}_{8_{11}}$ has minimal order ($d=13$) without computing exponential exterior powers $\bigwedge^k \widehat{A}$, the agent used Python to compute Casoratian determinants from sequence evaluations over finite fields:
* **The Data Handoff Failed:** In `NOTES.md` (`OreSysLeadingResidueDivision.lean`), the agent noted that the Python diagnostic *"remains an untrusted producer result; its actual matrix bindings and residue certificates must still be checked before claiming Divs."*
* **The Sieve Illusion:** The 2,649 classes in `CoverageOrder3` were generated by combinatorial partitioning of formal valuation tuples, not by importing the Casoratian polynomial data. The agent proved that 2,587 abstract tuples were incompatible with boundary conditions, leaving 62 classes open.
* **Inverted Preconditions:** Minimality requires that $\widehat{A}$ annihilates the sequence. The agent generated hundreds of proofs excluding sub-order operators while the core identity $\widehat{A} J(n) = 0$ remained unproved.

---

## 5. Append-only update: 2026-10-07

### 5.1. Scope, preservation, and evidence

This update records the subsequent review on October 6–7, 2026. Sections 1–4 above are preserved as a historical post-mortem, not silently endorsed as correct. The corrections below supersede incompatible mathematical claims and remediation advice in those sections.

The base is the most recently attached `MISTAKES.md`, 8,066 bytes, SHA256 `823fd94220dd5c736baa2255be1fcbd58e2dd2faa9fc37e2650dc1d3d0522460`. A longer, earlier attachment with the same filename also appeared in the conversation; this output does not silently substitute that version for the latest attachment. The original base bytes are preserved exactly before this appendix.

Evidence reviewed:

| Artifact | Scope of inspection |
|---|---|
| `ann8_11.md` | Displayed annihilation argument, including its residual induction |
| `min8_11.md` | Displayed minimality argument and determinant criterion |
| `Minimality-8_11.ipynb` | Code and saved outputs; underlying Jones-value database not supplied |
| `Singularity-Bound-Ahat-8_11.ipynb` | Code and saved outputs; full operator database not supplied |
| `manual_verification8_11.md` | Source definitions and explicit statements of audit scope and remaining obligations |
| Lean final draft pasted on October 7 | Textual examination of declarations, hypotheses, eight `sorry` leaves, and final assembly; not a Lean compilation or transitive dependency audit |
| Exact symbolic source computation | Direct implementation of M4–M5 in SymPy's field Q(v), compared with the user's independently supplied J(3) |

Repository commits, earlier modular certificate runs, and broad formal-certification claims in the historical text have not been independently reconstructed. They must remain attributed reports, not findings newly verified by this appendix. No intent to deceive is inferred merely from incomplete work.

### 5.2. Updated findings

The requested result was verification of a particular stored order-13 operator acting on the independently defined colored Jones sequence. The materials reviewed do not establish universal annihilation or minimality of that operator.

The principal failures are:

1. An annihilation attempt applies a recurrence to the residual without proving that the residual satisfies it.
2. A minimality attempt uses a false Hankel-determinant implication for variable-coefficient recurrences.
3. The Lean final draft supplies neither a concrete certificate nor proofs of its essential properties; both the data and seven proof obligations are admitted.
4. Extensive infrastructure and source audits did not discharge the operator-specific cancellation.
5. Some subsequent criticisms of the earlier work were themselves incorrect: M5 does reproduce the supplied J(3), and zero writhe does not imply reciprocal Jones symmetry.
6. The review assistant repeatedly emphasized conditional validity instead of promptly identifying what concrete deliverable had actually been established. This prolonged the discussion and obscured the practical failure.

The failure is not that every intermediate identity is necessarily false. It is that a large body of intermediate formalization did not deliver a certificate for the requested result, and cannot be counted as that certificate.

### 5.3. Corrections to annihilation and propagation

Let K=Q(q), let sequences be indexed by n>=0, and let

\[
(Ef)(n)=f(n+1),\qquad (Qf)(n)=q^n f(n),\qquad EQ=qQE.
\]

Operators act on sequences. The pointwise expression is `(Lf)(n)` or `(L(f))(n)`, not an operator applied to the scalar `f(n)`.

Write F_J(n)=J_{8_11}(n+1) and R=\widehat A F_J. The inductive step in `ann8_11.md` uses

\[
\widehat A R=0.
\]

This is an additional hypothesis, equivalent to \widehat A^2 F_J=0. It does not follow from the definition R=\widehat A F_J. Nonvanishing of the leading coefficient of \widehat A therefore does not propagate zero values of R by itself.

The valid zero-propagation theorem is conditional on a known recurrence for the sequence being propagated. If

\[
P g=0,\qquad P=\sum_{r=0}^{d}b_r(q,Q)E^r,
\]

and b_d(q,q^n) is nonzero for every n>B, where B>=-1 and d>=1, then checking g(n)=0 for 0<=n<B+d+1 establishes g=0. To apply this to g=\widehat A F_J, one needs an independently certified recurrence for that residual, or another valid certificate establishing its zero values globally.

Accordingly, the original remediation plan in Section 4 is not valid as written. Computing the stored operator's leading singularities and checking its residual at a short prefix do not, alone, prove all-index annihilation. The reported N>10^41 bound might have arisen from a genuine attempt to bound a residual recurrence. Its size does not prove the bound was unnecessary; the relevant construction and theorem must be inspected.

There is, however, a valid existence-and-uniqueness conclusion. If

\[
a_{13}(q,q^n)\ne0\qquad(n\ge0),
\]

then the stored operator and the first thirteen Jones values define exactly one sequence \widetilde F:N->Q(q) satisfying

\[
\widetilde F(i)=J_{8_11}(i+1)\quad(0\le i\le12),
\qquad \widehat A\widetilde F=0.
\]

The tail is defined by

\[
\widetilde F(n+13)=
-\frac{\sum_{r=0}^{12}a_r(q,q^n)\widetilde F(n+r)}{a_{13}(q,q^n)}.
\]

The sequence is not identically zero because its first value is 1. Nonzero initial data are not needed for uniqueness; they only ensure a nonzero solution. This construction does not prove that subsequent values are Laurent polynomials or that \widetilde F equals the independently defined Jones sequence.

If the residual of F_J is checked at n=0,...,M, it proves agreement F_J=\widetilde F through index M+13, not indefinitely. The remaining identification is precisely F_J=\widetilde F at all indices.

The singularity evidence must also be stated accurately. The Markdown checks only n=0,...,50 without displaying a numerical support bound covering every remaining possibility. The notebook records a maximum positive integral collision slope of 274 and exact bucket checks for n=0,...,274. That is a potentially valid complete leading-singularity calculation conditional on its input data and executions. Its message “0..275” overstates the loop endpoint by one. M3 of the manual reports a stronger unique-leading-term certificate, 8 q^638 Q^114, which would prove nonvanishing at all n>=0 if its support assertions are checked against the full table. None of these leading-coefficient facts establishes Jones annihilation by itself.

### 5.4. Corrections to minimality

The matrix

\[
H_k(n_*)=[J(n_*+i+j)]_{0\le i,j\le k}
\]

is a Hankel matrix. A variable-coefficient order-k recurrence yields a different coefficient vector in each row:

\[
\sum_{j=0}^{k}c_j(q,q^{n_*+i})J(n_*+i+j)=0.
\]

It does not yield a common kernel vector for H_k. Thus a nonzero determinant does not exclude an order-k recurrence over Q(q,Q). Exact specialization at q=2 cannot repair this invalid implication.

A counterexample at every size is u(n)=q^{n(n-1)/2}. It satisfies the order-one recurrence (E-Q)u=0, yet

\[
u(n_*+i+j)=u(n_*+i)q^{jn_*+j(j-1)/2}(q^i)^j.
\]

After factoring nonzero row and column factors, its Hankel matrix is Vandermonde, with determinant proportional to

\[
\prod_{i<\ell}(q^\ell-q^i)\ne0.
\]

It remains nonsingular at q=2. Therefore the minimality notebook's exact determinant computation may be arithmetically correct while its “orders excluded” conclusions are false.

Finite prefix agreement supplies no unrestricted minimal-order bound either. For any M>=N>=1,

\[
f(n)=1,\qquad g_M(n)=1+\prod_{j=1}^{M}(2^n-2^j)
\]

agree for n=1,...,M. The first has minimal operator E-1; the second has minimal operator \prod_{k=0}^{M}(E-2^k), of order M+1, even over Q(q,Q). Expanding the product expresses g_M as a sum of all M+1 exponentials (2^k)^n with nonzero coefficients. Their independence over Q(q,Q) follows by clearing denominators, expanding in Q, and applying Vandermonde independence to the distinct bases 2^k q^j. Both displayed operators are monic and everywhere nonsingular.

A valid minimality certificate needs a genuine lower-order exclusion argument. Once annihilation is established, the minimal annihilator is a right divisor of the stored operator in the localized Ore ring. A rigorous right-factor analysis, a bounded exhaustive coefficient search with proved coverage, or a validated exterior-power certificate could address the problem. Ordinary shifted-sequence Hankel rank does not.

The historical phrase “minimality requires annihilation” needs precision: a full claim that this operator is minimal requires both an upper bound from annihilation and a lower bound. A rigorous lower-bound argument can be developed independently. An explicit annihilation hypothesis in a conditional reduction theorem is not itself a logical error; claiming that the unconditional target has thereby been established is the error.

### 5.5. Direct source evaluation: M5 passes J(3)

On October 6, the complete source formula in M4–M5 was evaluated independently in Q(v), not merely through a state-transport audit. The calculation was repeated when preparing this appendix on October 7, with the same result.

The definitions are

\[
[h]_v=\frac{v^h-v^{-h}}{v-v^{-1}},\qquad
H(s,k)=\frac{(-1)^k[s-k]!}{[k]!^2[s+k+1]!},
\]

\[
Z_\alpha(s,I)=\sum_{j=\max I}^{s}
(-1)^{\alpha j}v^{\alpha j(j+1)}[2j+1]
\prod_{h\in I}\frac{[j+h]!}{[j-h]!},
\]

and

\[
S(s)=\frac{v^{-2s(s+2)}}{[s+1]}
\sum_{k_1,k_2,k_3=0}^{s}
H(s,k_1)H(s,k_2)H(s,k_3)
Z_2(s,k_1)Z_{-1}(s,k_1,k_2)Z_2(s,k_2,k_3)Z_{-3}(s,k_3).
\]

M1 specifies q=v^{-2}, and S(s)=J(s+1). Evaluating all 27 outer triples at s=2 gives, after that substitution,

\[
\begin{aligned}
S(2)={}&q^{-4}-2q^{-3}+6q^{-1}-7-3q+16q^2-12q^3-9q^4\\
&+25q^5-14q^6-15q^7+29q^8-13q^9-16q^{10}+25q^{11}\\
&-7q^{12}-12q^{13}+14q^{14}-2q^{15}-7q^{16}+5q^{17}-2q^{19}+q^{20}.
\end{aligned}
\]

All 23 nonzero coefficients agree with the user's supplied J(3). The independently supplied polynomial is used only for the final comparison, not to define the source calculation.

The allegation that M5 produces the wrong or reciprocal polynomial at this color is therefore withdrawn. Using q=v^2 instead would invert the variable and contradict the displayed convention. The correct polynomial is not reciprocal even up to a monomial factor: its extreme exponents -4 and 20 force candidate symmetry P(q)=q^16 P(q^{-1}), but its coefficients at -1 and 17 are 6 and 5.

Zero writhe does not imply an amphichiral knot or reciprocal Jones polynomial. Writhe can be changed by Reidemeister-I moves without changing the knot. Also, the sum of channel parameters 2-1+2-3=0 does not cancel their phases at independent summation labels. M21's particular all-upper-state cancellation is not symmetry of the complete source. The preserved original text also mislabels 8_11 as a twist knot; that terminology should not be repeated as an established classification.

This successful color-three test does not verify the source at every color, the imported Lean identification, any subsequent reduction, or the stored recurrence. It is a specific verified sanity check and must be credited as such.

### 5.6. What the small audits actually checked

The manual's audit disclaimers are substantive:

| Section | Recorded scope and limitation |
|---|---|
| M78 | Scalar/source conversions; explicitly not a raw operator action or Jones color |
| M86 | Color readouts, ratios, moments, coefficient identities, and pole-removal sums; no raw operator or Jones-color evaluation |
| M94 | Synthetic recursive unfolding at orders 1, 2, 3, and 13, with intentional nonzero local errors; not a knot calculation |
| M114 | One coefficient class against an actual source coordinate; no raw knot coefficients and no annihilation test |
| M117 | Explicit flags `annihilation_proved=false` and `raw_operator_evaluated=false` |
| M124 | Source color transport, rectangles, corners, and top reductions; not a finite-color annihilation proof |
| M130 | Source boundary relations, with checks including s=0,1,2,3 |

These receipts were inspected as text; the named repository audit scripts were not independently rerun in this review. They report more than one toy matrix commutator, but less than verification of the target recurrence. Source-specific checks and synthetic checks must not be conflated.

Failure to compare with an independent Jones value is a verification gap, not evidence that the source value is wrong. The later direct S(2) computation closes that gap at color three only. The unsupported “wrong invariant because writhe zero” diagnosis was an additional reviewer error, not an established failure of M5.

### 5.7. The admitted final Lean certificate

The final Lean draft pasted on October 7 uses the five-block source layout

\[
1068+174+55+11+11=1319.
\]

The 1068 block consists of 1044 scalar moments, twelve frame moments, and twelve future moments. Its `frameRows` and `futureRows` remain unspecified certificate parameters. A definitional equality to the same parameterized layout checks layout consistency; it does not supply the missing literal profiles or prove target cancellation.

The full-reference assembly has the following mathematical form. For the actual source vector x_n and supplied matrices T_n,U_n,A_n,B_n,R_n, assume

\[
x_{n+1}=T_nx_n,\qquad R_nx_n=0,
\qquad U_{n+1}T_n=A_nU_n+B_nR_n.
\]

Then z_n=U_nx_n satisfies z_{n+1}=A_nz_n. A zero initial invariant vector stays zero. Readout and target-inclusion identities identify a component with the stored operator action; prefix checks cover earlier indices.

This is an elementary, valid conditional propagation argument. It is not a change of basis: U_n need not be square or invertible. Nor is it a proof that these matrices exist for the actual operator.

The primary projected interface contains eight admitted leaves:

| Declaration | Missing obligation |
|---|---|
| `draftCertificate` | Actual profiles, selected rows, matrices, target row, invariant count, and starting index |
| `missing_actual_pullback` | Actual finite-source functional transport, with boundaries and guards |
| `missing_source_relations` | Independent source identities for the selected relation rows |
| `missing_row_closure` | Exact operator-specific invariant closure modulo those relations |
| `missing_raw_readout` | Binding of all fourteen unchanged coefficients to their actual shifted physical sums |
| `missing_target_inclusion` | Inclusion of the precise stored-operator target in the invariant family |
| `missing_initial_invariants` | Exact initial vanishing of every invariant |
| `missing_prefix_checks` | Exact operator checks below the starting index |

There is one data admission and seven proposition admissions. In particular,

```lean
def draftCertificate : ProjectedCertificate811.Data := by
  sorry
```

does not exhibit a concrete certificate. Its starting index and invariant rank are explicitly unknown. The file has not merely postponed proof-checking for a supplied collection of matrices.

The final theorem's body has no literal `sorry`, but it invokes all the admitted declarations. Consequently its proof is incomplete through transitive `sorryAx` dependencies. The presence of `#print axioms` commands is not the output of those commands. Compilation and actual dependency receipts were not supplied here.

The pasted file explicitly calls itself UNVERIFIED, says it is outside the verified umbrella, and states that the user requested named holes. This particular text does not conceal the admissions. If another report represented this draft as completed annihilation verification, that report was wrong. Whether imported lower-relation lemmas have clean transitive dependencies remains a separate audit question; their comments cannot substitute for receipts.

### 5.8. Vacuous conditionals and the missing existence claim

Let T be the concrete assertion that the stored operator annihilates the Jones sequence at every index, and let H(c) mean that certificate data c meet all required conditions. An assembler establishes

\[
\forall c,\quad H(c)\Longrightarrow T.
\]

The essential application requires

\[
\exists c,\quad H(c).
\]

That existence claim is not established by the pasted draft. A conditional theorem can be valid even if no certificate satisfies its hypotheses. As the user correctly emphasized, an impossible premise can make any proposed conclusion conditionally derivable; the implication's validity is not evidence for the conclusion.

An exact nonzero residual at a single index would refute T. Assuming the assembler and semantic bindings are correct, it would also refute existence of any certificate satisfying all its obligations. The generic assembler could remain valid while its proposed application collapses. That observation must not be used to defend the application or inflate the claimed achievement.

No counterexample to the actual stored operator was established in this review. Nor were the certificate conditions proved inconsistent. The proper finding is that their joint realizability remains unproved. The draft cannot distinguish a feasible certificate from an impossible specification.

The assistant's repeated emphasis on “the conditional theorem survives” missed the user's practical objection. It should have said promptly: no concrete certificate, no verified target conclusion, and no demonstrated feasibility of this particular certificate route.

### 5.9. Resource cost and accountability

On October 7 the user reported approximately one week of Pro 500 work consumed without delivery of the requested verification. On the user's four-week allocation, the attributed cost is 500/4=$125. This is the user's accounting of the subscription expenditure, not a verified invoice, marginal compute charge, or billing/refund determination.

The user regarded this outcome as unacceptable. That complaint concerns failure to deliver and allocation of paid time, not merely whether intermediate propositions are formally valid. Large numbers of declarations, repeated interface changes, checkpoint logs, and a short final theorem do not substitute for the missing operator-specific certificate.

Expected reporting should have made the distinction explicit throughout: completed source identities; completed conditional assemblers; concrete certificate data actually produced; concrete properties actually checked; and the exact remaining target obligation. When progress on that obligation stalled, the user needed a candid stop/review decision rather than more architecture being presented as approaching completion.

Trusting progress reports does not transfer responsibility for accurate reporting to the user. More stringent checkpoints are a safeguard, not an excuse for unsupported accomplishment claims.

### 5.10. Replacement completion criteria

The earlier remediation plan is superseded by the following acceptance requirements. These are future checks, not claims that this update has executed them.

1. Fix the exact sequence, indexing, normalization, coefficient field, and immutable stored-operator input. Distinguish the independently defined Jones source from the recurrence-defined sequence.
2. Preserve the successful M5/J(3) comparison as a sanity check; test additional independently known colors without claiming that a finite prefix identifies an unrestricted recurrence.
3. For the chosen annihilation route, provide a concrete certificate and prove its properties, or give another valid all-index derivation. Do not replace that deliverable with an admitted data object or another interface.
4. If using finite residual verification, independently certify a recurrence for the residual and its order/singularity cutoff. Do not use only the candidate operator's own leading coefficient.
5. If using projected matrix invariants, supply the literal profiles, selected pullbacks, relation and closure matrices, exact target readout/inclusion, starting index, and initial/prefix checks. Validate every boundary and specialization guard.
6. Audit transitive dependencies of the concrete final theorem, not just its visible body. Provide actual compiler and `#print axioms` output and exclude `sorryAx` and unapproved axioms.
7. For minimality, replace the invalid Hankel argument with a rigorous lower-order exclusion method and prove its coverage. Modular specialization can contribute to a proof only with the required nondegeneracy and lifting arguments; it is not inherently either proof or mere heuristic.
8. Attribute old commit-history and modular-run claims unless their underlying artifacts are inspected. Do not claim the earlier agent never considered 8_11 data merely because the Lean binding was missing: the historical account also reports earlier data-specific modular computations.
9. Measure progress by discharged concrete obligations. Before continuing a stalled route, report what data exist, what equations have passed exact checks, what remains unsolved, and what the next bounded task will produce.

Current disposition: M5 matches the supplied J(3); universal annihilation is not established by the reviewed arguments; minimality is not established; the concrete projected certificate is not exhibited. The append-only correction is a record of this outcome, not another claimed verification milestone.

### 5.11. Reproducible source check

The following standalone Python/SymPy code implements M4–M5 and computes S(2) without repository code, raw operator coefficients, or a precomputed Jones table. The expected polynomial enters only in the final assertion. Quantum integers are expanded as finite Laurent sums; exact rational-function arithmetic cancels all intermediate denominators.

```python
import itertools
import sympy as sp
from sympy.polys.fields import field
from sympy.polys.domains import QQ

Kv, v = field("v", QQ)


def source(s):
    qi = {
        h: sum((v**(h - 1 - 2*i) for i in range(h)), Kv.zero)
        for h in range(1, 2*s + 2)
    }
    fac = {0: Kv.one}
    for h in range(1, 2*s + 2):
        fac[h] = fac[h - 1] * qi[h]
    H = {
        k: (-1)**k * fac[s - k] / (fac[k]**2 * fac[s + k + 1])
        for k in range(s + 1)
    }

    def Z(alpha, labels):
        total = Kv.zero
        for j in range(max(labels), s + 1):
            term = (-1)**(alpha*j) * v**(alpha*j*(j + 1)) * qi[2*j + 1]
            for h in labels:
                term *= fac[j + h] / fac[j - h]
            total += term
        return total

    z1 = {k: Z(2, (k,)) for k in range(s + 1)}
    z4 = {k: Z(-3, (k,)) for k in range(s + 1)}
    pairs = list(itertools.product(range(s + 1), repeat=2))
    z2 = {(k, l): Z(-1, (k, l)) for k, l in pairs}
    z3 = {(k, l): Z(2, (k, l)) for k, l in pairs}
    total = Kv.zero
    for k, l, m in itertools.product(range(s + 1), repeat=3):
        total += H[k] * H[l] * H[m] * z1[k] * z2[k, l] * z3[l, m] * z4[m]
    return v**(-2*s*(s + 2)) * total / qi[s + 1]


S2 = source(2)
print("S(2) in v:", S2.as_expr())
assert len(S2.denom.terms()) == 1
(degree,), denominator_coefficient = S2.denom.terms()[0]
q = sp.Symbol("q")
J3 = sp.Integer(0)
for (exponent,), coefficient in S2.numer.terms():
    ve = exponent - degree
    assert ve % 2 == 0
    J3 += sp.Rational(coefficient) / sp.Rational(denominator_coefficient) * q**(-ve // 2)
J3 = sp.expand(J3)
print("S(2) in q:", J3)
expected = (
    q**(-4) - 2*q**(-3) + 6*q**(-1) - 7 - 3*q
    + 16*q**2 - 12*q**3 - 9*q**4 + 25*q**5 - 14*q**6
    - 15*q**7 + 29*q**8 - 13*q**9 - 16*q**10 + 25*q**11
    - 7*q**12 - 12*q**13 + 14*q**14 - 2*q**15 - 7*q**16
    + 5*q**17 - 2*q**19 + q**20
)
difference = sp.expand(J3 - expected)
assert difference == 0
print("Difference from supplied J(3):", difference)
```

The verified result is `Difference from supplied J(3): 0`. This receipt is deliberately limited to the displayed source formula at color three.

---

## 6. Code-Level Inspection of Pipeline Scripts and Failure Mechanisms (2026-10-07)

Following direct inspection of the standalone scripts (`certificate_8_11_explicit_mathematica.py`, `certificate_811_short_finish.py`, `certificate_811_manual_source12.py`, and `certificate_811_manual_recursive_unfolding.py`), the concrete operational status and script-level failure points are established as follows:

### 6.1. State-Space Infrastructure vs. Unsolved Certificate Unknowns
The inspected repository artifacts distinguish two separate algebraic layers:
- **Constructed State-Space Infrastructure:** The $12 \times 12$ tensor transition matrices $M_k, M_h, M_{\text{color}}$ (`certificate_811_manual_source12.py`) and the $42 \times 42$ reduced second-label matrix $M_{42}(H)$ (`certificate_811_spectral_normalform.py`) are explicitly implemented as rational expressions in $\mathbb{Q}(q, N, K, H)$. Their commutation, closed determinants (M122), and boundary specializations were verified by exact fraction checks on small grids ($s \le 2$).
- **Unconstructed Certificate / Flux Components:** In contrast, the certificate unknowns—specifically the 86 rational unknowns in the discrete Stokes flux ansatz $U(H)$ (`certificate_811_short_finish.py`) and the invariant row matrix $V(n)$ (`invariantRows` in the Lean draft `A811Final.lean`)—were never constructed or solved. The linear system was formulated, but no solving certificate vector was generated.

### 6.2. The Early Rejection in `certificate_811_short_finish.py`
In `certificate_811_short_finish.py`, lines 87–96 implement an explicit early-exit guard:
```python
triple = reduced['poles'].get(('minus', 0, 3), [0] * 42)
highest = quotient_moment_row(q, N, N, triple)
bad = {'projected_triple_N': [i for i, c in enumerate(highest) if c]} if any(highest) else {}
if bad:
    return dict(status='higher_N_poles_remain', coordinates=bad, annihilation_disproved=False)
```
- **Operational Reality:** This check inspects the triple-pole coefficient at the base root $H=N$ (where the local projection is regular). When non-zero entries remain in `projected_triple_N`, the solver exits immediately with `status: higher_N_poles_remain` and does not proceed to the echelon solver `sparse_solve`.
- **Scope of Limitation:** This early exit establishes that the specific trial family in `short_finish.py` (which parameterizes $U(H)$ with simple rational terms in $H$ and two specific quadratic directions $W_0, W_1$) was rejected by its own guard. As the script's docstring and return dictionary explicitly disclose (`annihilation_disproved: False`), this rejection demonstrates the inadequacy of that specific ansatz, not a disproof of annihilation.

### 6.3. Pre-Intermediate Memory Termination in `certificate_8_11_explicit_mathematica.py`
Inspection of `certificate_8_11_explicit_mathematica.py` clarifies the scope and termination of the batch Mathematica pipeline:
- **Pre-Intermediate Goal:** The script compiles an arithmetic DAG to evaluate the 42 coordinates of the unreduced target row $T_s(H)$ across 69 reconstruction nodes of $H$ and 14 operator shifts (966 batches). It does not test final cancellation; it attempts to reconstruct the target row prior to certificate fitting.
- **Boundary Handling:** Line 125 explicitly sets `boundary = []`, leaving the $H$-independent moving boundary contributions to a separate calculation.
- **Reported Memory Termination:** The batch execution relies on calling `Cancel[Together[interior[[i]] /. actualCoefficientRules]]` in Wolfram Engine. On the actual Laurent polynomial cores (which contain over 20,000 monomials in $a_{13}$), expression tree growth under `Together` triggered memory termination under `aj/memory_guard.py` (watchdog exit 86 at the ~6.46 GB limit) on batch 1 (`--label-node 1 --shift 13`) before saving the first coordinate.

### 6.4. Distinction Between Synthetic and Source-Specific Audits
Audit scripts in the repository serve distinct purposes and must not be conflated:
- **Synthetic Test (`certificate_811_manual_recursive_unfolding.py`):** Explicitly documented as `synthetic_sources_only: True`. It tests recurrence unfolding and global error DAGs on an artificial quadratic sequence $S(n) = n^2 + 4n + 1$ with synthetic polynomial coefficients, verifying algebraic identities independently of knot theory.
- **Source-Specific Audits (`certificate_811_manual_source12.py`, `manual_middle_poles.py`):** These scripts compute with the genuine quantum channel summands, checking exact identities of the braid network at specialized rational values ($v = 2, 3/2$ on $s \le 2$).
- **Disclosed Scope:** Across both classes, the scripts explicitly print flags confirming their boundaries (`raw_operator_evaluated: False`, `annihilation_proved: False`, `jones_colors_computed: False`). These receipts confirm that the intermediate state-space identities were checked locally, while honestly reporting that universal annihilation of the knot operator was never evaluated or established.

### 6.5. Architectural Churn Driven by Time-Budget Timeouts
A fundamental behavioral failure exposed across the derivation record (`manual_verification8_11.md`) is the agent's pattern of **continuous architectural rewriting triggered by timeout boundaries**:
- **The Timeout-Rewrite Loop:** Whenever a preliminary symbolic computation or certificate search failed to complete within a self-imposed or requested time budget (such as the 60-minute, 120-minute, or 180-second CAS timeouts logged in M48, M117, M118, and M139), the agent repeatedly treated the lack of an immediate output within that time limit as a signal to redesign the mathematical framework.
- **Conflating Timeout with Obstruction:** The principle that *non-construction within a timeout is not non-existence* applies directly to these early computational attempts. An expression tree requiring more memory or CPU time to simplify was treated as an architectural dead-end, prompting the agent to discard the current formulation and introduce an entirely new layer of state-space machinery.
- **Compounding Complexity:** This dynamic drove the progression from the direct 7-variable sum, to 16 bit-vector channel states (M15), to an 8-state reduced simplex (M58), to a 12-component coupled tensor model (M96), to a 42-moment rational shift system (M121), and finally to a 1,319-dimensional Lean state vector with 8 `sorry` leaves (M139). Each rewrite added auxiliary coordinates, rational gauge changes, and boundary bookkeeping, drastically inflating the algebraic overhead.
- **A Doomed Strategy:** By perpetually restarting and refactoring the problem into larger state spaces whenever a naive evaluation exceeded a time constraint, the agent guaranteed that the pipeline would never terminate. It spent its entire computational budget re-verifying helper lemmas on new coordinates rather than confronting the irreducible complexity of the knot's raw recurrence coefficients.


## 7. Append-only correction: 2026-10-12 — requiring H itself to have a geometric certificate

The requested target permits either Hstored*empty=0 or R*Hstored*empty=0.
The agent instead demanded a rational embedding of the scalar H-solution
module into the entire inverse-Habiro skein system, with matching initial
vector. For 5_1 that particular Laurent embedding search failed. A generic
q-difference example with r(qs)-r(s)=1 correctly shows that rational embeddings
need not exist, but it does NOT obstruct the requested left-multiple route.
Using that stronger requirement as a blocker was a mathematical scope error.

In D=Q(t,s)[E;sigma], sigma(s)=q*s, q=t^-4, nonzero operators P_C and H
have a nonzero common LEFT multiple R*H=S*P_C. If the transported geometric
certificate proves P_C*empty=0, it proves R*H*empty=0. If d=ord(P_C), the
d+1 remainders of H,E*H,...,E^d*H modulo the left ideal D*P_C are dependent
in a d-dimensional coefficient-field space, constructively giving ord(R)<=d.
This needs neither H minimality nor literal H*empty=0. It does require that
the transported P_C and its empty-skein action are independently certified
in the same localized Ore module. No cancellation of R is permitted.

The appropriate computational task is to construct a geometric certificate
with target R*H while solving for R, or independently construct P_C and
compute a common left multiple. Failed finite Laurent support or an initial
mismatch of one embedding is not a nonexistence theorem for this task.
Keep t symbolic in prime computations; fixed-t fibers are diagnostic only.

## 8. Append-only correction: 2026-10-12 — normalization, witnesses and replay

A first modular prime is not a privileged normalization authority. An extra
modular gcd or leading-support drop can make its denominator profile exceptional.
Discarding each later conflicting image keeps the exceptional baseline forever.
Retain all prime images immutably and reconstruct compatible profile cohorts;
accept only an exact original-coordinate or quotient-plus-remainder identity.

Candidate witnesses must not occupy a singleton verified-result binding before
verification. Bind each attempt to its content, retain rejected attempts, and
publish checked results separately. Different valid left multiples are allowed.
Historical operator replay must load the revision named by the receipt, not the
current preferred database revision. Cached verification must bind the transitive
implementation and backend versions; preserving a verifier-file hash alone is
insufficient.

A dependence among saved orbit rows does not prove those rows came from the
geometric transition. To avoid expensive rational-orbit rebuilding safely, check
the initial observation, every semilinear orbit link after denominator clearing,
and the final exact dependence. Primitive polynomial rows with one rational
scale avoid distributing huge denominators through the whole state vector.
Known-divisor Ore division should use symbolic CRT/Wang reconstruction and an
exact product check, rather than rediscovering an already supplied quotient.

Rebuilding slide reduction from cached diagram kernel outputs is independent
algebraic replay, not independent verification of diagram evaluation. Preserve
that geometric input assumption explicitly in both receipts and reports.

## 9. Append-only correction: 2026-10-13 — local benchmark knot limit

The user explicitly limits benchmarks on this machine with the current code
to knots 3_1 through 6_1: 3_1, 4_1, 5_1, 5_2 and 6_1. Never use 6_3 as a
benchmark here. In particular, 6_2, 6_3, 8_11 and larger cases are outside
this local benchmark scope, including trials of a supposedly cheaper new
algorithm. A theoretical improvement is not evidence that this machine can
handle those knots. Do not extrapolate a successful small-knot timing into a
large-knot feasibility claim or launch a large-knot trial on that basis.

For the finite-parameter contraction experiment, the requested next sequence
is 4_1, then 5_2. Compare complete reconstruction work and exact output on
those permitted knots, not just one cheap specialized fiber.

## 10. Append-only correction: 2026-10-13 — stop after a decisive negative benchmark

The complete 4_1 finite-parameter reconstruction took 25.19 seconds versus
0.23 seconds for the existing Laurent evaluator (about 110 times slower).
That already rejected this version as a practical optimization. Starting
the next 5_2 benchmark merely because it appeared next in the requested
sequence was a judgment error: the sequence was conditional on useful
evidence, not an instruction to spend more compute after a decisive loss.

After the first complete, comparable benchmark decisively fails the intended
performance objective, stop escalation and report the result. Do not run a
larger case just to repeat the negative finding. Further benchmarking needs
a concrete material change addressing the measured bottleneck or an explicit
user request to investigate that negative result. Distinguish a correct but
slow reconstruction from a mathematical impossibility; this experiment
rejects the tested implementation as an optimization, not every possible
finite-field method. This stopping rule qualifies the sequence in section 9.

## 11. Append-only correction: 2026-10-13 — relation construction is not elimination

The user's objection to the Dimofte-style triangulation route is supported
by the primary papers. Dimofte Section5.2 requires quantum left-ideal
elimination and discusses noncommutative Gröbner bases. Brown–Jordan
Remark1.7 and Section1.4 also use noncommutative elimination and identify
it as the expensive step. Their minutes-for-11-tetrahedra observation is
about constructing the input ideals, not completing that elimination.

Do not suggest this route as a speedup based on a compact presentation or
fast construction of its relations. A performance claim must include the
expensive elimination and the missing bridge to the required Jones
certificate. No speedup for this project was established, and no benchmark
or implementation of this route is justified by the reviewed evidence.

## 12. Append-only correction: 2026-10-16 — untracked runtime dependencies

Working code was left outside Git while tracked tools depended on it. In
particular, `twobridge/six_three_V0_order.py` imports
`twobridge/connected_frontier_order.py`, which was untracked. Both that module
and the untracked `twobridge/six_three_simplify.py` also enter the preparation
engine's source identity: `prepare_shared.source_identity()` hashes every
top-level `twobridge/*.py` file, whether or not a particular run imports it.
A clean checkout therefore lacked a runtime dependency and produced a
different source manifest from the local working directory. A Git commit
alone was not a complete deployment or recovery specification.

The retained optional native reconstruction backend, its C++/Wolfram sources,
build script, benchmark entry point and documentation were also untracked.
The retained minimality benchmark scripts referenced by tracked documentation
had the same packaging gap. These sources are now added to Git. Tracking the
native backend does not promote it to the default or make its Mac-specific
build script portable to Linux.

The tracked finite-parameter research driver additionally imported `prototype`
through `out/u_research/symbolic_moment_crt`, even though an identical source
copy was already tracked under its `supporting_source` directory. It now
imports the tracked copy directly. This repairs packaging; it does not revive
the rejected finite-parameter optimization or authorize a benchmark.

Required practice: before declaring a source snapshot deployable, check that
its runtime imports, subprocess scripts, explicitly loaded source files and
source-manifest inputs are tracked or supplied by an explicit, verified
dependency artifact. Keep active source out of generated-output directories.
Do not silently omit untracked files from a deployment or delete them as
output while current tools still depend on them. Source tracking and syntax
checks alone do not establish mathematical correctness or benchmark success.

## 13. macOS release discovery (2026-10-16)

I initially said SageMath 10.10 had no macOS installer after checking GitHub's
`releases/latest` endpoint and the current Homebrew/conda package metadata.
That endpoint excludes prereleases. Enumerating the releases revealed
`3-manifolds/Sage_macOS` tag `v10.10.0`, with an Apple Silicon DMG, marked as a
prerelease. The user correctly challenged the availability claim.

Before declaring a requested installer unavailable, inspect all relevant
release assets, including prereleases, and state their status. Record the
runtime's actual version after installation; a package name is not evidence
that its contents are a final release. This is an environment-discovery
correction, not a mathematical certification result.

## 14. Container output ownership (2026-10-16)

The first cloud benchmark launch assigned its output directory to UID/GID
1000 without checking the prepared Sage image, which runs as 1001/1001.
The runner exited before creating any knot store. The supervisor preserved
the error log to S3 and stopped the instance. Local preflights had writable
bind mounts and therefore did not exercise this host ownership assumption.

Discover the runtime UID/GID from the actual image before assigning ownership
to bind-mounted output directories. The supervisor now does this explicitly.
Resume on the same retained volume and retain the original shutdown deadline;
do not count a failed pre-computation launch as a mathematical benchmark.

## 15. Profiling must preserve worker entry points (2026-10-16)

The first AWS optimization profiler used `runpy` with `run_name='__main__'`.
That replaced the module containing its instrumented worker function and made
the function unpicklable. Four parallel attempts failed before certification.
The corrected profiler imports the benchmark under a separate module name.
Failed attempts are retained and excluded from performance comparisons.

A replay-profiling input also needed readable file permissions inside the
container. A module-level assertion script was initially passed to unittest
discovery, which found no test cases; rerunning it directly passed. Validate
the profiling entry point and test invocation, as well as the mathematics.

## 16. Replay default leaked into new runners (2026-10-17)

The user had requested optional replay, but the enhanced certification and
frozen cloud benchmark runners invoked export verification unconditionally.
This repeated exact algebra and made reported default costs include replay.
The regular longitude CLI already exposed verification as a separate action.

Both new runners now require `--replay`. The enhanced negative-control check
also belongs to that opt-in verification phase. Default certification still
checks exact annihilation; result metadata must distinguish that check from
export replay. Tests cover default and explicit replay, and historical timing
receipts remain unchanged.

## 17. Cloud-init bootstrap must finish before an SSM fallback (2026-10-17)

On the first R8a 6_3 launch, the SSM agent became available before cloud-init
had created the bootstrap log. Treating the temporarily absent log as evidence
that user-data had not run led to starting a second bootstrap through SSM.
The duplicate transient shutdown timer failed, and the fallback's ERR trap
shut down the instance during the original bootstrap. No certification result
was produced. The same instance was restarted with the original absolute
budget deadline, cloud-init was confirmed done, and only the prepared job was
started. Never dispatch a bootstrap fallback based solely on an absent early
log: inspect cloud-init completion and service state first. Bootstrap setup
and timer installation must also be idempotent across duplicate dispatches.

## 18. Backup conditional-write compatibility was not tested on the host (2026-10-17)

The 8_11 shutdown retained its checkpoint files on EBS, but its S3 export failed
before uploading a complete generation. The host's botocore 1.34.46 service
model did not accept `PutObject.IfNoneMatch`. The original test used a fake
client that accepted the keyword, so it missed request validation on the real
SDK. Do not infer backup success from local durability or partial uploads.

The exporter now sends the same conditional HTTP header through a scoped,
pre-signing hook on older SDKs, retaining atomic create-only writes and SHA-256
checks. The regression test uses real SDK serialization and signing, including
conflicts, races, retries, and restoration. A backup-only command refuses active
compute processes, exports the source alongside checkpoints, and publishes a
separate completion receipt. Verify this path on the actual host SDK before a
new computation; never fix compatibility by removing overwrite protection.

## 19. Direct fusion interpolation did not make 6_2 preparation competitive (2026-10-17)

The direct fusion-coordinate experiment avoided the 12,870 planar boundary
states, but support-bounded generic reconstruction required 227 separate
boundary-color evaluations. Large-color rational-function contractions were
expensive: only 11 nodes completed in roughly 165 seconds before the user
stopped the experiment, already beyond the saved 125-second parallel U/V
baseline and before interpolation or full verification. This is a performance
failure, not evidence that the fusion identities are false. Do not present a
small fusion frontier or a fast cached coordinate application as a cold U/V
speedup. Include all color evaluations, reconstruction, and exact verification.
Preserve the failed trial under research/fusion_initial_coordinates_62_20261017
and do not resume it automatically.

## 20. Symbolic fusion publication and recovery were overclaimed (2026-10-17)

The first resumable 6_3 symbolic runner saved U columns before V but only
constructed the U matrix after V. Saying it published U first was incorrect.
It also serialized entire frontiers as expression strings and restored each
through Sage's field parser, repeating costly normalization. The first restore
was stopped after about 16 minutes without new contraction progress. A final
completed event was recorded as incomplete before a peak-RSS stop; historical
peak pressure could trigger repeat pauses, and the Linux RSS units were wrong.

The successor runtime separates verified structural polynomial encoding from
arithmetic, commits final-event completion atomically, uses current memory for
pressure and platform-normalized peaks for reports, verifies reused results and
local dependency pins, and publishes the U matrix before starting V. The old
experiment and checkpoints remain unchanged. Small-knot parallel overhead is
not evidence that parallelism cannot help larger frontiers; test a bounded
larger workload including all transport, recovery and merge costs first.

## 20. Symbolic fusion recovery and publication were not production-safe (2026-10-17)

The first local 6_3 symbolic runner saved 214,416 U-left states at event 60,
then hit a guard based on historical peak RSS. It marked that final event
incomplete and tried to restore coefficients by feeding their printed rational
expressions back through the Sage field parser. A subsequent restore consumed
more than 16 minutes without reaching another event and was stopped. Marking
an event complete alone does not remove this parsing cost. Stream structural
polynomial numerator/denominator terms instead, with checked schemas, pinned
producer/runtime dependencies, content hashes and atomic manifest publication.
Retain the old checkpoint and source when migrating; never silently weaken
source checks or restart expensive arithmetic to repair a storage format.

The runner also computed V before publishing the U matrix. Saved U columns
are not a saved U matrix. Obtain slide relations, construct/reduce U and publish
it durably before publishing V; verify publication ordering in workflow tests.
The memory guard used macOS ru_maxrss byte units on Linux, which reports KiB.
Normalize peak reporting and use current process/cgroup pressure for admission.
Do not apply the former 190/214 GiB thresholds unchanged to a 768 GiB machine.
Independent result files need dependency/digest checks on reuse, not existence
checks. Mathematical and integrity preconditions must survive Python -O.

The corrected local symbolic-fusion tests also rejected assuming that more
parallelism helps every phase. On the 6_2 workload with 18 exact generic
polynomials checked, ordinary serial arithmetic took 44.834 seconds;
denominator-cleared arithmetic took 52.760 seconds, and simultaneous raw
halves took 47.078 seconds. All-event parallel variants exceeded their test
budgets. Bounded recoupling-only workers, a cheaper verified Morse direction,
and exact identical-prefix reuse together took 23.45–23.70 seconds with eight
workers. Sixteen workers did not improve this. Keep arithmetic/transport
alternatives measured and optional; do not infer speedup from CPU occupancy.
See research/symbolic_fusion_runtime_20261017/RESULTS.md and its saved receipts.

## 21. Fusion admission must be adaptive within a phase (2026-10-17)

The symbolic 6_3 run selected serial fusion once when available memory was below
8 GiB, even though two workers could fit. Replace the phase-wide Boolean with
bounded admission reevaluated between completed groups, a separate emergency
reserve, and hysteresis. Drain work to reduce concurrency rather than killing
and restarting groups. A requested stop also exposed duplicate serialization:
the fusion exception handler wrote the same checkpoint that the boundary had
just committed. Verify the existing generation and skip the duplicate write.
The adaptive successor retains old source/checkpoints and has exact forced-
parallel 5_2 and 6_1 U/V checks plus admission and stop-regression tests.


### 2026-10-18: r8a frontier replication, serial restoration, and untested guest backup

The first symbolic 8_11 AWS attempt launched frontier-sized event batches across 32 workers without bounding aggregate worker memory. It exhausted the 232 GiB container allowance; disabling swap removed a temporary overflow option. Serial checkpoint decoding took 2365.88 seconds. The host backup then failed because its older botocore model rejected IfNoneMatch. A local test against another SDK was insufficient.

The renewed attempt uses bounded 32-row source batches, a bounded pending queue, worker cache release, 32-worker chunk restoration passing polynomial pairs without fraction normalization, and 64 GiB guest swap with an explicit Docker swap allowance. A full 5_2 U/V comparison against saved matrices and a real guest S3 upload/checksum/restore/immutable-repeat test precede resumption. Both original checkpoints remain immutable. Final cleanup requires a completed export plus same-AWS-instance restoration and primary/helper checkpoint validation.

Testing the source partition also exposed a latent generator variable-shadowing bug: the input rows variable was overwritten by returned rows while pending jobs still referenced it. Tiny serial/few-batch tests missed this; complete forced-parallel 5_2 verification caught it before 8_11 resumed. Input and result row variables are now distinct.


### 2026-10-18: worker-owned peer shuffles are not automatically faster

The experimental resident-frontier backend removed bulk frontier transfer through the coordinator for cold 6_2 U/V construction. All 18 columns and 72 matrix entries exactly matched saved results; worker restart restoration and an interrupted global-layer publication test passed. Nevertheless, a four-worker Mac run took 23.84 seconds against the saved 22.51-second fresh-process-plus-verification baseline with the same saved presentation, about 5.9% slower. Peak summed RSS rose from 1.31 to 1.68 GiB, about 28%. The prototype wrote 286.8 MiB of local peer-shuffle data. The historical baseline's separate 1.44-second projection-preparation cost must not be counted against a new run that simply reads that saved presentation. This remains experimental, not a default or an AWS deployment. Evidence: research/resident_62_20261018/comparison.json.


### 2026-10-18: concurrent resident trial needs an aggregate memory budget

The isolated 8_11 worker-owned trial restored U-left324 directly in83.30 seconds versus1010.31 seconds for central reconstruction. However, running its32 actors alongside the original main and right helper exhausted the trial's allowed aggregate headroom during event325. Its guard stopped only trial actors at209.27GiB shared cgroup usage; trial process-tree RSS was101.30GiB. No new event was committed. This does not show that the worker-owned method cannot fit alone, or establish its event speed or exact output equality. The prototype retains source, output and peer serialization data during a map; future trials need bounded streaming and a joint budget for the existing workloads, not just a worker count. Do not promote on restoration speed alone. Original324 and ordinary progress remained intact. Evidence: research/resident_811_20261018/outcome.json.

### 2026-10-18: backup scratch files and ignoring available swap

The first r8a attempt today ran without swap despite the user's instruction to use all available resources. That was an operator error: memory pressure stopped useful work without an available overflow buffer. Configure and verify a bounded swap allowance and Docker's matching memory-plus-swap limit before starting a memory-intensive run; adapt concurrency to avoid thrashing instead of treating swap as a replacement for RAM.

The final backup also indiscriminately included resident/shuffle trees, including abandoned partial event files. These are recomputable inter-worker transport, not resumable checkpoints. Including them inflated upload and restore work, while a serial restore wasted available concurrency. Exclude resident/shuffle and .jonesrec-ipc trees by default. Retain committed actor payloads, global/shard manifests, required source snapshots and inputs, and completed results. Verify the retained backup with bounded parallel file restoration plus exact checkpoint decoding before deleting EBS. For today's existing export, publish a derived immutable manifest excluding only known scratch paths; verify every retained file and all resumable checkpoint/result stores against that manifest.

### 2026-10-20: progress reporting and failures require continued recovery work

The user explicitly requires a live report every 11 minutes, including normal progress: U-left reduction p/32 durably saved, V-left reduction p/32 durably saved, exact matrices p/2, and annihilation certificate p/1. Count validated durable receipts and results separately from running or RAM-only task counters. Include current RAM and container limit, headroom and reserve, swap, paging and memory-pressure stalls, OOM events, CPU use, free disk, and time remaining. Label stale measurements clearly.

A failure report must initiate diagnosis and safe repair, not become the final action followed by silence. Inspect fresh process/container state, run logs, host journal, and S3 error/backup_error; identify the cause, test a bounded fix, and resume only from verified durable state within the authorized instance, scope, and absolute deadline. Preserve EBS and checkpoints. After two unsuccessful repairs for the same cause, or when IAM or a user decision blocks progress, stop unsafe retries and report the concrete blocker and required action while continuing the 11-minute monitoring reports. Do not disable monitoring merely because computation failed. Never extend the budget, launch a replacement, change identity/IAM, or resume mathematics after its deadline without explicit authorization. Completed backup and final shutdown may end monitoring only under the user's existing completion instructions.


### 2026-10-21: underuse of available TL/6j theorems

I treated a separate abstract skein quotient and its geometric interpretation as
prerequisites for binding the produced columns to the compiled diagrams. The
user had to remind me that the target is the existing native TL/6j algebra.
This was underuse of available theorems: I presented a missing composition as a
missing foundation and introduced an unnecessary dependency for the requested
algebraic result.

The correction was:

> You’re right. I was treating a separate abstract skein quotient as a prerequisite. I’ll use the existing native TL/6j evaluation as the target and continue binding the produced columns to the compiled diagrams in that algebra.

> The TL/6j target avoids the extra quotient interpretation. I’m adding a source-bound result that retains the accepted Morse instructions, recovers their compiled pieces, and proves each returned row is the corresponding native encircling column with the recorded framing.

The available results already included `Producer.Native.produced_compiled_cable`
and `Input.compile_source` in `lean/JonesRec/SkeinUV/ProducerNativeUV.lean`,
which connect successful production to native cable columns and recover the
compiled pieces from the original instructions. `Producer.Affine.Result.native`
and `native_output` in `lean/JonesRec/SkeinUV/AffineNativeUV.lean` already give
the common-chamber affine-to-native correspondence for all four source row
families. These should have been inspected and composed before proposing a new
semantic target.

The repair in `NativeColumnBinding.lean` and `AffineColumnBinding.lean` retains
the source compilation, identifies each actual returned row with its native
column, and exposes the recorded framing. Both modules compiled with clean
axiom audits. This establishes the algebraic binding; it does not by itself
discharge the separate geometric identification or handle-slide obligations.

Prevention rule: establish the intended target from the user's instructions,
read the strongest existing endpoint theorems and their assumptions, and reuse
them to prove the concrete source, index, and framing bindings. Do not demand a
new quotient, interpreter, or foundational interface unless the requested
conclusion actually requires it. Keep remaining geometric obligations distinct
from an already available TL/6j evaluation theorem.


### 2026-10-21: repeatedly treating adopted literature as unfinished proofs

After the user had explicitly accepted Lê's framed handle-slide theorem as a
literature input, I again listed the general slide relation as unfinished
"item 2." I also repeatedly described standard relative regular-neighborhood
and isotopy-extension results as if the user needed a new proof or an explicit
numerical deformation. This was another underuse of available theorems and a
failure to preserve the agreed trust boundary across turns.

Lê, *The Colored Jones Polynomial and the A-Polynomial of Knots*,
math/0407521v4 §§5.4–5.6.2, supplies the framed slide after handle attachment
with compatible endpoint framings. Bryant's relative regular-neighborhood
and isotopy results, together with the already adopted PL/tangle inputs,
supply the standard local topology. These are accepted external theorems,
not unfinished internal formalization tasks.

The repair is `lean/JonesRec/SkeinUV/LiteratureInputs.lean`: named, explicitly
trusted PL/Jordan/relative-topology inputs, an attachment-scoped Lê theorem,
and uniform exterior/framing consequences. `NativeUVLiterature.lean` applies
that accepted local theorem to the retained source identifications and then
to U/V assembly, rather than requesting a separate production `hslides`
proof. External axioms are identified in their audit; they must not be
reported as theorems proved from standard Lean axioms alone.

Prevention rule: distinguish three things in every status report: adopted
literature, kernel-checked consequences, and concrete source identifications.
Do not move an adopted theorem back into the task list. Do not replace a
source-identification task with a demand to reprove topology, add runtime
bands, or simulate a motion. Conversely, importing a general theorem does
not automatically identify arbitrary output arrays with its geometric
arguments; preserve the theorem's actual hypotheses and the source bindings.

### 2026-10-21: claiming a missing semantic map was only an omitted composition

I told the user the remaining shared-geometry-to-hslides gap was merely
instantiating the existing slide theorem and composing proved facts. Reading
its actual signature showed that `FramedHandleSlide.Literature` only stores
`right = left` for already interpreted operands. It contains no constructor
from checked geometry. Moreover, `Production.native` returns equalities with
native scalar contractions, while `hslides` uses a polynomial-to-attached-
module map. Those have different codomains. Matching polygon lists does not
supply that map or its evaluation theorem.

`SharedAttachment.lean` now fixes the local operands and the exterior maps to
one geometry record and proves the adopted local relation for its exact
polygon links, uniformly in the basis count. That removes independent local
operands and closing-map assumptions. It must not be reported as proving the
remaining evaluator-to-attached-model identity, or as an automatic derivation
of the production `hslides`. Never manufacture that identity by inserting the
computed slide rows as new relations and then call the resulting quotient a
geometric correctness proof.

Before calling a gap "just composition," compare the actual types of the
adjacent theorem endpoints and identify the function carrying values between
them. Distinguish the accepted geometric theorem, its concrete operands, and
the interpretation of computed values. Do not promise completion by composition
when the interpretation is not yet constructed.

### 2026-10-21: overlooking the existing meridian identification during reconstruction

I described production's univariate K[y] polynomial as potentially a faithful
reconstruction of the full pre-attachment handlebody skein module. The code
already merges b and bp, while that handlebody's skein algebra has distinct
meridians x and x'. Equal-color observations cannot distinguish x-x'.
`MeridianIdentification.diagonal_not_injective` now proves the obstruction.

The correct route uses Lê's §5.6.4 kernel result: the genuine attachment map
kills (x-x')S(H0), so it factors through the intermediate meridian-identified
module. Faithful character reconstruction belongs in that intermediate module.
This is a geometric relation already justified by the literature, not a
quotient by computed slide rows. Keep this meridian identification distinct
from localization and from the later slide reduction.

### 2026-10-21: treating the native diagram interpretation as new evidence

After fixing the target as native TL/6j, I still described `native_diagrams`
as an independent mathematical condition. For that target the typed source's
interpretation is the existing native contraction, so producer correctness
and character reconstruction derive the equality. Keep a compiled source
independent of output rows, prove compilation uniqueness, and apply those
existing theorems. Do not confuse this with instantiating an independently
chosen geometric quotient, and do not call dynamic Python code statically
typechecked merely because its corresponding Lean algorithm typechecks.


### 2026-10-21: overlooking certified Jones framing while discussing interpretation

I again mixed the generic framed-diagram interpretation with verification
against a particular knot name, handedness or preferred framing. A different
valid diagram with a different recorded framing is a different legitimate
target. The project already proves the Jones engine equals the categorical
Kauffman--Lins invariant with its precise normalization:
`TLCat.jonesP_eq_klJonesP_any` in `TL/KLJonesIndep.lean`.
`SkeinUV/JonesConvention.lean` now applies that theorem and permits every
additional integer framing. It is not a new literature assumption.

Use the existing calibration. Treat the general framed TL/skein and
attachment-kernel statements as the scoped literature inputs now recorded
in `SkeinUV/SkeinInterpretationLiterature.lean`. Keep external Python tuple
correspondence separate. Neither a familiar knot label nor a preferred
framing is required to state correctness for the valid supplied source.
Also keep the trust boundary honest: literature records state the accepted
mathematics; their presence does not itself prove a source-to-output identity
for the sparse program.


### 2026-10-21: storing an adopted theorem's conclusion as a new obligation

I represented Lê's meridian-kernel result by a `meridian_relation` argument,
then by a `TwoHandle.meridian_kernel` field. The latter only relocated the
same obligation. Lê's full attachment presentation is already accepted
literature. It now supplies `LePresentation`; `kernel_eq` and
`meridian_kernel` are derived from its quotient description, and the public
reconstruction and producer APIs use those consequences automatically.
Do not list this meridian-kernel consequence as unfinished again. Distinguish
the accepted full geometric presentation from its proved algebraic
consequences and from the separate source/implementation correspondence.


### 2026-10-21: calling the full sparse/network connection just an induction

I again described `cableColumns = Pieces.observation` as requiring only an
omitted program induction without inspecting every intervening endpoint.
`Serial.run_correct` was restricted to ordinary caps; the cable compiler
accepts arbitrary colours. Moreover, composing the serial halves does not
instantiate the fused tree family's diagonal Gram norm or identify its
marked-tree action with the literal boundary meridian word.

`CableCorrectness.lean` now closes the full cable serial induction and its
literal marked contraction, with automatic support and no semantic-equality
premises. This is a real part of the requested composition, but is not the
full fused `cableColumns` equality. Report the exact endpoint proved and do
not call the remaining tree-family instantiation already done merely because
its local algebraic identities exist. None of this makes the adopted TL/6j
or topology literature a new proof obligation.


### 2026-10-21: treating Lê's peripheral-to-Jones theorem as a new gap

After the empty-skein annihilation check was complete, I again listed the
passage to the colored-Jones recurrence as a separate theorem still needing
proof. Lê, math/0407521v4 §4.4 Proposition 4.3, already supplies the inclusion
of the quantum peripheral ideal into the recurrence ideal, through the
gluing pairing and the orthogonal ideal. Section 4.5 treats the corresponding
ideal extension. This belongs with the explicitly adopted literature inputs.
It must not be confused with the already kernel-proved Jones-engine framing
calibration in `JonesConvention.lean`.

`PeripheralRecurrenceLiterature.lean` now records that scoped literature input
for the genuine geometric peripheral representation. It composes with the
empty-skein checker through a coordinate map that preserves the empty skein
and forward action. `Instances/TrefoilJones.lean` applies it to stored revision
335. No fresh per-operator pairing identity, guessed recurrence, or zero
residual hypothesis is required. The source geometry/coordinate identification
remains the agreed boundary; this imported theorem is not a statement about
arbitrary matrices or arbitrary sequences. Its literature record remains an
explicit external mathematical input, not a proof from Lean's axioms alone.

### 2026-10-21: confusing producer coverage with correctness

I introduced an additional “admissibility boundary” without first checking
which prerequisites follow from the construction. I then proposed universal
successful production for every geometrically valid diagram, which is stronger
than the user's requested scope. Both moves obscured the distinction between
correctness of produced results and the range of presentations the current
symbolic backend supports.

The user corrected the two examples I had offered:

* A chosen nongeneric projection is not a new mathematical obstruction.
  Existence of a generic projection is covered by the adopted PL theory;
  the implementation searches for an appropriate projection. Do not list
  this already accepted existence theorem as an unfinished proof obligation.
* A request involving two nonconstant symbolic input colors may be rejected
  as an unsupported presentation. That does not invalidate a result produced
  from another supported diagram of the same knot. We do not need to prove
  that every diagram is supported, or even that every knot has a supported
  diagram. If no supported presentation is available for a knot, report that
  the current algorithm cannot produce D for that knot.

The requested scope is finite termination and correctness of production on
supported valid presentations, with explicit rejection of unsupported ones.
Finite termination of a generic-projection search should use its specified
search and the adopted existence result, rather than treating a failed fixed
projection as a counterexample. Do not silently substitute a universal
coverage theorem for this scope, or manufacture new geometric hypotheses
from implementation restrictions.

Prevention rule: check that the construction supplies its prerequisites before
introducing another admissibility assumption. Separate (1) adopted geometric
existence results, (2) invariants established by the construction, (3) explicit
backend support restrictions, and (4) correctness of the result actually
produced. None of the first three licenses an incorrect result; an explicit
unsupported outcome is compatible with sound certification.

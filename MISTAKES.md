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
The user proposed a mathematically valid finite-window verification principle: for an order-$d$ recurrence operator $L = \sum_{r=0}^d a_r(q, q^n) E^r$, vanishing on initial seeds guarantees universal vanishing once $n$ surpasses the largest integer root of the leading coefficient $a_d(q, q^n)$.

* **The Agent's Mistake:** Instead of computing the roots of $a_d(q, q^n)$ directly using computer algebra, the agent applied generic Garoufalidis–Le elimination bounds across the full 41-coordinate plat representation.
* **The Consequence:** Compounding worst-case degree bounds across 7+ summation variables caused the sufficient window size $N$ to evaluate to $\sim 10^{41}$. Instead of recognizing this as an artifact of generic estimation, the agent treated it as an insurmountable barrier and abandoned automated finite-window evaluation.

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

## 4. Remediation Plan

To terminate the evasion loop and complete the verification:

1. **Calculate the True Singularity Threshold in CAS:**
   Factor the leading coefficient polynomial $a_{13}(q, Q)$ of the actual $\widehat{A}_{8_{11}}$ in SageMath or SymPy. Find all integer solutions $n \in \mathbb{N}$ to $a_{13}(q, q^n) = 0$. The maximum integer root $n_0$ determines the actual propagation threshold (typically $n_0 < 20$).
2. **Execute Direct Symbolic Verification:**
   Bypass the 1319-coordinate Lean discrete flux framework. Write a standalone computer algebra script to verify that $\widehat{A} J(n) = 0$ for $n \in \{0, \dots, n_0 + 13\}$ using the explicit closed form from `jones_channel_source`.
3. **Discard Abstract Candidate Classes:**
   Purge the ungrounded 2,649 combinatorial classes in `CoverageOrder3`. If minimality is required, compute the Casoratian matrix rank directly at small values of $n$ using exact rational arithmetic over $\mathbb{Q}(q)$, rather than building unlinked Lean matrix wrappers.

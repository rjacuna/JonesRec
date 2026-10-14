# Python and Mathematica plan for minimality certification

Developed 14 October 2026. The initial targets are the exact annihilator revisions already certified for 3_1 through 6_1. Python orchestrates arithmetic, reconstruction, and certificate checks; Mathematica supplies qHyper. This plan proposes implementation work, rather than claiming that the routine already exists.

## Mathematical contract

Use E f(n)=f(n+1), Q f(n)=q^n f(n), and EQ=qQE. Write the input as

\[
 P=\sum_{i=0}^r p_i(q,Q)E^i.
\]

Work over the rational-function field in q and Q, with q transcendental. Require nonzero leading and trailing coefficients. If the lowest nonzero shift is v, normalize on the left by E^{-v}, shifting coefficient arguments to q^{-v}Q and recording the adjusted starting index.

The input package contains the exact coefficients, their immutable operator revision, the sequence convention, its annihilation certificate, and a nonzero-germ witness. A smaller minimal annihilator must be a right factor of P. The routine returns a minimality certificate, a certified smaller annihilator, or a precise unresolved obligation.

Four corrections govern the algorithm:

1. **Exterior powers are sufficient.** The relevant dimensions are binomial(r,k), not r^k as for full tensor powers. The exterior construction is a quotient of a tensor construction, but full tensor powers waste work.
2. **qHyper naturally detects right factors.** A q-hypergeometric solution gives E-a(q,Q) as a right factor. Left factors are obtained by applying it to an adjoint and translating back. An existing left-factor wrapper may already implement this translation; verify its convention rather than applying the adjoint twice.
3. **The reconstructed operator must annihilate all k-fold Casoratians of solutions of P.** A fit to one determinant sequence, or just the Jones sequence, does not establish the required universal implication.
4. **The implication is one-way.** An order-k right factor forces a degree-one right factor of the Casoratian annihilator. A surviving degree-one factor does not automatically reconstruct a genuine order-k factor; decomposability and exact division must be checked.

Garoufalidis–Koutschan Proposition 4.3 and Theorem 4.8 give the specialization and exterior-factor implications used here. Their section 7 explains that a certified common annihilator of the relevant Casoratians suffices for exclusion: it need not be minimal if it has no linear right factors. [Garoufalidis and Koutschan, 2013](https://arxiv.org/abs/1211.6020). The qHyper interface is listed by the [RISC software portal](https://portal.risc.jku.at/research/combinat/software).

## The measured starting schedule

An exact Sage factorization of the receipt-bound operators over the rational-function field in Q gives:

| Knot | Revision | Order r | Positive factor degrees at q=1 | Possible proper factor orders |
|---|---:|---:|---|---|
| 3_1 | 335 | 2 | 1, 1 | 1 |
| 4_1 | 336 | 3 | 1, 2 | 1, 2 |
| 5_1 | 334 | 2 | 1, 1 | 1 |
| 5_2 | 342 | 4 | 1, 3 | 1, 3 |
| 6_1 | 340 | 5 | 1, 4 | 1, 4 |

All five pass the endpoint-survival check at q=1. The full factors, input receipt hashes, and revisions are in [specialization_schedule.json](specialization_schedule.json). This is a new classical-factorization calculation; it is not a fresh replay of the annihilation certificates or a minimality proof.

Consequently, the initial five cases need direct first-order searches and adjoint first-order searches, with factor-family and sequence tests. They need no new higher Casoratian operator unless a chosen reduction introduces a different problem. The general CRT machinery should be developed against a planted operator requiring an intermediate order, rather than forced into these easier pilots.

## Stage one binds inputs and applies the classical filter

Load a specific operator revision from its annihilation receipt. Do not use the store's current `best` selection as a substitute for this binding. Preserve the coefficient table, receipt hash, index origin, and geometric input scope. The stored A operator acts on J(n+1); convert that convention explicitly when displaying it on J(n).

Clear rational denominators and Laurent units in a recorded normalization. Divide out the common q-1 valuation. Check that the leading and trailing coefficients survive. Factor P(1,Q,E) over the rational-function field in Q, retaining multiplicity and ignoring Q-only units.

If its positive-order part is irreducible and the hypotheses hold, return `minimal_via_classical_irreducibility` using the input annihilation and nonzero-germ proofs. Otherwise form S, the positive subset sums of factor degrees strictly below r. If the endpoint condition fails, retain every order 1,...,r-1 until another valid argument removes it. Never use a dropped-order specialization to restrict S.

The q=1 limit keeps Q independent. It is not obtained by first specializing the sequence and replacing q^n by 1.

## Stage two runs the inexpensive qHyper jobs

Run qHyper on P to find degree-one right factors and on the adjoint of P to find degree-one left factors. Store a complete solution-class description, not just one factor per basis vector. Verify every returned factor identity by exact Python-side Ore multiplication or division.

For implementation, define the formal adjoint by reversing products, fixing q and Q, and replacing E by E inverse. Then clear negative E powers with an explicitly recorded unit. Test factor translation on planted nonsymmetric products with nonconstant Q coefficients. Reversal of the coefficient list is not the adjoint.

For every direct first-order right-factor family, test the entire class against the actual sequence with certified residual windows. Reject annihilation only with a nonzero-germ witness.

For a left factor X, compute its right cofactor B from P=X B. Test B on the actual sequence with a singularity-safe residual argument. If B annihilates the sequence, accept it as a reduction, transport the annihilation proof, and restart at stage one. If it does not, retain that nonzero-germ certificate. A search over a parameter family must settle every member, rather than testing only its basis representatives.

For the five initial knots, completeness of these direct and adjoint searches, together with the sequence tests, settles every order in S. Finding a left factor does not establish nonminimality: its right cofactor may fail to annihilate J.

## Stage three selects only the necessary exterior problems

For each unresolved k in S, schedule a universal k-fold Casoratian annihilator of P. Its order is at most binomial(r,k). Reuse P itself for k=1 and the adjoint factor search for k=r-1.

When k is large, an alternative is the (r-k)-fold problem for the adjoint. A factorization P=T B with order(B)=k gives an adjoint right factor corresponding to T of order r-k. The anti-automorphism and normalization identities must establish this correspondence; do not identify the two scalar exterior operators by coefficient reversal.

A useful optional reduction is already formalized in `Ore/ExtPow.lean`: if P=X B, order(X)=1, and Bf is a nonzero germ, then a smaller annihilating right factor of P of order m>=2 forces a right factor of B of order m-1. Schedule that smaller exterior problem when its estimated cost is lower. It proves sequence-specific exclusions, not necessarily irreducibility of P.

Rank work by exterior dimension, estimated rational-function degrees, and measured qHyper cost. Cache identical jobs by normalized operator hash, k, field, and adjoint convention. If a cheap modular curvature certificate already excludes an order, skip its reconstruction and qHyper jobs.

## Stage four computes universal Casoratian data modulo primes

Use a black-box evaluator rather than expanding an entire symbolic exterior matrix. At a prime p, choose q=g and an independent starting coordinate Q=z. Reject zero parameters, orbit collisions within the required length, vanishing input leading coefficients, and denominator poles. Require the multiplicative order of g to exceed the sampled orbit length. These finite-field choices are evaluation devices, not a change to a root-of-unity minimality problem.

Let u_t be the row expressing the t-th shifted solution value in terms of the initial values f(0),...,f(r-1). Start with the r standard basis rows and extend them using the input recurrence evaluated along Q=z,gz,g^2z,... . For every k-subset I of the r initial coordinates, compute

\[
 V_t(I)=\det\bigl(u_{t+a}(i)\bigr)_{0\le a<k,\;i\in I}.
\]

These binomial(r,k) determinants describe the shifted Casoratian for every initial k-dimensional solution family by Cauchy–Binet. This supplies the universal data missing from a fit to one chosen determinant sequence.

Find the earliest generic dependence among V_0,V_1,... at several independent modular points. For fixed sample parameters this is finite-field row linear algebra. Normalize the final coefficient to one and record the pivot/rank profile. Reject samples with smaller exceptional rank or incompatible profiles.

Use projections or a few randomly chosen solution tuples to discover likely order and support cheaply, but reconstruct and verify the final relation on every required coordinate. Projections are not final certificates. Independent primes and parameter samples are the natural parallel work units; keep Mathematica kernels few and persistent.

## Stage five interpolates and reconstructs the operator

The dependence coefficients are rational functions of q and Q. At each prime, first interpolate them in Q for several values of g, then interpolate in q, or use a multivariate rational interpolation backend if its measured cost is better. Fix the monic operator normalization before collecting samples. Normalize the common numerator/denominator representation consistently across primes.

Use dense interpolation for the small pilots and sparse support discovery when measurements justify it. A support inferred only at q=1 can miss terms divisible by q-1 and must not constrain the generic reconstruction.

Combine matching modular coefficient tables by integer CRT and perform rational reconstruction. New primes test support and height stability; withheld evaluation points reject bad candidates cheaply. If a candidate fails, retain existing samples, expand the support or prime set, and continue. Never restart expensive work unnecessarily.

Produce

\[
 W_k=\sum_{t=0}^s w_t(q,Q)E^t
\]

along with a universal identity

\[
 \sum_{t=0}^s w_t(q,Q)V_t(I)=0
 \quad\text{for every k-subset I}.
\]

This identity, not agreement on held-out samples, certifies that W_k annihilates every required Casoratian. A minimal W_k is preferable for speed and fewer spurious factors, but exact common annihilation is the necessary proof obligation.

Initially verify the identities exactly over rational functions using fraction-free polynomial arithmetic and the row/minor construction. If this becomes the bottleneck, introduce a separate deterministic modular identity certificate: proved degree and integer coefficient-height bounds, complete unisolvent evaluation grids, and a prime product exceeding twice the coefficient bound after denominators are cleared. A few extra primes without those bounds remain probabilistic checks.

## Stage six applies qHyper and resolves surviving classes

Send the exactly verified W_k to Mathematica and request all degree-one right-factor classes. If the existing adapter exposes left factors, apply it to the appropriate adjoint and verify the translation. Do not infer right-factor absence from a left-factor search on W_k itself.

If no degree-one right factor exists, exclude order k. If classes survive:

1. Compute all rational lifts satisfying C_k v=a sigma(v), normalized to consecutive Casoratian coordinate one, for every member of each ratio family. A noncyclic or incomplete rational-system solve leaves the class open.
2. Enforce Plücker decomposability and invariance; handle the full parameter space.
3. Reconstruct candidate order-k right factors of P and verify exact division.
4. Test each genuine factor against the actual sequence using certified residual windows.
5. Accept an annihilating proper factor as a reduction and restart. Exclude a class only after all its possibilities have been addressed.

Spurious classes can arise from exterior geometry or an unnecessarily large W_k. If W_k was not minimal, reconstructing its minimal universal annihilator may be cheaper than resolving those additional classes. If a class cannot be completely resolved, report it as open.

Keep the coefficient field explicit. Absence of factors over a larger constant field is a stronger exclusion; a factor found only after extending constants is not automatically a smaller rational-coefficient Jones recurrence.

## Python and Mathematica responsibilities

| Component | Responsibility |
|---|---|
| Python orchestrator | Immutable inputs, work graph, checkpoints, caches, scheduling, time and memory limits |
| Python arithmetic workers | Modular solution rows and minors, finite-field linear algebra, interpolation, CRT, rational reconstruction |
| Exact arithmetic backend | Polynomial and rational-function identities, adjoints, Ore division, classical factorization; use FLINT bindings where suitable and Sage as an initial exact backend |
| Persistent Mathematica worker | Load qHyper once, run bounded jobs, return complete classes and explicit completion status |
| Independent verifier | Check arithmetic witnesses, factor identities, residual windows, class coverage, and final theorem assembly |

Use structured coefficient lists for exchange: term records specify integer coefficient and q,Q,E exponents. Rational functions use numerator and denominator records. Build Mathematica expressions from these records; do not use arbitrary text evaluation. Record package hashes, versions, rational-function field, timeout status, messages, and full returned class data.

A timeout, aborted evaluation, conditional result, or unevaluated expression is `open`, never an empty factor list. Positive qHyper factors can be independently checked by division. A negative qHyper conclusion relies on the completeness of the exact algorithm and implementation; division checks alone cannot verify it. The initial practical assurance level is exact arithmetic plus a trusted, recorded complete qHyper run. Independent checking of negative results requires enumerated local classes and bounds or another complete exclusion certificate, using the project's existing system machinery.

## Milestones and acceptance criteria

1. **Adapter and input contract.** Locate the installed qHyper entry point; test left/right translation, nonconstant coefficients, parameter families, and timeouts. Bind the five supplied annihilation receipts. No reconstruction is needed here.
2. **Complete the five starting cases.** Apply their measured admissible-order schedule. Produce exact factor identities, complete class treatment, and singularity-safe sequence tests. Integrate annihilation receipts into a new result assembler rather than weakening the old conservative status helper.
3. **Validate the modular Casoratian engine.** Use planted reducible operators and a specialization with an intermediate admissible order. Compare against exact symbolic exterior calculations only on small examples. Altered minors, shifts, reconstructed coefficients, and factor orientations must fail verification.
4. **CRT and exact universal verification.** Reconstruct W_k with repeatable normalization and check every universal identity. Test unlucky points, rank drops, bad primes, and changing support.
5. **Full enhanced GK workflow.** Connect qHyper, surviving-class resolution, certified reductions, and restart logic. Cache verified results across runs.
6. **Optimize from measurements.** Track modular sample generation, interpolation, CRT, exact verification, and qHyper separately. Optimize the dominant stage; CRT does not by itself make qHyper or exact verification faster.

The result records `annihilation_verified`, the exact admissible orders, every exclusion or surviving family, any reduction chain, the checking assurance level, and `minimality_verified`. Partial class coverage remains an explicit open result. The first benchmark target is completion of the five small cases, followed by a higher-order case that actually needs the reconstructed Casoratian stage.

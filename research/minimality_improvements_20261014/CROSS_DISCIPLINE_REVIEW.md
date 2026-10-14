# Independent mathematics, computer science, and architecture review

Reviewed 14 October 2026. Read-only audit of the current implementation, the relevant NOTES entries, Git history through `13cd5ab8`, the earlier independent mathematical audit, and the annihilation/reconstruction code. No stopped figure-eight search was resumed and no large-knot computation was launched. This report proposes changes and incorporates the separate benchmark workstream's small-example receipt. The timings establish results only for those synthetic operations; they do not establish a generic factorization or knot-minimality speedup.

Use E for forward shift and Q for multiplication by the index q-power, with EQ=qQE. Old `aj/certify_minimal.py` and `aj/ore_patch.py` use an internal Q for the shift and x for the index variable: their shift maps to E, and their x maps to Q here.

The main missed opportunity is a certified numeric-q specialization backend, followed by reuse of the annihilation certifier's exact polynomial arithmetic and symbolic-prime CRT infrastructure. CRT does not by itself replace complete factor search. The current `minimality/` package does not call ore_algebra factorization: it reconstructs universal Casoratian annihilators by CRT, then uses Mathematica qHyper for first-order factor search. Replacing ore_algebra in the older pipeline and speeding up the current qHyper bottleneck are different objectives.

## Prioritized findings

| Priority | Finding | Concrete change | Mathematical/engineering condition |
|---|---|---|---|
| P1 | The second CRT prime exceeds the installed multivariate-GCD backend limit and can crash interpolation. | Generate descending primes below 2^29 and add a nonconstant-denominator multi-prime regression. | Confirmed at the actual `interpolate` entry point; constant-polynomial height tests do not cover this. |
| P1 | The existing numeric specialization route was omitted from the new pipeline. | Adapt the q=2,3,5 backend in `aj/certify_minimal.py` with the exact patched factor finder, current annihilation replay, and current whole-family residual decisions. Run as a cheap exclusion route before generic qHyper. | Prove and record Gauss endpoint hypotheses at q=g; one successful specialized minimality proof suffices. Specialized positive factors do not prove generic reduction. |
| P1 | Current generic arithmetic loses to the existing exact monomial-shift backend on all three measured small division cases. | Reuse the optimized exact shift and denominator-cleared verification first; retain symbolic-prime CRT as a profiled optional backend for larger inputs. Keep quotient reconstruction separate from factor discovery/exclusion. | Accept only exact P=T B+S with ord(S)<ord(B). Small CRT timings do not support making CRT the default. |
| P1 | Open results prevent alternative routes. | Replace order-key existence checks at `pipeline.py:42,83` with per-route state and skip only a proved exclusion or actual reduction. | Current behavior is conservative but incomplete. For an order-two input, an open direct search suppresses the adjoint route for that same order. |
| P1 | One bounded CAS failure disables later jobs. | Restart the worker lazily after a timeout/failure; retain separate attempts as events. | `QHyper.search` closes the kernel on timeout, while the CLI shares one worker across all inputs. Later inputs otherwise return `worker unavailable` without a search. This affects diagnostic coverage, not proof soundness. |
| P2 | Exact universal verification rebuilds many rational determinants and runs more than once. | Port primitive polynomial rows plus one scalar gauge, cache universal rows, and checkpoint exact coordinate checks. | Replay initial binding, every semilinear link, and final full-coordinate dependence. Never replace this with a fit to one sequence. |
| P2 | Dense square-box interpolation scales poorly. | Independent degree axes, sparse supports, coefficientwise or shared-denominator alternatives, and a symbolic-prime nullspace backend. Benchmark before choosing defaults. | Sparse supports and probes are discovery only. Every result still needs exact universal identity. |
| P2 | Every cyclic ratio rebuilds observability and the compound matrix. | Cache observability rank/factorization and exterior action by operator and k. Exploit companion-matrix sparsity. | Cache must bind normalized operator, coefficient field, sigma, and source version. |
| P2 | Exterior parameter families remain open even when the observation is cyclic. | Lift the entire scalar basis linearly; solve decomposability and sequence conditions over constants. | Testing basis members individually cannot exclude mixtures. This is a completeness project, not an arbitrary degree ansatz. |
| P2 | Provenance of the new proof packet is narrower than the reused checker dependencies. | Archive source bytes and record transitive checker hashes, Sage/Python versions, and certificate schema/backend versions. | `minimality/storage.py::manifest` covers top-level minimality Python/Wolfram sources; annihilation replay result carries receipt hash/scope but not its current checker manifest. Replaying today is useful but differs from reproducible historical proof provenance. |
| P2 | The top exterior power unnecessarily enters adaptive interpolation. | For k=r, return the order-one determinant equation E-(-1)^r p0/pr after exact universal verification. | This follows from the determinant of the companion transition; record it as an exact formula, not a sample-based guess. |

No new false-positive acceptance condition was identified in this audit. The previous cofactor shortcut correction is present. The principal remaining mathematical trust boundary is the completeness of the recorded CAS factor finder, not CRT reconstruction. The findings above primarily affect speed, completion, and reproducibility.

## Verified interpolation backend failure

An additional direct installed-backend probe found an actual completion bug, not merely a possible optimization. `casoratian.build` starts at p=536870909 and calls `next_prime`, so its second image uses p=536870923 > 2^29. `interpolate` calls multivariate polynomial GCD to remove the common projective gauge. On this installed Sage backend, nonconstant multivariate polynomial GCD over such a prime raises `NotImplementedError`. The existing annihilation orbit solver explicitly rejects primes above 2^29, and its division CRT driver descends through primes.

The retained `probe_prime_gcd.py` calls the actual interpolation routine on exact rational sample data with numerator qQ+2 and denominator q+Q, within support (1,1). Output:

```text
536870909 interpolate succeeds 1
536870923 NotImplementedError GCD of multivariate polynomials over prime fields with characteristic > 2^29 is not implemented.
```

Independent direct GCD probes also failed at 2147483647,2147483629,1073741827. Descending good primes below 2^29 avoids this known backend restriction. A high-coefficient-height Casoratian requiring several primes and a genuinely nonconstant common denominator is the appropriate regression; constant-polynomial GCD shortcuts can hide the defect. This exception cannot create a false certificate, but it prevents the advertised adaptive reconstruction from completing on affected inputs.

## Measured small-example conclusion

The initial separate benchmark receipt `benchmark_receipt_c92b877d7287d737.json` records three repetitions with one worker on macOS, Sage 10.9.beta7, and exact result checks. Median timings in milliseconds:

| Known-divisor case | Current minimality exact division | Existing optimized exact shift | ore_algebra quotient/remainder | Cold CRT including mandatory product check |
|---|---:|---:|---:|---:|
| Polynomial, zero remainder | 16.89 | 0.30 | 1.70 | 13.22 |
| Rational, nonzero remainder | 16.57 | 0.70 | 4.14 | 14.02 |
| Rational, high coefficient height | 15.89 | 0.58 | 3.95 | 53.42 |

The optimized exact backend wins all three measured comparisons, including the high-height case requiring five CRT images. CRT marginally improves upon the current substitution-heavy implementation in the first two cases but loses to the existing optimized exact arithmetic in every case. Therefore prioritize monomial-shift reuse and cleared-denominator checks before selecting CRT by default. Keep CRT available for the larger symbolic regimes that motivated 8_11, with a measured crossover rule rather than an assumed speedup.

The same receipt reports universal Casoratian construction: after warmup, exact dependence takes about 27 ms versus 44.6 ms cold CRT for the constant order-three/k=2 case; the q-dependent order-two/k=2 case takes about 13.6 ms exact versus 62.1 ms CRT. The latter is a *top exterior* example, for which no solve or CRT is mathematically needed: if r=order(P), the full Casoratian C satisfies E C = det(A) C = (-1)^r p0/pr C. Construct W=[-(-1)^r p0/pr,1] and run the existing exact universal checker before acceptance. This shortcut is a low-risk improvement to the general API, although current minimality jobs normally need only proper exterior powers.

The recorded patched q=2 unknown-first-order search is roughly 6.9 ms after warmup on its small synthetic example; positive factors are verified. This supports investigating the numeric specialization backend, but it is not a comparison with a timed qHyper search or a proof that every actual knot search will finish quickly. No live 4_1 or large-knot search was run.

## Final matched symbolic-prime comparison

The final evaluated-grid and division receipt is `benchmark_receipt_e45dc61ed746d82c.json`; the complementary symbolic-prime receipt is `symbolic_crt_receipt_af556ffbc867e7b4.json`, explained in `SYMBOLIC_CRT_BENCHMARK_REVIEW.md`. These distinguish parameter-symbolic CRT from the evaluated-grid builder.

For the same q-dependent order-three/k=2 universal dependence, all methods include mandatory characteristic-zero universal verification:

| Method | Verified runtime |
|---|---:|
| Current exact baseline | 24.94 ms median |
| Exact monomial arithmetic | 12.94 ms median |
| GF(p)(q,Q) symbolic dependence plus CRT, durable cold | 15.05 ms median |
| GF(p)(q,Q) symbolic dependence plus CRT, memory cold | 13.15 ms median |
| Current evaluated-grid interpolation, durable cold | 2332.48 ms, one trial |
| Current evaluated-grid interpolation, memory cold | 1855.42 ms, one trial |

The strongest reusable reconstruction candidate is therefore the annihilation certifier's *parameter-symbolic* finite-field dependence calculation, with normalized coefficient lifting and exact original-coordinate replay. It avoids dense bivariate interpolation and roughly matches optimized exact arithmetic on this example. Exact monomial arithmetic slightly wins the q-dependent matched comparison. All symbolic trials succeeded with one prime; this measures modular kernel/lifting overhead rather than a substantial multi-prime CRT workload. The large evaluated/symbolic gap justifies an implementation experiment, not a universal claim that CRT is faster.

The final division receipt includes a memory cache to isolate persistence overhead. Optimized exact arithmetic remains fastest: medians 0.26,0.62,0.60 ms for the polynomial, rational nonzero-remainder, and high-height cases. Corresponding memory CRT is 0.74,1.32,4.31 ms, and durable CRT is 13.06,13.38,54.12 ms. Retain immutable production persistence; these measurements indicate both transaction overhead and an arithmetic gap, and favor optimized exact division before a CRT default.

These are small synthetic comparisons. They neither replace complete unknown-factor search nor establish completion times for actual knot minimality. Retain adaptive prime growth, exceptional cohorts, source-bound caches, and descending primes below the verified 2^29 multivariate-GCD limit.

## Numeric specialization transfer

Let P be the certified ordinary operator over QQ(q,Q), with sigma(Q)=qQ. For g in {2,3,5}, use the (q-g)-adic Gauss valuation on QQ(Q)(q). Divide by common content so every coefficient is regular at q=g and has nonnegative valuation. Require both endpoint valuations to attain the minimum, with nonzero residues. Sigma preserves this valuation and induces sigma_g(Q)=gQ on the residue field. Since the skew residue polynomial ring is a domain, the valuation is additive under Ore products. Endpoint horizontality then forces every generic factor's endpoints to survive, so a proper generic factor specializes with the same E-order.

If a generic right factor G annihilates the actual Jones sequence, clear its rational denominators and its (q-g) content. Each Jones value is a Laurent polynomial in q. Specializing its exact annihilation identities gives G_g J_g=0 away from coefficient poles. Because g>1, a nonzero polynomial in Q has only finitely many roots among Q=g^n; this supplies the germ statement. A successful certified proof that P_g is minimal for J_g excludes all proper generic annihilating factors of P.

A specialized factor annihilating J_g is only an obstruction to that particular exclusion route. It may exist only at that fiber and cannot be returned as a generic reduction of P. Proceed to another good g or generic reconstruction/search. Reject bad endpoints, a zero specialized sequence germ, or a backend outside its certified scope. Orders may be excluded at different good g values if each transfer theorem is recorded.

`aj/ore_patch.py` pins ore_algebra 0.5 and source signatures/hashes. Its documented fixes address twisted Newton-edge polynomials, gamma-aware local-type merging, and rank-based pruning. It explicitly refuses q outside {2,3,5}; known failures at -2,1/2,3/2 are documented. The randomized tests support the patch but are not a machine-checked completeness theorem. Record patched factor search as a trusted backend, exactly as the current qHyper completeness step is trusted. Normalize and merge whole families; check every positive factor by exact division. The old script conservatively refuses some families and does not independently certify all-index annihilation, so adapting its arithmetic is preferable to invoking it wholesale.

Numerical specialization requires an explicit arithmetic context: coefficient ring QQ(Q), constants QQ, sigma(Q)=gQ, and exact last-root tests for Q=g^n. Do not mutate module-global q in the existing QQ(q,Q) implementation. The current rational coboundary routine and symbolic regularity rule need corresponding numeric versions.

## What the 8_11 unboiling comparison actually establishes

NOTES section 13.12 specifies a unique division problem P=R A+S with a fixed A. For good prime reductions, its finite Ore arithmetic commutes with reduction. Its quotient and remainder have a uniquely aligned meaning across primes, unlike factors of P selected independently by a factorization algorithm.

`ore_crt_division.py` preserves both q and the index variable symbolically over GF(p); `annihilation_division_crt.py` groups normalized denominator profiles into compatible cohorts, reconstructs every quotient/remainder coefficient, and checks the exact characteristic-zero product after denominator clearing. This is a suitable replacement for expensive *known-divisor division*. It is not evidence that modular *factorization* is faster, nor that a negative modular factor search proves generic irreducibility.

The historical q=2 and q=3 quotient images had different degree profiles; keeping the same prime confirmed that the q=2 degree drop was fiber-specific. Prime CRT at q=2 produces the q=2 quotient, not a generic q quotient. Interpolation in q or symbolic-q prime arithmetic is essential. Scalar Q evaluation is not an Ore homomorphism: apply sigma shifts before evaluating an identity.

Arbitrary factors require a canonical branch or additional lifting data. Distinct generic factors can coalesce or new factors can appear modulo p or at q=g. Stable order/support alone does not align branches. Positive reconstructed B can be accepted by exact right division and a certified sequence residual; exhaustive factor exclusion still needs a complete theorem-backed search. An exterior universal Casoratian avoids factor-branch alignment for the reconstructed *annihilator*, but its qHyper stage remains necessary.

## Reusable annihilation-certifier architecture

1. `annihilation_checks.py::orbit_rows` represents each row by primitive polynomial coordinates and one rational scalar scale. It verifies initial observation, every sigma transition, and the full dependence. Reuse this form for universal solution or exterior observation rows to avoid distributing a growing common denominator throughout vectors.
2. `annihilation_orbit_crt.py` solves in GF(p)(u,s), uses probes only to choose independent coordinate rows, falls back to symbolic row selection when probes all land on rank-drop loci, checks the full modular residual, and reconstructs with exact original-coordinate replay. A parallel backend for universal Casoratians can follow this template with q,Q instead of u,s. It trades many scalar interpolations for symbolic finite-field algebra; which wins depends on support and dimension.
3. `annihilation_division_crt.py::compatible_cohorts` retains all normalization cohorts. The new Casoratian code keeps a single preferred rank/pivot profile; this is safe because the final identity is exact, but a cohort registry could avoid discarded useful work and make exceptional-prime diagnoses explicit.
4. `exact_product_with_remainder` clears denominators once per coefficient and checks polynomial sums. This can replace repeated rational running sums in `algebra.product`, final quotient verification, and universal dependence checks.
5. `annihilation_checks.py::milestone` and `preserve_sources` implement append-only checked milestones and source snapshots. The new package currently persists samples but recomputes interpolation tables and universal checks on resume. Persist per-prime interpolants, CRT cohorts, and exact coordinate milestones separately from timing events.
6. Existing `parallel_backend.py`, progress reporting, and resource supervision provide bounded concurrency and safe checkpoints. Independent primes and independent exact coordinate checks parallelize naturally. Do not add fixed production degree/time/state caps or assume parallelism pays for small inputs.

Maintain the separate top-level package unless a shared low-level arithmetic layer is intentionally versioned: importing changing production Python sources directly can affect source manifests and running checkpoint identities. A new shared layer should bind its exact schema and sources in both consumers.

## Small benchmark matrix

Measure end-to-end wall time and peak memory, warm/cold startup separately, number of prime images/probes, support, coefficient height, and final exact-check time. Save arithmetic results separately from append-only observations. Every route must reproduce the same normalized exact result.

- Constant-coefficient factored operators of orders 2–5: direct exact division versus symbolic-prime CRT division. Expect CRT overhead to lose on the smallest cases.
- q-dependent rational examples with deliberately growing coefficient height and denominator degree: direct known-divisor division versus symbolic-prime CRT; both zero and nonzero remainders. Include an exceptional first prime and a denominator-profile drop.
- Universal exterior operators for P=lclm(E-2Q,E-3Q,E-5Q), k=2: direct rational nullspace, current bivariate samples/interpolation/CRT, symbolic-prime nullspace/CRT. Include exact universal verification in all timings; the output is [-900 q^9 Q^6,300 q^8 Q^4,-31 q^5 Q^2,1].
- Order-4/5 engineered examples with anisotropic q,Q degree and sparse support: measure square box against anisotropic and sparse discovery, and record full-coordinate checks.
- Whole first-order families: E-polynomials with solutions h, Qh, Q^2h, and mixtures. Compare qHyper versus patched numeric-q factor search on the same specialization. Test direct and adjoint orientations and make empty-answer completeness explicit.
- Existing trefoil/cinquefoil inputs may provide realistic small receipts after annihilation replay. Use separately authorized knots only; do not restart the stopped 4_1 process or include 8_11 as a live benchmark.

Conclude a speedup only for measured regimes. In particular, a faster positive candidate reconstruction is not a faster complete minimality proof if factor exclusion dominates or if an exterior family remains open.

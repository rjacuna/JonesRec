# Recommended implementation order after the review

This is a proposed work sequence, not a record of implemented changes. It is
based on the independent cross-disciplinary audit and the small benchmark
receipts. E is forward shift, Q is index q-power multiplication, EQ=qQE.

1. **Repair the discovered completion failures.** First change CRT primes to
   descend below Sage's multivariate-GCD characteristic limit. The current
   second prime already exceeds 2^29 and crashes nonconstant-denominator
   interpolation. Add a multi-prime, high-height rational-denominator regression.
   Store outcomes by proof route,
   not merely by order. An open direct search must permit an adjoint or
   specialization route. A failed CAS process must permit a new independent
   attempt for later inputs. Cache only complete negative searches or exactly
   checked positive artifacts, and retain interruption/timeout events. Cover
   these with small test workers; no knot computation is needed.
2. **Reuse the optimized exact arithmetic first.** Adapt the monomial
   reindexing sigma and denominator-cleared product/remainder checks already
   present in the annihilation certifier. Preserve reduced fraction inputs,
   negative adjoint shifts, and exact EQ=qQE. Keep CRT known-divisor division
   opt-in until measured operator size/support justifies it. The benchmarks
   compare verified implementations and separate durable storage from memory;
   they do not establish a universal size crossover.
3. **Add a certified numeric-q exclusion backend.** Use an explicit arithmetic
   context for g=2,3,5, the source/version-bound ore patch, Gauss-normalized
   endpoints at q=g, and independently specialized sequence anchors. Carry
   the annihilation start index and exact Q=g^n pole/root guards into residual
   windows. Test complete factor families over the numeric constant field.
   A successful specialized minimality argument transfers to generic
   minimality; an exceptional specialized factor must not be returned as a
   generic reduction. Reuse the old script's components rather than its
   conditional-annihilation verdict.
4. **Improve the generic exterior engine separately.** Use primitive
   polynomial universal rows with one scale, reuse observability factorizations
   across classes, and persist per-prime interpolation/CRT cohorts and
   independently checked coordinate milestones. Add k=r's determinant ratio
   as an API shortcut; proper-factor minimality usually uses k<r, so this does
   not address the stalled first-order search by itself. Benchmark symbolic
   prime-field dependence against evaluated sparse/anisotropic interpolation
   before choosing a default. The small symbolic-prime prototype now demonstrates
   a verified 13–15 ms intermediate construction, versus roughly 2.3 seconds
   for dense evaluated interpolation, while optimized exact arithmetic remains
   about 13 ms. This comparison needed only one prime; it establishes neither
   a large-height crossover nor a general factorization speedup. Full-coordinate
   exact replay remains mandatory.
5. **Close the remaining completeness gaps.** Exterior scalar parameter
   families and noncyclic observations need complete rational-system lifting
   and decomposability decisions. A failed bounded ansatz cannot exclude a
   factor. Modular unknown-factor lifting additionally needs a factor oracle,
   branch/class alignment, gauges and a completeness argument; the known-
   divisor CRT backend supplies none of these automatically.

For every stage, keep discovery artifacts separate from their exact checks,
mathematical identity keys separate from execution attempts, and source/backend
snapshots separate from timing observations. Current task-wide cache keys bind
CRT arithmetic to sequence anchors and qHyper identity unnecessarily; shared
arithmetic reuse should instead bind the normalized operator, field, sigma,
and the algorithm/checker version, then recheck when attaching it to a proof.
Use batched immutable transactions where profiling identifies write overhead,
while retaining recoverable checkpoint boundaries.

The corresponding evidence is in [the independent review](CROSS_DISCIPLINE_REVIEW.md)
[the evaluated benchmark report](CRT_BENCHMARK_REVIEW.md), and
[the symbolic-prime comparison](SYMBOLIC_CRT_BENCHMARK_REVIEW.md). No production sources or
stopped searches were changed by this review work.

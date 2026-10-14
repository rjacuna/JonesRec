# Symbolic-prime universal Casoratian reconstruction

The certifier's parameter-symbolic CRT approach is a much better comparison
for the 8_11 analogy than the new evaluated-grid interpolation approach.
On the small q-dependent intermediate example, keeping q and Q symbolic
reduces reconstruction from about 2.3 seconds to 15 milliseconds. It roughly
matches optimized exact dependence, so these measurements support trying
this reusable backend without establishing that CRT is intrinsically faster.

The frozen driver is [benchmark_symbolic_crt.py](benchmark_symbolic_crt.py).
Run from the repository root:

```sh
sage -python research/minimality_improvements_20261014/benchmark_symbolic_crt.py
```

The authoritative content-addressed receipt is
[symbolic_crt_receipt_af556ffbc867e7b4.json](symbolic_crt_receipt_af556ffbc867e7b4.json).
It records all three trials, inputs, exact reconstructed operators, primes,
implementation source hashes, and timing boundaries. The earlier evaluated
driver and receipts remain unchanged.

## Mathematics and comparable operations

For each P of order 3 and k = 2, the driver propagates universal solution rows
over either Q(q,Q) or F_p(q,Q). It constructs every consecutive minor coordinate
and computes the first monic rational dependence of these universal vectors.
Monomial reindexing implements sigma(Q) = q Q, using the existing certifier's
`ore_crt_division.shift`. All parameters remain symbolic during the modular
kernel calculation: no q or Q specialization and no bivariate interpolation
occurs.

Every modular candidate satisfies the full matrix identity over F_p(q,Q),
including all minor coordinates. Coefficients are normalized and serialized
with `ore_crt_division.encode`; `lift_fraction` reconstructs their rational
coefficients from prime images, and `decode_qq` produces Q(q,Q) candidates.
Acceptance requires the independent `minimality.algebra.verify_universal`
characteristic-zero identity. A modular answer alone establishes no generic
annihilation or exclusion claim.

This adapts the arithmetic pattern of `annihilation_orbit_crt.py` to universal
Casoratian rows. It reconstructs an unknown scalar dependence from known
universal rows. It is **not an unknown Ore factorization algorithm**, and it
does not replace the complete first-order q-hypergeometric search.

## Matched timings

All entries include the independent characteristic-zero universal check.
Sage and inputs are already initialized. One worker is used. Durable routes
also save immutable modular image and checked-result facts in temporary SQLite;
memory routes use an immutable deep-copy cache. Resume reuses modular images
but reruns coefficient reconstruction and exact verification. The direct exact
comparison uses the same generic row/kernel routine with monomial shifting,
so this separates the modular choice from a slower baseline implementation.

Median of three trials:

| Input, k = 2 | Current exact baseline | Exact monomial arithmetic | Symbolic CRT durable cold | Symbolic CRT memory cold | Modular-cache resume |
|---|---:|---:|---:|---:|---:|
| Constant order 3 | 25.70 ms | 19.28 ms | 15.70 ms | 13.67 ms | 13.88 ms |
| q-dependent intermediate order 3 | 24.94 ms | 12.94 ms | 15.05 ms | 13.15 ms | 13.26 ms |

The second input is the lclm of E - 2 Q, E - 3 Q, and E - 5 Q:

    P = E^3 - 10 q^2 Q E^2 + 31 q^3 Q^2 E - 30 q^3 Q^3.

Its universally verified Casoratian operator is

    W = E^3 - 31 q^5 Q^2 E^2 + 300 q^8 Q^4 E - 900 q^9 Q^6.

The previous evaluated-grid comparison for this same input used supplied
square support [9,9] and took 2332.48 ms durable and 1855.42 ms in memory
(one trial each). The symbolic-prime method avoids those degree assumptions
and dense interpolation. These are separate runs, so their ratio is illustrative
rather than a randomized paired performance estimate. The gap is large enough
to justify a targeted implementation experiment.

All symbolic-prime trials needed **one prime** (536870909): the coefficient
heights are small enough for rational reconstruction and the exact check
already succeeds. Thus this is principally a symbolic modular-kernel and
lifting test; it does not measure a substantial multi-prime CRT workload.
Coefficients of greater height, bad-prime cohorts, larger exterior dimensions,
and expensive multivariate gcds require further matched benchmarks.

## Recommendations and limits

1. Add a parameter-symbolic modular dependence backend before investing in
   large dense evaluated-grid interpolation. Reuse existing normalized
   coefficient lifting and full-coordinate exact replay.
2. Retain optimized exact dependence as a competing backend. Here the
   q-dependent exact monomial route slightly beats both symbolic CRT routes.
   The measurements do not support an unconditional CRT preference.
3. Keep specialization/evaluation as a rank-selection aid where useful,
   followed by a full symbolic modular identity, as the annihilation certifier
   does. It must never substitute for that check or become a negative proof.
4. Bind cached work to inputs and implementation sources, preserve exceptional
   prime/rank/denominator-profile handling, and grow reconstruction primes
   adaptively in production. This small research driver has an explicit
   16-prime diagnostic budget; exhaustion raises an error and proves nothing.
5. Persist checked candidates and replay them on resume; sample/image caches
   alone still redo reconstruction. Keep immutable receipt facts distinct from
   volatile timings.

No production source was changed and no stopped knot or Mathematica search
was restarted. These observations narrow the engineering choice; they do
not establish a new mathematical factor-completeness theorem.

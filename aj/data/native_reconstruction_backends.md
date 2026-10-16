# Evaluated orbit-kernel reconstruction with FireFly and FiniteFlow

Two opt-in backends replace the modular rational-function linear solve in
the U-to-stored-A pipeline. Both evaluate u and s numerically over finite
fields, interpolate the rational dependence coefficients, and reconstruct
their rational-number coefficients. Neither is a fixed-t certificate.
The existing exact characteristic-zero checker must replay every orbit
link, the full dependence, regularity, actual initial residuals, Habiro
transport and endpoints, and the final known-divisor Ore product/induction.

The pinned upstream versions used here are:

- FireFly 2.0.3, maintained [GitLab repository](https://gitlab.com/firefly-library/firefly),
  commit `a352e0abe70a7df3c0fa85b35603a670de19ad8b` (2026-08-04).
  The older GitHub copy is not the source used for the backend.
- [FiniteFlow](https://github.com/peraro/finiteflow), commit
  `e50034ca105522b1eadd3208daafd8d13b629ea0` (2026-10-02),
  using its Mathematica interface with Wolfram 14.3 on arm64 macOS.
  This build uses GMP and FiniteFlow's internal modular inversion; its
  optional FLINT inversion dependency is disabled. FireFly uses FLINT 3.6.0.

FireFly uses a C++ scalar numerical Gaussian-elimination oracle with one
worker, shared monomial values across all polynomial matrix entries, and
its upstream factor and sparse-shift scans. Its optional safe interpolation
mode disables those scans and is not enabled: the independent exact checker
supplies certification. It evaluates all coordinates, rejects exceptional rank drops and
inconsistent equations, and journals each successful probe (prime, input
point, output). FiniteFlow registers the polynomial equations in its native
dense-solver graph, learns the solution structure numerically, and exports
its reconstruction degrees and a cache snapshot at every completed prime
cohort. Learned zero variables are restored explicitly using the upstream
solution mapping. The caches are binary despite the .json filenames and are
archived as compressed bytes. Neither invokes a symbolic
linear solver. Reconstructed objects remain explicitly untrusted candidates
until the existing checker succeeds.

The input to these backends is the same primitive orbit matrix and t^4
descent used by the earlier symbolic-prime backend. This first integration
still constructs the orbit rows symbolically. It does not yet evaluate the
original transition repeatedly to avoid orbit expansion. Consequently the
end-to-end benchmark includes costs outside the replaced linear solver;
reconstruction speed alone cannot establish an end-to-end improvement.

Run `sh twobridge/native_reconstruction/build.sh` after installing CMake,
GMP and FLINT. It builds the pinned upstream sources locally under
`out/native-reconstruction`; no upstream source patches are applied.
Run a benchmark with:

```
PYTHONPATH=twobridge sage -python aj/bench/benchmark_native_matrix_to_A.sage \
  --backend finiteflow --knot 5_2 --label UNUSED_LABEL
```

Use `--backend firefly` for the other backend and `--test` for the rational
kernel/negative-control tests. Every timed case has a fresh certificate
database, uses the archived matrix, and blocks geometric recomputation.
Native source, upstream revision, binaries and directly linked Homebrew
libraries are hashed. Probe/output artifacts are retained in private run
directories and appended to the immutable store. Rejected native attempts
remain recorded; retries receive new ordinal directories without timestamps.
The .sage/.cpp/.wl sources leave the broad .py manifests of existing long
6_3/8_11 computations unchanged.

End-to-end native timings include subprocess startup and all exact checks;
Sage imports/source archival are excluded consistently with the earlier
benchmark. Native logs also report reconstruction time within the process.
Existing 6_3/8_11 jobs remain running, so timings are observations under
concurrent load. Geometric identification of the supplied matrices remains
an explicit input assumption, and no minimality or Lean proof is claimed.

The full final 4_1 regressions passed with both backends, including the
actual stored-A certificate. Receipts are
`native_matrix_to_A_benchmark_20903f480ca4e272.json` (FireFly) and
`native_matrix_to_A_benchmark_50b0d63d1d4e6f55.json` (FiniteFlow).
The preliminary small tests also reconstruct an explicitly zero solution
coefficient and reject a deliberately perturbed coefficient by exact algebra.

Reference attempts were retained before the final runs. The first FiniteFlow
adapter needed the learned-zero mapping; a full 4_1 regression then exposed
the binary-cache archiving issue. The first FireFly oracle evaluated expanded
expressions at about 50 ms per probe and was replaced by shared-monomial
evaluation and factor/shift scans. These stopped reference attempts are not
completed benchmark results and supply no annihilation claim. Their sources,
logs, partial outputs, and termination reasons remain in the immutable stores
and private run directories. Final runs use fresh databases and labels
`native-firefly-52-final` and `native-finiteflow-52-final`.

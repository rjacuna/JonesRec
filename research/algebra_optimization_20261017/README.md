# Local exact-algebra optimization (2026-10-17)

Baseline: commit `16b7d7c7`. Candidate: denominator-cleared inverse-identity
columns, sparse meridian-to-index conversion for regularity, and independent
column/regularity jobs through the existing bounded `exact-checks` process
backend. The semilinear orbit still uses the existing normalized field
arithmetic. No modular or native implementation is introduced.

## Accepted and rejected changes

- Inverse identity entries are checked by clearing the dot-product denominators
  and testing a polynomial numerator for zero. No product matrix of normalized
  fractions is created just to compare it with the identity.
- The regularity substitution `M=t^-2*s` is built by sparse exponent reindexing
  after clearing coefficient denominators. Normalize the final fraction once.
- Independent inverse columns and coefficient regularity checks can run in
  separate processes. Orbit steps retain their sequential dependency. Worker
  count is bounded by the existing process budget and the number of tasks.
- General denominator-cleared matrix-vector products regressed the pilot
  (`pilot.json`); denominator-cleared final residual accumulation regressed
  further (`pilot_residual.json`). Neither is enabled in the orbit path.
  `rational_dot` retains an exact general return mode for differential testing;
  production uses its equality-only mode in inverse checks.
- Whole-orbit shared denominators/content GCD, modular reconstruction and native
  kernels were not justified by these measurements and remain unimplemented.

## Reproduction and scope

Run `sage -python research/algebra_optimization_20261017/benchmark.py --knots
3_1 4_1 5_1 5_2 6_1 6_2 --workers 4 --output NEW.json`. Use
`--candidate-first` to alternate ordering. The harness loads the baseline source
from Git and differentially checks the complete forward action, calibration,
residual, coefficients and regularity output. Stores are fresh temporary stores;
no producer result cache is reused.

These timings measure **algebra from saved matrices**, not end-to-end diagram
construction. The five small knots use frozen reference matrices from the same
optimized-presentation workload. The 6_2 case uses its saved U/V certificate.
No optional export replay or Hhat route runs here. The saved diagrams are not
changed. A separate fresh full frozen benchmark through 6_1 checks production
integration, U/V reference equality and exact annihilation.

`trial0.json` overlapped other correctness/integration work and is excluded
from controlled timing summaries. Subsequent trials are serial invocations;
the script alternates baseline/candidate order. Early pilots are exploratory,
not comparable final benchmarks. `all_knots_workers4.json` predates activation
of parallel regularity checks in the harness: its worker count applies to the
forward stage only.

# 6_2 sub-column parallelism and largest-first dispatch

## Measured result

The destination-owned split was implemented as an experimental kernel in
`split_pilot.py`. It uses one parent and four fork workers, eight cost-weighted
chunks per eligible layer, and a threshold of 20,000 estimated bin applications.
It never creates an inner pool inside a column worker. Each destination keeps
its original contribution order; the parent restores destination order and
performs global polynomial interning.

Fresh runs on the local Mac, same saved enhanced 6_2 presentations:

| Heavy column | Unsplit in fresh largest-first run | Split pilot | Change |
|---|---:|---:|---:|
| U:5 | 61.305 s | 71.230 s | 16.2% slower |
| V:5 | 59.749 s | 68.528 s | 14.7% slower |

The split pilot runs one column at a time; the unsplit columns share four
workers with other columns. Despite that favorable lack of inter-column
contention, splitting loses. Both paths include checkpointing; no result cache
is reused. These are single runs, not statistical performance estimates.

Per-column pilot breakdown:

| Component | U:5 | V:5 |
|---|---:|---:|
| Group contributions | 24.622 s | 23.400 s |
| Arithmetic, payload construction, dispatch and return | 33.359 s | 31.299 s |
| Global polynomial interning | 6.503 s | 6.539 s |
| Complete evaluation | 71.230 s | 68.528 s |

118 U layers and 115 V layers were split. The remaining layers ran serially.
Grouping and final interning remain serial; the middle timing includes both
serial small layers and transport for split layers, so it is not a measurement
of serialization alone. A parent continuation scheduler would improve overlap,
but this pilot does not establish enough intra-column benefit to justify it.
The prototype is retained for experiments and is not enabled in production.

## Useful scheduling improvement

The full fresh-store benchmark now accepts `--longest-first`, prioritizing
saved packed + template work counts without changing mathematical reduction
order. It still publishes U before dispatching any V. On all 32 diagrams:

| Stage | Earlier ascending control | Largest first |
|---|---:|---:|
| Slides | 1.483 s | 1.468 s |
| U columns | 71.638 s | 62.920 s |
| V columns | 69.140 s | 61.541 s |
| Diagrams and matrices | 143.104 s | 126.779 s |
| Complete computation, including exact annihilation | 147.521 s | 131.206 s |

This is **16.315 seconds / 11.1% less elapsed time**, or 1.124x speedup, in the
single measured comparison. All 32 polynomials, both matrices and the forward
matrix match saved references exactly; all six annihilation residuals are zero.
Replay and Hhat were disabled. No AWS resources were started. The full runner
is reproducible via:

```sh
sage -python research/warm_diagram_pool_20261017/benchmark.py --directory out/warm_diagram_pool_20261017/longest-new --longest-first
sage -python research/warm_diagram_pool_20261017/split_pilot.py --directory out/warm_diagram_pool_20261017/split-new --split
```

`longest_first_results.json` includes the raw full-run results and per-diagram
completion durations. `split_results.json` preserves the pilot's measurements.
The original pilot attempted to republish its aggregate result after each
column, conflicting with immutable export on the second column. Both exact
checks and flushed measurements had already completed. Its data were recovered
from the log, and the script now writes separate per-column records and one
final aggregate. Its SQLite checkpoints and both complete polynomial results
remain intact.

The layer regression test compares complete frontier structures and arithmetic
counters against the serial kernel at every layer of three saved 5_2 diagrams,
with chunk results deliberately returned in reverse order. It passes.
All 34 saved checkpoint frontiers from the two heavy split columns also match
the fresh unsplit run exactly, including compact boundary bytes, shared pool
IDs, packed coefficients and their bounds (`split_validation.json`).

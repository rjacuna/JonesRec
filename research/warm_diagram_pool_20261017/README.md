# One-knot warm worker experiment: 6_2

Fresh evaluation of all 32 saved enhanced diagrams for 6_2: 20 slides,
six U columns and six V columns. Both runs use four workers on the local
Mac with native Sage 10.10, polynomial sharing and compact boundary states.
Each run has a separate fresh SQLite store. No AWS instance was started.

| Measured stage (seconds) | Fresh pools | One retained pool |
|---|---:|---:|
| Slides | 1.483 | 1.569 |
| U columns | 71.638 | 72.879 |
| V columns | 69.140 | 69.800 |
| Diagrams and matrix construction | 143.104 | 145.106 |
| Longitude and annihilation checks | 4.418 | 4.504 |
| Total measured computation | 147.521 | 149.610 |

The retained pool is 1.4% slower in this single sequential pair. This is
not evidence of a statistically significant regression, but it demonstrates
no speedup. Worker reuse remains opt-in. This experiment measures reuse within
one knot, not throughput across many knots. It is not an r8i measurement.

The four warm worker PIDs are identical across all three phases; the cold
run uses three disjoint sets of four. All 32 polynomial encodings and both
matrices equal the saved references exactly. U is committed and exported
before any V job starts. The six annihilation residual entries are zero;
independent replay and the Hhat route are not run.

The timed region includes pool startup/shutdown, evaluation, reduction,
matrix persistence, longitude checks and annihilation. It excludes Sage
interpreter startup and input/reference loading. The algebra check receives
matrices equal to the references in both runs: the initial cold pilot passed
the reference encodings after checking equality, while the warm run passed
the freshly encoded matrices. The current script uses the fresh encodings.

Reproduce into distinct new directories:

```sh
sage -python research/warm_diagram_pool_20261017/benchmark.py --directory out/warm_diagram_pool_20261017/cold-new --input-order
sage -python research/warm_diagram_pool_20261017/benchmark.py --directory out/warm_diagram_pool_20261017/warm-new --warm --input-order
```

`results.json` preserves the raw measurements and worker PIDs. Full committed
facts and exports remain under `out/warm_diagram_pool_20261017/{cold0,warm0}`.
The benchmark consumes the already selected prepared inputs under
`research/certification_62_20261015`; it does not search for new diagrams.

Production support is available as `--reuse-diagram-workers` in
`twobridge/certify_knot.sage` and the frozen cloud benchmark runner. One fixed
dispatcher remains alive across columns and slides. Stage/job identities,
bounded submissions, isolated worker shards, exact results and U-before-V
publication are preserved. The option falls back to separate maps when the
columns and slides do not have the same parallel worker configuration.

Validation: 18 parallel backend tests, two frozen benchmark tests (including
fresh warm-pool 5_2), and the full five-knot certification regression through
6_1 pass. The latter includes negative controls and explicit replay. Its
idempotence test now pins one SnapPy geometry per knot: equivalent peripheral
words returned on separate discovery calls previously changed the input key.

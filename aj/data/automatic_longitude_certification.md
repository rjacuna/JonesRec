# Automatic longitude certification

Use the shared certification entry point with the longitude route:

```sh
PYTHONPATH=twobridge sage -python twobridge/certify_knot.sage \
  --route longitude --knot 3_1 4_1 5_1 5_2 6_1 --verbose
```

`--operator-db PATH` and `--operator-revision ID` select another stored A
operator. No stored H operator is required. `--db PATH` selects the immutable
skein store; `--workers N` schedules independent columns and slides by default.
`--parallel-stages columns slides frontier` also enables frontier batches;
nested pools are disabled to respect the worker budget. One worker remains
the default because concurrent large frontiers multiply memory requirements.
`--rebuild-longitude` rebuilds the matrix instead of using an archived small
knot matrix. Existing diagram results and checkpoints remain reusable.
The existing residual-orbit procedure is available through `--route U`.

SnapPy supplies the knot diagram, braid, two-bridge parameters, group and
peripheral words. Its hyperbolic two-bridge detector returns false for torus
knots, so a uniform two-strand braid is recognized separately. The parameters
feed the existing Le rectangular presentation, which constructs the peripheral
curves with linking numbers zero and one. Thus peripheral words are retained
as provenance; they are not directly converted into quantum skein operators.

Both slopes U and V are evaluated on every skein basis vector, together with
each independently needed slide insertion. The optimized Laurent evaluator
retains the handlebody coordinates, uses R1/R2/R3 simplification, checkpoints
its frontiers, and evaluates exactly over integers with t symbolic. No state
guard or automatic timeout is imposed. Slide reduction and surface framing
produce the two slope matrices. Their combination gives the oriented longitude.
Both quantum semilinear inverse identities are checked exactly.

Handedness is selected by matching the trace's ordinary Jones polynomial to
the honest J(2) value in the Jones database, independently of A. The longitude
and meridian are transported together when a mirror is required. The checker
then applies the actual stored operator to the normalized semilinear orbit of
empty, using q=t^-4 and the stored index conversion x=q^-1 M^2. It requires an
exact zero and proves coefficient denominators are regular at every positive
color. It never cancels a left factor or claims minimality.

Automatic geometric construction currently covers two-bridge knots and the
recognized two-strand torus diagrams. It rejects unsupported knots rather than
inventing a finite skein basis. Honest J(2) must already be available to fix
the stored handedness. SnapPy and the geometric skein interpretation remain
trusted inputs; these are exact algebraic certificates, not Lean proofs of
topological identification. There is no claim of practical feasibility for
every two-bridge knot.

Regression:

```sh
PYTHONPATH=twobridge sage -python twobridge/test_certify_knot.sage
```

This rebuilds all five full matrices, compares U and V exactly against the
archived 3_1, 4_1 and 5_2 matrices, checks stored A annihilation, rejects A+1,
and checks idempotent certificate replay. New 5_1 and 6_1 matrices and their
geometric dependencies are retained in the append-only store. The immutable
regression receipt records the source-bound certificate tasks.

The entry point is snapshotted and hashed once. Both its bytes and the Python
implementation manifest are checked before publishing new matrices and
certificates. The actual stored A revision, validated coefficient rows and
honest J(2) are pinned before geometric work. Relative operator DB paths work.

An ambiguous J(2) match requires independent convention information. For a
two-bridge presentation b(p,q), Schubert's q²=-1 mod p criterion establishes
amphichirality independently of the operator; see Rasmussen,
[Proposition 2.1, Remark 2](https://arxiv.org/pdf/math/0204056).
Otherwise `--handedness plain|mirror` supplies trusted convention information,
and must still agree with honest J(2).

## Reviewed backend and unattended operation

`longitude-certification-v2.0.0` defaults to `longitude-laurent-v3.0.0`.
`--backend merged` identifies xprime=x during coefficient arithmetic. This
exact ring map commutes with all additions and products. Connectivity and
winding labels are unchanged. `--backend unmerged` disables that quotient
for comparisons; `--backend v2` retains the historical evaluator.

The serial contraction avoids copying the old frontier into an item list;
normalization is in place and references are released before persistence.
Checkpoint fragments are encoded once and written in bounded transaction
batches. The completion manifest is still published last. Old formats remain
readable, and explicit v2-to-v3 migration retains the original checkpoints
and a content-bound migration receipt. `--checkpoint-every N` selects cadence.
This remains a resident-frontier algorithm, not out-of-core contraction.

For an external exit/signal record and a frozen entry script, use:

```sh
python3 twobridge/supervise_longitude.py --knot 5_2 --workers 2 \
  --rebuild-longitude --db out/my_longitude.sqlite --verbose
```

The supervisor preserves logs, PID/attempt identity, exit code or signal,
user-stop status and latest completed checkpoints, including worker shards.
SIGINT/SIGTERM propagates to the process group. Pool exception cleanup
terminates running workers. There is no automatic timeout or state cap.

Independent verification re-executes the inverse identities, handedness,
stored operator orbit and positive-color regularity checks rather than
returning a cached successful flag:

```sh
PYTHONPATH=twobridge sage -python twobridge/certify_knot.sage \
  --verify-certificate aj/data/stored_A_longitude_5_2_a01902832dd50585.json
```

Run `test_certify_knot.sage --workers 2` for parallel regressions and
`test_longitude_upgrade.sage` for schema, ambiguity, source changes,
quotient equality, resume/migration, tampering and interruption tests.

Cold 5_2 benchmarks (three fresh databases per variant, startup through exact
certificate/export) measured medians of 10.06 s before the changes, 9.97 s
with the revised infrastructure and historical evaluator, 9.77 s with v3
unmerged coefficients, 9.71 s with v3 merged coefficients, and 8.44 s with
two column/slide workers. Thus the complete two-worker route improved about
16%; early merging alone gave only a small, noise-scale improvement here.
These timings do not demonstrate large-knot feasibility. The 6_2 run was
stopped at the user's request; its history and checkpoints are retained.

Separate RSS sampling measured approximately 368 MiB for the revised v2
serial route, 362 MiB for merged serial, and 777 MiB for merged with two
workers. These are sums over coordinator and descendants; shared pages are
counted more than once. Parallel execution trades additional memory for speed.
Serial/parallel regression compares U,V, slides, framings, dependencies and
certificate arithmetic. SnapPy can return different peripheral group words
on separate launches; such provenance differences retain separate identities.

Benchmark receipt: `longitude_review_upgrade_benchmark_66d13d811acdcade.json`.

The requested 16-worker check used the same merged backend and default
column/slide stages on three fresh 5_2 databases. Times were 7.48,7.28,7.32 s,
median 7.32 s: about 13% faster than two workers and 27% faster than the old
baseline. A separate memory run took 7.34 s and peaked at 1796 MiB summed
process RSS (shared pages counted multiple times). All four runs matched
the two-worker U,V, slide rows, framings, dependencies, forward action and
certificate arithmetic exactly; independent export verification passed.
5_2 has eight U/V column tasks, so that stage cannot occupy all 16 slots.
Receipt: `longitude_16_worker_benchmark_2e7f73a69efcfa1d.json`.

An initial replay test caught integer-keyed J(2) metadata: JSON sorts integer
keys numerically on write but string keys lexically after reading. Exponent
and coefficient pairs are now stored as arrays. The old noncanonical bindings
are retained with rejection events; no historical objects were rewritten.

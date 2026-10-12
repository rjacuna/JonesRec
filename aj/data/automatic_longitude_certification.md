# Automatic longitude certification

Use the shared certification entry point with the longitude route:

```sh
PYTHONPATH=twobridge sage -python twobridge/certify_knot.sage \
  --route longitude --knot 3_1 4_1 5_1 5_2 6_1 --verbose
```

`--operator-db PATH` and `--operator-revision ID` select another stored A
operator. No stored H operator is required. `--db PATH` selects the immutable
skein store; `--workers N` enables the existing parallel evaluator.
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

The entry point and regression use `.sage` source files, separately archived
and hashed, so this addition does not change the broad Python manifests of
the independently running 6_3 and 8_11 producers.

An initial replay test caught integer-keyed J(2) metadata: JSON sorts integer
keys numerically on write but string keys lexically after reading. Exponent
and coefficient pairs are now stored as arrays. The old noncanonical bindings
are retained with rejection events; no historical objects were rewritten.

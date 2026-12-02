# JonesRec

JonesRec evaluates colored Jones functions and Habiro coefficients, guesses recurrence
operators with Hologuess, and checks annihilation and minimality. It also includes
the Lean formalization and the Rolfsen atlas.

See the [repository map](docs/STRUCTURE.md) for the implementation and data layout.

## Sage notebook interface

Use `from jonesrec import Knot, Operator, q, Q, E` for callable Jones/Habiro
sequences, native Sage operator display, U/V matrices, guessing and exact
certification. See [the notebook guide](docs/NOTEBOOK_API.md) and
[example notebook](examples/notebook_api.ipynb). The [worked $5_2$ example](examples/peripheral_operator_5_2.ipynb)
follows the longitude cut through fusion, peripheral reconstruction, and minimality.

Browse [Rolfsen’s Table](https://rjacuna.github.io/JonesRec/) for colored
Jones functions, Habiro coefficients, their annihilators, classical specializations, and
spatial knot stills. An offline edition includes the drawings and mathematical data.

JonesRec uses Hologuess for the Habiro recurrence and the Jones operator.
Install the two checkouts in the same Sage environment.

```sh
sage -pip install -e ../Hologuess -e .
```

The default prefers the installed FLINT bridge. Hologuess uses NumPy when
the bridge is absent. Select `--kernel-backend flint` or `numpy`
on the pipeline or the `qholo.py recC` and `ahat` commands. In a notebook,
use `K.J().guess(kernel_backend='flint')`. To select a backend for the whole
session, set `JONESREC_KERNEL_BACKEND`. The selected backend is saved with
the operator. Hologuess 0.4 also reuses Jones evaluations across expanding
point grids. Hologuess uses its own kernel-cache keys in the same database.
See the [FLINT build instructions](https://github.com/rjacuna/Hologuess#flint-elimination).

## Sage checkout release

The supported source release is a SageMath checkout. Install JonesRec in
editable mode with Hologuess 0.4 or later. The notebook interface uses stored
Jones and Habiro values first, then tries recurrence extension, a supported
closed formula, or fusion. To select one engine explicitly, pass
`engine='operator'`, `engine='closed formula'`, or `engine='fusion'` to
`K.J()` or `K.C()`. The Sage and browser closed forms share the atlas
presentation parameters.

The release smoke tests use checked-in fixtures in place of the experiment
databases. They require SageMath and ore_algebra for the minimality replay.

```sh
sage -python -m pytest -q aj/test_knot_solver.py tests/test_sequence_guess.py tests/test_minimality_application.py tests/test_release_core.py
```

AWS and Runpod scripts are checkout-local. Previous U/V checkpoints carry
their original source identity and snapshots under each run's `source/`.
Recover a historical run using its archived source and the recorded runtime.

`out/` contains local stores and generated results. The three working databases
retain the paths `out/jonesrec.sqlite`, `out/jonesrec_ops.sqlite`, and
`out/skein_longitude.sqlite`. Known bridge presentations and small exact
regression fixtures live under `skein/`. Jones and Habiro operator readers
can use the working operator database after legacy JSON dumps are archived.

Archives keep their old paths relative to `out/` and record SHA-256 hashes in
`manifest.json`. Restore a historical run to its original path only when that
path is free. Keep its SQLite database and sidecars together. Disposable
benchmark scratch is listed separately from the saved inputs, timings, and
exact results.

## Closing a knot (2026-09-22)

```
sage -python aj/pipeline.py 8_8            # or K8a4, b(25,9), m004, T(3,4), 'DT:hahCFHBGAED', 'braid:[1,-2,1,-2]', a PD
sage -python aj/pipeline.py K11a1 --procs 12
sage -python aj/pipeline.py 8_8 --identify  # just say what it is
```

One command takes a knot in any notation SnapPy accepts through the whole skein route: honest values, points, the
recurrence of the Habiro coefficients, the non-commutative A-polynomial, and the AJ check against SkeinA, each stage
skipped when the store already holds it, each logged under `out/pipeline/`.  The knot is identified against KnotInfo
so that every notation of the same knot files under one name.  `aj/pipeline.py --help` lists the notations and knobs.
Install Sage's KnotInfo data with `sage -pip install database-knotinfo` for this identification.

## Compare saved operators

Export a stored operator as sparse JSON, then compare it with another exact
export or a modular output from `pmbasis.py`. The comparison aligns the
multiplier and parameter exponent origins and checks proportionality.

```sh
python3 aj/opstore.py export 5_1 A > /tmp/jonesrec-5_1-operator.json
python3 aj/compare_operators.py /tmp/jonesrec-5_1-operator.json path/to/other.json
```

## Direct U/V annihilation certification

```sh
PYTHONPATH=twobridge sage -python twobridge/certify_knot.sage --knot 6_3
```

The default longitude route constructs U/V with worker-owned symbolic fusion,
keeping the boundary variables symbolic and reusing identical raw event prefixes.
Workers retain their frontier partitions and exchange contributions directly
through local peer files, avoiding central transfer of the full frontier.
It checkpoints verified frontiers, publishes U before V, and then checks the
stored annihilator exactly. Two workers are the public default; select a worker
limit appropriate to available memory. Large symbolic events can still exceed
RAM. Durable worker-owned recovery uses the same source, inputs and shard count.

For an explicit run directory and worker limit:

```sh
PYTHONPATH=twobridge sage -python twobridge/certify_knot.sage --knot 6_3 --directory out/fusion-6_3 --workers 2
```

The previous central fusion evaluator remains available with
`--backend fusion-central`. The Laurent evaluator remains available with `--backend merged`
(or `unmerged`/`v2`). `--route U` explicitly selects the separate legacy Hhat
route; ordinary U/V certification never starts it.

The enhanced entry point uses the same fusion default:

```sh
sage -python twobridge/enhanced_certification.py --knot 6_3 --directory out/enhanced-6_3
```

Use `--backend packed` here to select the previous enhanced marked-diagram
and packed-sharing evaluator. `--through U` or `--through V` stops after the
requested matrix publication. Independent certificate replay is opt-in with
`--replay`. Reusing a directory requires matching pinned source and inputs;
use a new directory for a changed implementation. Geometric identification is
a trusted input, and the certificate does not claim minimality or a Lean proof.

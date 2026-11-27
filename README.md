# JonesRec — the quantum A-ideal of Brown–Jordan, with our elimination step

Brown–Jordan (*Parabolic skein modules*, arXiv:2505.14836) build, from an ideal
triangulation of a knot complement, a quantum torus with generators
`M, L` (meridian, longitude), thread monodromies `r_i` and skeletal variables
`Y_j`, and a left ideal of "bulk" relations (one per tetrahedron). Their
localised quantum A-ideal is `C_q[M^±,L^±] ∩ (I_thr + I_bulk)` (their Thm 1.6),
obtained by eliminating the `Y_j`, specialising the `r_i` to scalars and
eliminating the inverses. Their code ([vendor/quantum-A-polynomial](vendor/quantum-A-polynomial),
no licence file; used here as a submodule, not copied) produces the ideal in
minutes for up to 11 tetrahedra and does the elimination in one shot, which
finishes for 3₁ and 4₁ and stalls on 5₂.

This repository keeps their setup and replaces the elimination by the staged
one that made Dimofte's construction work in
[~/Projects/apoly/dimofte](../apoly/dimofte): eliminate one skeletal variable
at a time, and specialise every thread monodromy the moment it has become
central. Optionally the coefficients are specialised to `q^{1/2} = q₀ ∈ GF(p)`
and reconstructed (the CRT recipe of `apoly/dimofte_hc`), although
`apoly/Dimofte.md` §8.3 measured that this does not pay when the cost is
combinatorial.

* `bj_export.sage KNOT` — run Brown–Jordan's setup and dump the G-algebra
  (generators, q-commutation exponents, bulk relations, thread relations) to
  `out/KNOT.json`.
* `elim.sage out/KNOT.json` — staged elimination; prints the ideal in `M, L`.

Requires SageMath with SnapPy (`sage -pip install snappy`), Singular's Plural.

## Sage notebook interface

Use `from jonesrec import Knot, Operator, q, Q, E` for callable Jones/Habiro
sequences, native Sage operator display, U/V matrices, guessing and exact
certification. See [the notebook guide](NOTEBOOK_API.md) and
[example notebook](examples/notebook_api.ipynb).

The [JonesRec knot explorer](sites/jonesrec/README.md) displays rotatable knots,
exact sequence values and the Sage calls that produce them. Its notebook reader
includes recorded figures and interactive slide views.

JonesRec uses Hologuess for the Habiro recurrence and the Jones operator.
Install the two checkouts in the same Sage environment.

```sh
sage -pip install -e ../Hologuess -e .
```

The default prefers the installed FLINT bridge. Hologuess uses NumPy when
the bridge is absent. Select `--kernel-backend flint`, `numpy`, or `qhsolve`
on the pipeline or the `qholo.py recC` and `ahat` commands. In a notebook,
use `K.J().guess(kernel_backend='flint')`. To select a backend for the whole
session, set `JONESREC_KERNEL_BACKEND`. The selected backend is saved with
the operator. Hologuess 0.4 also reuses Jones evaluations across expanding
point grids. Hologuess uses its own kernel-cache keys in the same database.
See the [FLINT build instructions](https://github.com/rjacuna/Hologuess#flint-elimination).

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

## Status (2026-09-15)

| knot | tetrahedra | Brown–Jordan's own elimination | ours (Dimofte engine, exact over Q(q^{1/2})) |
|---|---|---|---|
| 3₁ | 2 | 4 s, principal ideal (their (1.7)) | 0.0 s, same generator up to a left unit, by substitution |
| 4₁ | 2 | 3 s, two generators (their (1.9)) | 0.1 s, same two generators, Plural on a 3-generator torus |
| 5₂ | 3 | stalls (> 12 min, killed) | stage 1 by substitution instantly; stage 2 has no unit pivot: Euclid nothing, linear ansatz empty at m = 0, 1, Plural fallback > 10 min |
| 8₉ | 8 | never attempted by them | stages 1–6 by substitution and Euclid in seconds; the last skeletal variable has no unit pivot (16 generators of up to 600 terms) — the same wall as Dimofte's 6₁ |

Two things to know about the input. First, the exporter shows that for three or
more tetrahedra the thread relations assign *different* q-powers to the same
generator (5₂: r₁ = q³ and r₁ = q⁴), because the paired thread monodromies of
their Lemma 4.5 are identified in the quotient lattice without their q-shift;
their code silently keeps the last assignment (`--threads last` reproduces it,
`--threads first` the other choice). The classical limit is unaffected, the
quantum ideal is not. Second, `elim.sage` (plain Plural on their full algebra
with inverse generators, one skeletal variable at a time) stalls on 5₂ exactly
like their one-shot elimination; the torus engine is what makes the early
stages free.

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

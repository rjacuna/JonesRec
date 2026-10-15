# Enhanced 6_3 certification

```sh
/usr/local/bin/sage -python research/certification_63_20261015/supervise.py
```

This runs the generic `twobridge/enhanced_certification.py` entry point for 6_3.
Its default is to save and export U, then compute V and certify the stored A
with independent replay. It never starts the Hhat route. `--through U` stops
immediately after U publication.

The driver verifies the SnapPy link signature of the polygonal b(13,5)
construction, compiles each marked assembled diagram, applies replayable
Reidemeister simplifications, and compares contraction orders using bounded
exact packed-sharing probes. Complete probes are ranked by counted work;
incomplete probes are only heuristics. No minimum or speedup is assumed.
The final evaluator uses adaptive caps and immutable checkpoints every ten
crossings. Each input has a separate store. Interrupted runs reuse the last
committed frontier. Changed source code requires a different run directory.

The supervisor allows warning memory pressure and stops at critical pressure
or less than 4 GiB free disk. It does not restart automatically. Mathematical
artifacts live in `out/certification_63_20261015`; launch, plans, columns, source
texts, and all complete results remain immutable. The geometry identification
is a trusted SnapPy/Le input, not a Lean proof. A successful run additionally
checks the semilinear inverse identities, independent J(2) calibration, exact
zero residual, independent certificate replay, and rejection of an operator
with a changed constant term.

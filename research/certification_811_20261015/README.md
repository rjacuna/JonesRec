# Enhanced 8_11 certification attempt

Run with the existing Sage installation:

```sh
/usr/local/bin/sage -python research/certification_811_20261015/supervise.py
/usr/local/bin/sage -python research/certification_811_20261015/status.py
```

The driver reuses all 52 audited slide polynomials from the portable preparation
bundle. It replays the marked moves for all 28 selected peripheral inputs,
using the saved refined graphs in reverse contraction order, as in the successful
6_2 attempt. The marked presentation is b(27,19), reflected in z; its geometric
identification remains a trusted input.

Each column uses the default exact packed polynomial sharing engine, adaptive
caps, and immutable frontier checkpoints every 20 crossings in its own SQLite
store. The family store records polynomial dependencies, reduced columns and
matrices. Sources, inputs and the stored A revision are pinned before work.
Rerunning recovers committed work. Do not launch overlapping copies.

U is stored and exported before any V evaluation. After V, the driver verifies
the semilinear inverse identities, chooses handedness from independent honest
J(2), and checks the stored A against the resulting forward shift E. It then
independently replays the exported certificate. No Hhat-only proof is started.
Here E is forward shift and Q is multiplication by q^n, so E Q = q Q E.

`--through U` or `--through V` ends after the specified matrix publication.
`status.py` reads without writing. A disk-space check before each column stops
with checkpoints preserved below 4 GiB free; it is not a bound on the storage
or memory required inside a column. Arithmetic cap growth is also not a memory
limit. This is an attempt, not a claim that matrices or certification succeeded.

The supervisor uses the existing external memory-pressure sampler on this 24 GiB machine, without a fixed job RSS cap. Warning-level pressure
is allowed; it stops the child process group only on critical macOS memory
pressure or less than 4 GiB free disk, without deleting checkpoints or
retrying a stalled frontier indefinitely. Events are appended to
`supervisor.jsonl`. The bare `run.py` command remains available without this
external guard.

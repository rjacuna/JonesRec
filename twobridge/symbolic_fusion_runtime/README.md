# Symbolic fusion runtime

This isolated Sage runtime is launched by `twobridge/fusion_certification.py`.
It evaluates generic boundary variables symbolically, recouples the punctured
cut into fusion channels, forms insertion moments, and reduces the resulting
columns against the slide relations. It publishes U before V.

Racah sums accept any finite nonnegative constant-width interval; there is no
fixed term-count cutoff. Nonconstant affine spans and negative intervals are
rejected before summation.

Worker-owned processing is the default in `optimized.py` and `run.execute`.
`--backend central` selects the previous fusion evaluator; public certification
commands expose it as `--backend fusion-central`. This implements the worker-owned
pattern without importing Dask. Local peer files contain private recomputable
IPC, while durable checkpoints use the structural exact codec.

Completed raw U prefixes can seed V without recognizing polynomial expressions.
Identical starting labels, orientation, and event prefixes imply equal frontiers
by induction over deterministic event evaluation. V still evaluates its suffix,
fusion, framing, and matrix reduction independently.

Checkpoint chunks contain sparse exact numerator/denominator data. Hashes and
source/runtime identity are verified before restoring; the manifest is committed
last and only the latest referenced generation is retained. Each actor owns its
store; the coordinator commits a global manifest after all shard heads exist.
Backend and actor count are pinned. Changing source or shard count requires a
new run directory. The first completed event is checkpointed immediately; later
checkpoints follow the configured 480-second interval after completed events.
Requests without new completed work do not rewrite an unchanged checkpoint.
An actor executing an event cannot checkpoint its retained input until it returns
to a command boundary. An interrupted uncommitted event falls back to the last
global checkpoint. Fusion currently commits at its full shard barrier.

The configured actor count is fixed for checkpoint ownership. Fusion colocates
complete recoupling groups; weight accumulation colocates equal boundary states.
The coordinator receives only metadata and small channel-weight maps. Workers
do not receive full copies of both frontiers. Memory checks between operations
retain a host reserve; a single large event can still exceed it. The central
option retains its previous bounded V-weight batching and admission policy.

Active task concurrency now adapts without restarting partition owners. It uses
the existing machine-scaled soft, forecast and single-worker thresholds from
`deployment/aws_sage/column_policy.py`. Pressure drains already admitted tasks;
subsequent growth is one slot at a time after new arithmetic completion, a
15-second cooldown and sufficient headroom. Checkpoint or restoration activity
does not unlock growth. The last limit and memory estimate survive recovery.

Each event map streams at most 32 input rows per batch to local peer frames.
After every source map finishes, old input heaps are released before destination
reduction. Interrupted reduction falls back to the last committed global layer;
it cannot publish empty or mixed-generation shards. Reducing active tasks bounds
temporary memory, not the irreducible size of a completed frontier. Clean inactive
file cache is reclaimable and is not counted as an actor heap. U runs before V,
whose shared prefix is captured before extending it, so V does not compete with
U for independent copies of the same contraction.

The earlier evaluators remain in place: `certify_knot.sage --backend merged` and
`enhanced_certification.py --backend packed`. No Hhat-only computation or optional
independent replay is started by this runtime.

### Checked affine scalar exports

The live `Rat.value` and `recouple` results can be exported as exact Lean
certificates using `lean/gen/export_affine.py`. For example, with a JSON request
containing `{"kind":"counter","parity":[0,0,0],"facts":[[[1,0,2],1],[[1,0,0],-1]]}`:

```sh
sage -python lean/gen/export_affine.py request.json certificate.json
sage -python lean/gen/export_affine.py --lean certificate.json certificate.lean
cd lean
lake env lean /absolute/path/to/certificate.lean
```

A Racah request uses `kind: "racah"` and `input`, a six-element list of affine
labels in `(a,b,i,c,d,j)` order. `recouple_programs` is the shared producer
routine for the complete finite summand list. The checker verifies this list
against Lean's Racah compiler as well as checking all reported fractions.

Packets contain only integer labels, exact rational coefficients, and a
finite arithmetic tree. A malformed packet or a mismatched coefficient is
rejected. The theorem applies at specializations where its explicit finite
list of denominators is nonzero and the native specialization conditions
hold. This scalar export tool does not yet certify a full serial run or its
final U/V dictionaries.

Run `sage -python lean/gen/test_affine_export.py` for the bounded scalar
regressions. `--extended` also attempts a larger two-term multivariable
certificate; that path remains unvalidated within the current 180-second
verification budget. This is a proof-generation performance limitation,
not a color or summation cutoff in the runtime.


### Tuple-index contract

All serial tuple contexts and splices, fusion-stage parameters, and final
block-channel/norm reads now use `tuple_indices.py`. It checks event ranges,
full state length, block placement and worker-group dimensions before reading
entries. Malformed tuples are rejected instead of being silently truncated by
Python slices or `zip`. Accepted-input arithmetic and channel enumeration are
unchanged.

`lean/JonesRec/SkeinUV/TupleIndexSafety.lean` proves the bounds and lengths for
arbitrary sizes. `production_safe` covers both complete serial halves;
`fusion_prefix_safe` covers every intermediate fusion stage; and
`production_fused_safe` covers both complete output dictionaries. The selected
channel is identified with the actual block-tree root, and all three norm
zips are proved to have equal-length operands.

Run `python3 lean/gen/check_tuple_indices.py` from the repository root to
check the audited helper formulas/guards by AST equality and verify that the
backends use them. This is a source-correspondence check, not a formalized
Python interpreter. The normal runtime source pin includes the helper.

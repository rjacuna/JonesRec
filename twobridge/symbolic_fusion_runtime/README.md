# Symbolic fusion runtime

This isolated Sage runtime is launched by `twobridge/fusion_certification.py`.
It evaluates generic boundary variables symbolically, recouples the punctured
cut into fusion channels, forms insertion moments, and reduces the resulting
columns against the slide relations. It publishes U before V.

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

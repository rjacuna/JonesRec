# Symbolic fusion runtime

This isolated Sage runtime is launched by `twobridge/fusion_certification.py`.
It evaluates generic boundary variables symbolically, recouples the punctured
cut into fusion channels, forms insertion moments, and reduces the resulting
columns against the slide relations. It publishes U before V.

Completed raw U prefixes can seed V without recognizing polynomial expressions.
Identical starting labels, orientation, and event prefixes imply equal frontiers
by induction over deterministic event evaluation. V still evaluates its suffix,
fusion, framing, and matrix reduction independently.

Checkpoint chunks contain sparse exact numerator/denominator data. Hashes and
source/runtime identity are verified before restoring; the manifest is committed
last and only the latest referenced generation is retained. Stop requests save a
completed event, fusion group, or merged weight batch. A single writer owns each
run directory. Changing pinned source requires a new run directory.

V weights use at most two worker processes and small input batches. Available
memory controls admission; the coordinator drains work before serial fallback.
The 4 GiB soft reserve is intended to leave room for interactive use, not a proof
that arbitrary symbolic allocations fit. Workers never receive full copies of
both raw frontiers. Failed batches cannot advance the committed prefix.

The earlier evaluators remain in place: `certify_knot.sage --backend merged` and
`enhanced_certification.py --backend packed`. No Hhat-only computation or optional
independent replay is started by this runtime.

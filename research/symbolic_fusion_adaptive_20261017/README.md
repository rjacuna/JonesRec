# Adaptive fusion admission

Successor to the immutable symbolic_fusion_runtime_20261017 run. Mathematical
kernels, state ordering, framing and matrix reduction are unchanged.

Native fusion reevaluates admission between completed groups instead of making
one all-or-nothing decision for the entire phase. It keeps at most one in-flight
group per admitted worker and merges in the original deterministic order.
Downshifts drain existing groups; workers are not killed and restarted for normal
memory fluctuations. Distinct up/down thresholds prevent rapid toggling.

The budget uses OS-available memory, a configurable emergency reserve, and a
0.75 GiB initial per-worker estimate. With a 2 GiB reserve, 4 GiB available admits
two workers. Increasing requires additional headroom; decreasing happens sooner.
This estimate is not a proven bound on arbitrary symbolic allocations. The
existing wait-time emergency guard and committed-group checkpointing remain.

The current 6_3 continuation uses a ceiling of two workers and a 2 GiB reserve.
It can drain down to serial execution and return to two as headroom recovers.
Completed fused halves are restored directly, avoiding a needless restore of
both raw and fused copies of U-left.

Validation: policy hysteresis and bounded ordered dispatch tests; existing
runtime integrity/recovery/kernel tests; exact complete U/V equality for 5_2
and 6_1 with parallel fusion explicitly forced (threshold 1). These tests do
not establish a speedup for 6_3. Its live worker activity must be checked.

Checkpoint migration uses verified immutable chunks and a new source identity.
The old source, inputs and checkpoint store remain intact. No AWS operations.

A graceful-stop exception previously rewrote an already committed fusion
checkpoint. The new handler verifies the saved index/completion flag and avoids
that duplicate serialization. A regression test requires exactly one save.

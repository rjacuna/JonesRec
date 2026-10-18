# Independent audit: split expensive 6_2 columns

Reviewed 2026-10-17 after `58709a12`. No production edits, AWS start or long computation performed in this audit.

## What the saved evidence now establishes

The 147.521-second fresh four-worker reference and 149.610-second warm-pool candidate show that pool lifetime was not the important bottleneck for 6_2. They do not refute intra-column parallelism.

I read completed preparation events from the immutable parent SQLite stores (imported events are `kind=event` bindings whose nested `payload.work_task` identifies the input). They give these **per-column evaluation durations**, excluding subsequent parent imports/reduction:

| Column | Cold U | Cold V | Warm U | Warm V |
|---:|---:|---:|---:|---:|
| 0 | 6.234 | 7.251 | 6.294 | 7.240 |
| 1 | 11.045 | 10.876 | 11.275 | 10.804 |
| 2 | 17.901 | 22.828 | 18.324 | 23.003 |
| 3 | 32.718 | 33.361 | 33.365 | 33.748 |
| 4 | 38.741 | 40.244 | 39.617 | 40.986 |
| 5 | 58.913 | 56.327 | 59.937 | 57.149 |

The current ascending submission order starts column 5 after column 1 completes. **Longest-first scheduling is a cheap first control:** it could save roughly 11–13 seconds per phase under a fixed-duration scheduling model. That is a model, not a measured speedup; contention and parent imports change real time. Return values must still be reduced in original column order. Use saved work counts rather than mutable elapsed time for reproducible ordering if desired.

The much stronger lower bound is that longest-first alone still waits for the 56–60-second column. Splitting that column is therefore a sound next experiment, provided split overhead and added work are measured.

The largest saved columns have 167/166 crossings. U:5 has 11,552,371 packed updates and 6,548,186 template updates; V:5 has 10,740,317 and 6,166,443. These are not just huge independent scalar loops: state grouping and polynomial interning are substantial phases too. Measure them separately inside the selected kernel.

## Recommended first split: destination-owned layer arithmetic

The current `compact_packed.step` has three stages:

1. Scan compact states in sorted order, compute smoothing transitions and merge equal `(target, polynomial_id, shift)` template coefficients into `groups`.
2. Iterate those groups and call `packed_polynomial_burden.add_shift` into a polynomial per destination state.
3. Intern equal completed polynomials globally and freeze the next frontier.

Split stage 2 **by destination state**, rather than by arbitrary group index or crossing smoothing. Every contribution to one destination goes to the same task. Preserve contribution order inside each destination, and retain each source polynomial once per chunk by ID. Return immutable descriptions of completed destination polynomials.

The parent gathers results in the original destination insertion order, computes the same signatures, and globally interns the pool once. That preserves polynomial sharing across chunks and the exact adaptive packed-integer arithmetic path. A chunk must never hand a destination to two workers: that would require an extra polynomial merge with potentially different transient digit widths and extra work.

Use more chunks than workers (start with 8 or 16 chunks for four workers). Weight destinations by the sum of referenced polynomial bin counts, with packed integer bit lengths as a refined weight. A deterministic greedy partition or consecutive chunks in a cost-ordered destination list is preferable to equal destination counts. Persist the split plan/hash so changes in scheduling cannot create an ambiguous resume identity.

**Potential loss:** each layer is a barrier, while initial template grouping and final global interning remain serial. Serializing the whole frontier pool to every task at every layer is likely expensive. Send only referenced templates; use the existing bounded transport/spill facility and measure bytes. Do not start by introducing shared mutable memory or duplicating the entire polynomial pool per boundary state.

## One global pool is essential

`P.evaluate` currently loops entirely inside a column worker. `parallel_backend.width` deliberately disables nested maps in children. Simply adding `ordered_map('frontier',...)` inside that loop either runs serially or, if that guard is defeated, oversubscribes and risks Store/session fork safety.

A production work-conserving design requires a **parent-owned continuation scheduler**:

- A diagram continuation owns the frontier, layer, source/input identity and checkpoint state.
- It emits either a serial-small layer/block or several destination-chunk tasks.
- One fixed module-level dispatcher handles both ordinary column blocks and chunk tasks; no inherited changing closure.
- Completion of all chunks of a layer permits its global intern/freeze and the next layer; unrelated ready diagrams may run meanwhile.
- Scheduling uses one worker budget and byte/memory admission budget for all diagrams/chunks.
- When only a heavy column remains, it can use all available workers without creating another pool.

This is more work than the minimal experiment. For a quick correct pilot, evaluate selected expensive columns in the parent with a single inner pool and run other columns in separate outer batches. It meets the process cap and tests whether stage-2 splitting has enough speedup to justify the continuation scheduler. It may lose total time by reducing inter-column overlap; report that honestly. For example, cold U:5 split at 2x plus a separate batch still waiting ~38.7 seconds for U:4 is about 68 seconds before overhead, only slightly below the existing 71.6-second U phase. It needs a strong inner speedup or better overlap to pay off.

A more practical staged alternative is checkpoint-yielding column continuations, but each yield must be explicit and parent-coordinated. Do not signal arbitrary live Python state for migration. Resume only from a validated immutable frontier manifest; do not read a worker's in-progress SQLite connection or mutable frontier.

## Alternatives and why they are second choices

- **Partition by source templates:** can save template transmission, but produces partial destination polynomials that require expensive parent merging. It complicates preserving the exact contribution order and may increase transient state. Compare only if destination partition payloads dominate.
- **Fix one or more crossing smoothings and sum branches:** algebraically valid by linearity if factors are exact, but duplicates suffix contraction and loses sharing between branches. This is a time-for-parallelism trade, not a free split. Keep only if measured total arithmetic growth remains small enough and peak memory fits.
- **Split the initial frontier into independent suffix runs:** similarly duplicates suffix work and removes cross-partition sharing. It is simpler operationally and can improve a straggler, but violates the goal of retaining current sharing efficiency unless the loss is explicitly measured.
- **Use a binary contraction tree:** the repository already has tree engines; changing contraction strategy is a separate plan-selection experiment. It must beat the saved enhanced presentation, not be credited merely for using more workers.
- **Thread the Python kernel:** the kernel performs Python dict, tuple and arbitrary-integer operations. Do not expect CPU scaling from ordinary Python threads without a proven GIL-free native kernel.

## Exactness and recovery gates

Before the full comparison, test single-layer equality against serial `step` on real saved frontiers and synthetic cancellation/widening cases. Check boundary bytes, state-to-pool IDs, packed coefficients, bounds and final decoded polynomial; aim for identical serialized frontiers when contribution order is retained. Include several chunk counts, arbitrary completion order, zero contributions, large signed integers and winding varint keys.

Chunk work IDs bind source identity, diagram ID, layer number, prior frontier hash, split-plan hash and destination range/IDs. Workers write private immutable shard facts. A layer commit is visible only after all expected chunks are verified and the globally interned frontier is durably stored. Interrupting midway loses only unfinished chunks; completed facts can be reused only under matching identities. Never publish a partial layer as a complete frontier.

Do not write a complete frontier snapshot for every small task. Preserve the existing outer checkpoint cadence plus bounded recoverable chunk receipts; measure their cost. If a chunk is skipped because already complete, label recovery separately from a fresh timing.

Full validation still requires all 32 saved diagram polynomials, U/V equality against saved references, U persisted before any V evaluation, the exact forward matrix and six zero annihilation residual entries. Replay and Hhat remain off by default.

## Fair experiment order

1. Add per-stage kernel timings and payload/counter measurements only in the candidate experiment, not a new standalone baseline campaign. Reuse existing cold/warm reference and saved inputs.
2. First test U:5 and V:5 on fresh stores with one worker/serial kernel versus four workers/split kernel, same compact representation and checkpoint interval. If splitting does not clearly reduce their ~59/~56 seconds including transport/checkpointing, stop or repair the measured bottleneck before refactoring production scheduling.
3. Test longest-first unsplit as the cheap scheduling control. It distinguishes reducing late starts from actual intra-column acceleration.
4. Run a fresh full 32-diagram four-worker 6_2 comparison with the selected scheduler; time slides, U, V, kernel stages, transport, imports, reduction and algebra separately. Record active worker intervals and parent/child CPU, peak total memory and disk bytes. At least one repeat with order reversed if the difference is small; do not claim a 1–2% single-pair effect.
5. Accept only a total end-to-end improvement, not a prettier CPU-utilization plot. Document any extra arithmetic caused by splitting. If full runtime improves but memory balloons, retain the mode opt-in with an explicit budget.

For r8i the same continuation scheduler can exploit its larger memory allowance, but a wider 16-worker run must use larger chunks and recheck payload/checkpoint overhead. The 24 GiB local machine is a useful bounded prototype; no cloud run or full 8_11 calculation is justified merely by success of a local layer test.

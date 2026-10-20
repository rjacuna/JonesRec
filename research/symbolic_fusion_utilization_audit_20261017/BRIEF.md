# Follow-up brief: parallel work left serial in symbolic 6_3

User request: audit every parallelizable step left serial, the rationale, whether
it constitutes avoidable underutilization while this Mac remains usable, and
whether the rationale still applies on the rented machines. This is a read-only
review. Do not modify or interrupt the active run. Do not start AWS, mathematical
benchmarks, or another certification.

## Current source and live evidence

Repository: /Users/drakezhard/Projects/JonesRec.
Active code: research/symbolic_fusion_adaptive_20261017/.
Live pointer: research/active_63_run.json.
Live directory: research/symbolic_fusion_adaptive_20261017/resume_63/.
Original review: research/symbolic_fusion_architecture_audit_20261017/REPORT.md.
Prior correction/benchmark record: research/symbolic_fusion_runtime_20261017/
{RESULTS.md,REVIEW_RESOLUTION.md,RECOVERY_RESULT.md}.

Measured host: Apple M5 Pro, 18 physical/logical cores reported by macOS, 24 GiB
physical RAM. The user's interactive applications must remain usable. Do not
assume all 18 cores have equal throughput or that current resident RSS includes
compressed/swapped allocations. Recent system swap was approximately 11–16 GiB;
that is system-wide, not all attributable to this run.

Targets from the earlier verified review (not new quota/capacity checks):
- r8a.8xlarge: 32 vCPUs/physical cores, 256 GiB, no local instance store.
- x8aedz.6xlarge: 24 vCPUs/physical cores, 768 GiB, 1 x 1900 GB NVMe;
  quota/availability was pending. Do not imply it is currently launchable.
- The previous r8i work used 32 vCPUs but 16 physical cores/SMT; do not apply that
  topology to r8a/x8aedz.

Prior exact workload results established that the rented r8i could be slower than
this Mac. Higher memory capacity is the principal reason for renting; newer AMD
single-core throughput may help, but clock GHz/PassMark claims are not a matched
Sage/GMP/Singular benchmark. Revisit single-core vs aggregate throughput, NUMA,
memory bandwidth, cache capacity, serialization, warm workers and I/O explicitly.

Current 6_3: rank 7; both U contractions and fusions are complete. U weight
accumulation last reported 187,771/215,440 input states, 15 accumulated channels.
U/V matrices have not been published. Logs are authoritative if they advance.
U-right fusion completed 14,848 groups. The two fusion workers are normally idle
in the present weight stage. Current launch uses --workers 2 --reserve-gib 2
--memory-gib 18 --half-first; 480-second checkpoints. U-first publication is a
requirement. V preparation need not mathematically wait for U publication.
No Hhat-only route and no default optional independent replay.

## Inventory: assess each row, correct errors, and find omissions

Rationale categories: measured (on which workload), local-memory policy, genuine
dependency, implementation gap, or untested assumption. A rationale listed below
is historical context, not a claim that it remains valid for 6_3 or cloud use.

| Step left serial | Parallel work available | Existing rationale / limitation and source |
|---|---|---|
| Independent geometry/marked-plan validation and slide families | Different plans, sides and candidate diagrams can be prepared independently | Preparation mostly uses saved inputs now; avoid regenerating completed work. Exact marked isotopy/framing must survive. Old column workers are not the new fusion execution units. |
| Morse/shear candidate screening | Independent candidate support propagations | Small preparation cost versus launch/IPC overhead; no parallel planner implemented. planner.py:12,30. Replanning a live checkpoint is not automatically compatible. |
| Source/input hashing and source snapshot creation | Independent files | Small setup cost, simple durable ordering; not benchmarked as a bottleneck. resources.py:35; run.py:202. |
| Checkpoint integrity checking | Independent compressed chunks/files | Current Store._verify hashes chunks in sequence; cheap parallel hashing may have a different tradeoff from parallel Sage decoding. checkpoints.py:107. |
| Checkpoint decompression/coefficient reconstruction | Chunks can be decoded independently, then merged with exact duplicate/schema checks | Single-process decode avoids transporting huge Sage objects and excess peak memory. Still an implementation gap, not a dependency. iter_rows/load at checkpoints.py:113–137. 6_3 U-right is 2.50 GiB compressed and took 655.54 s to restore; U-left raw 0.332 GiB took ~102 s earlier. U-left fused 0.654 GiB took 188.92 s. Current code skips reloading raw U-left when fused U-left is complete, but still reloads ALL raw U-right before resuming only unfinished fusion groups. Selective restore/reuse may beat parallelizing the waste. |
| Left and right raw contractions | The halves are independent given geometry/boundary data | --half-workers exists but current schedule is one-half-first to control memory. 6_2 half concurrency 47.078 s versus current-runtime serial control 44.834 s. This is not evidence against concurrency on 6_3/cloud. run.py:145–170; half_worker.py. |
| Successive contraction events | Generally dependent: next frontier needs the previous frontier | Not a free parallel dimension. Investigate commuting/disjoint events or alternative contraction plans only with proof/certified change of basis. |
| Work WITHIN one contraction event | Independent destination coefficient sums; alternatively source partitions with exact partial reductions; topology/coefficient generation also potentially partitionable | Implemented optional kernels, disabled by optimized.py's parallel_stage='fuse'. All-event 6_2 variants exceeded 60–70-second budgets while serial control was 44.834 s. At most 1024 peak states there; 6_3 reached >200,000 and much larger coefficients. Transfer/shuffle/normalization costs do not establish that serial is right at this scale. kernels.py:13,145; native_transport.py:51. |
| One destination's large sum / a single heavy rational operation | Balanced exact partial sums, polynomial multiplication/GCD backends, or native subkernels may expose further parallelism | Risk of extra normalization/expression growth; library thread-safety/backend support and work/span must be checked. Python threads do not automatically parallelize Sage object code. Do not assume changing worker count parallelizes a native GCD. |
| Serial local coefficient generation and caches | Independent label-tuples can be prepared once, partitioned or cached read-only | qi/recouple/twist/exchange caches are per-process, unbounded; shared-memory pointers are not a portable coefficient store. Cache duplication and actual reuse distance need measurement. generic.py. |
| U versus V preparation | Different side computations can overlap, subject to reuse dependencies and U priority | Current execute loops U then V, not merely publication gating. Local memory and preserving U-first/reuse drove this policy. Parallel V can be speculative, bounded and preempted only safely; RAM-rich machines may change the tradeoff. run.py:245. |
| Different fusion groups | Already parallel up to two admitted groups in active 6_3; other ready groups remain queued | Local usability/memory budget, not a mathematical limit. FusionAdmission uses a 2 GiB reserve, 0.75 GiB estimated worker increment, hysteresis; caps are configurable. Assess adequacy of that model and larger-machine policy. native_transport.py:95; fusion_admission.py. |
| Work within a fusion group | Separate destination sums/local-state transitions at each associator stage | Stages themselves form a chain, but each stage is not indivisible. No nested pools; a single shared executor would need a different task plan. Overhead and memory need measurement. recouple_task at native_transport.py:79. |
| Ready fusion work blocked behind an earlier submitted group | Completion-order scheduling and cost-aware queues could improve tail utilization | Current deque yields results in submission order, one outstanding group per slot. It can stall admission/commit behind a slow first group. Checkpoint stores a contiguous group prefix. Out-of-order immutable chunk results/bitmap could preserve recovery without this restriction. No measured load-balancing justification for lexical group order. |
| Fused-half pairing and channel weights — CURRENT HOTSPOT | Each matched state's value*right[state]*fused_norm contribution is independent before reducing; channels can be owned by separate workers or state chunks can return exact channel partials | Currently a single loop and direct rational accumulation; no measured test justifies leaving it serial. Historical concerns: sharing two huge state maps, IPC, partial-sum expression growth, deterministic checkpoints. These are hypotheses, not a proof of unavoidable serialization. run.py:169–185. 15 channel accumulators, 215,440 input states. This is a prime candidate for the audit. |
| Framing factors on completed weights | Independent channel coefficients | Small count (15 here), probably low absolute payoff, but coefficient sizes matter; not measured separately. |
| Insertion moments / U or V columns from weights | Each j uses the same completed channel weights independently | Current loop is serial. Avoid duplicated coefficient serialization and lost algebraic sharing; no parallel implementation/measurement here. Rank 7 means seven required moments per U/V, not 28 independent old diagram jobs. run.py:187–199. |
| Terms and Weyl/Laurent descent within a moment | Exponent groups, Weyl-orbit checks and output coefficient reductions can be partitioned | Current Python dictionary construction is serial. Commutative exact sums permit deterministic reduction; final rational-to-Laurent normalization remains a prerequisite. descent.py:17. |
| Slide-relation validation/normalization | Different relation rows and their coefficients | Small reused preparation; no worker path. quantum_longitude.py:48. |
| Reduction of independently computed insertion columns | Each column can reduce against the same fixed slide relations | SlideReducer.columns uses a list comprehension; no measured rationale beyond small rank/setup/IPC. Within each column, descending-degree reductions are dependent, but coefficient operations need not be. quantum_longitude.py:65,76. |
| Final matrix scaling and coefficient conversion | Independent entries/rows | Usually small matrix dimension, possibly very large expressions; distinguish cheap loop overhead from expensive scalar algebra. run.py:247–250. |
| Checkpoint serialization/compression and disk write | Independent immutable chunks, pipelined encoding/compression, or asynchronous snapshots | Currently serial; consistency, bounded memory, manifest-last publication and writer lock must remain. Coefficients may be mutable/shared internally, so snapshot semantics matter. Incremental reuse of unchanged chunks may eliminate work rather than parallelize it. checkpoints.py:144. Duplicate stop serialization was fixed. |
| Result JSON serialization/checksums and per-file validation | Independent files or entries | Often small; preserve immutable results and atomic publication. Do not parallelize the metadata commit/GC transaction blindly. |
| Downstream longitude identities and exact annihilation | Independent matrix entries, regularity checks, dot products, and component arithmetic within an orbit step | Not all are serial: certify_knot.sage:193–205 already uses ordered_map for inverse-identity columns and :245–250 for regularity when rank>2. Current symbolic runner only builds U/V; it records annihilation_test_started=False and does not wire these downstream stages automatically. Explicitly separate this workflow gap from underutilization. Orbit generation is sequential across powers, but coordinates/dot products can parallelize. Check actual worker defaults, not just availability of ordered_map. |
| Independent verification of saved orbit links, dependence components and regularity conditions | Once witnesses exist, individual links/coordinates can be checked independently even though generating them was sequential | Some older stored/Hhat-route code still checks in loops. Do not re-enable the disabled Hhat route or optional independent replay to create work. Audit the intended U/V+stored-A path and distinguish required exact checks from optional replay. annihilation_checks.py:58, certify_stored_annihilation.py and certify_knot.sage. |
| Cloud export/restore and chunk transfer | Bounded concurrent independent chunks; overlap with computation only from verified immutable generations | Production backup uses serialized chunk operations, historical latency/extra calls were costly. Not running on AWS now. Memory/byte budgets, SHA/checksum verification, manifest-last commit, interruptible export and final durability are mandatory. Inspect deployment/aws_sage/checkpoint_export.py before asserting which transfers are serial. NVMe is scratch, not sole durable storage. |

## Concrete reuse finding, separate from parallelism

For the CURRENT 6_3 frozen design, the U-left event program has length 60 and is
exactly the prefix of V-left (61); U-right has length 175 and is exactly the prefix
of V-right (176), using the same reversed-right convention. However prefixes.py's
current planner only captures a later target if that target is no LONGER than the
earlier source, so it does not initialize these longer V programs from completed
U frontiers. Ask whether a checked extension witness can avoid almost all V raw
contraction. Framing and later eigenvalue actions must remain side-specific.
Do not alter the active source/manifest in place to implement this.

## Measured evidence and interpretation limits

Exact 6_2, 18 generic polynomials + 72 U/V entries, all times include preparation
and verification: serial control 44.834 s; projection+prefix+fusion workers:
2 workers 26.059 s, 4 workers 23.950 s, 8 workers 23.454–23.701 s,
16 workers 23.965 s. Summed process RSS: ~0.817/1.311/2.305/4.299 GiB respectively;
RSS can double-count shared pages and excludes swapped memory. Whole-event
parallel variants were slower; this does not test the current 6_3 weight stage.
Default-path 5_2 and 6_1 plus forced-parallel variants agree exactly with saved U/V.
No rented-machine test of this new symbolic fusion workflow has been run.

## Requested report

Return a stage-by-stage verdict with source evidence:
1. Genuine sequential dependency / justified local limit / avoidable local
   underutilization / cloud-specific opportunity / unmeasured. Do not call all
   idle cores waste, and do not call memory or IPC a universal excuse.
2. State whether the rationale survives on r8a and x8aedz separately; estimate
   useful worker granularity, resident+compressed/swap footprint, bandwidth/NUMA
   implications, and how to reserve enough local CPU/RAM for interactive use.
3. Rank changes by expected TOTAL wall-time reduction, not utilization graphs.
   Distinguish algorithmic work elimination, serialization and parallelism.
4. Propose minimum exact, resumable experiments on saved inputs, with CPU-time,
   wall-time, peak memory/footprint, bytes and checkpoint costs; do not run them.
5. Flag any stale assumption from the earlier audit and any stage missing above.
6. Give evidence from relevant CS literature and industry documentation where
   needed; distinguish published theory, platform facts and our own measurements.

Keep all live computation and checkpoint files untouched. Save your follow-up
report in this directory and send a concise summary back to the parent agent.

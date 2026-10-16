# Local timing of the infrastructure release

Compared `6e3ca302` (previous algebra optimization) with `4885b461` (bounded
transport and warm batches) in isolated source snapshots on the same Mac.
Saved best presentations and frozen input bundle are identical. Replay is off.
Every timed certification used a fresh store and passed exact checks.

Three repeats per setting, alternating order; medians in seconds:

| Workload | Previous | New | Interpretation |
|---|---:|---:|---|
| Single 5_2, whole process | 3.694 | 3.706 | Essentially unchanged |
| Single 6_1, whole process | 4.839 | 4.948 | Slightly slower in this sample |
| Six jobs, restart Sage per job | 13.472 | 13.480 | Essentially unchanged |
| Six jobs, new warm workers | 13.472 | 11.304 | 16.1% less time; 1.192x throughput |

The batch was 3_1, 4_1, 5_2, 6_1, 5_2, 6_1, with two concurrent jobs and four
requested workers per job in every setting. Warm runs retain two worker
processes across jobs; cold runs start a fresh Sage interpreter for each job.
The warm timing includes its parent/interpreter and worker startup/shutdown.
Thus the batch benefit does not come from giving it more concurrent jobs.

Inside the single-knot process, computation medians were 2.065 -> 2.013 for
5_2 and 3.125 -> 3.244 for 6_1. The infrastructure release is **not a new
single-knot algebra speedup**. Its observed timing benefit is amortized startup
in a batch. Its memory/recovery benefits are tested separately.

`results.json` contains all raw timing records; `summary.json` includes ranges.
`compare.py` reproduces the experiment into a new output directory (change OUT
before another invocation). The retained snapshots/results live under
`out/local_logistics_timing_20261017`. There were 66 timed fresh certifications
and two untimed warmups. No AWS machine or S3 operation was involved.

Stage-label caveat: these frozen revisions' generic map timing hook also labels
nested exact-check maps as diagram stages. This comparison uses total measured
computation and outer process wall time, never a sum of overlapping stage rows.
No claim about EBS latency, live S3 throughput, 6_2/8_11 scaling or statistical
significance of the small single-knot differences follows from this experiment.

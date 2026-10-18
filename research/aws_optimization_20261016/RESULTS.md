# Completed direct r8i optimization session

All measurements use the same r8i.8xlarge, prepared Sage image and frozen best-known presentations. Each timed case starts with a new store and includes U/V construction, exact reference comparison, longitude checks, annihilation and independent replay. No 6_2, 8_11 or Hhat computation was run.

## Controlled repeat results

Three fresh trials per cell, 16 requested workers. The final pool is capped by the number of available jobs. The second repeat reverses baseline/candidate order. Times exclude container/VM startup and final archive transfer; they include checkpointing and durable U/V publication. These are warm-runtime/storage measurements, not cold-boot comparisons.

| Knot | Original median | Optimized median | Speedup | Optimized range |
|---|---:|---:|---:|---:|
| 5_2 | 29.304 s | 5.331 s | 5.50x | 5.294–5.342 s |
| 6_1 | 48.915 s | 8.961 s | 5.46x | 8.914–9.021 s |

## What changed

1. Bounded batching of immutable source facts and checkpoint pieces. FULL synchronization remains enabled. All pieces are durable before their checkpoint manifest is visible. For the isolated 5_2 case, batching reduced measured Store transactions from 4,472 to 205.
2. A scoped connection per evaluation, closed on exit. Transactions still commit separately; connections cannot cross thread/process boundaries. Pool sizes no longer exceed the available jobs.
3. Exact meridian substitution after clearing coefficient denominators once. This avoids termwise fraction-field normalization. The old formula, both signs, inverse transport and matrix action are checked by tests.
4. Direct sparse construction of stored-operator Laurent coefficients. All five operators match the original termwise formula, including canonical printed coefficients.
5. Reuse of verified source records from the immutable parent store instead of copying them into each worker shard. Existing records are hash-checked and their contents compared with expected source text.

The frozen diagrams, skein state transitions, polynomial sharing and exact mathematical acceptance conditions are unchanged. Source changes create new task identities; historical stores were not rewritten or silently migrated.

## Worker sweep with the final implementation

Each setting below has one trial, except 16 workers, which reports the three-trial median. Eight workers was close to sixteen; two workers was slower than one on this small workload. This is a measured choice for these cases, not a universal worker policy.

| Requested workers | 5_2 | 6_1 |
|---:|---:|---:|
| 1 | 6.183 s | 10.697 s |
| 2 | 7.002 s | 11.693 s |
| 4 | 5.805 s | 10.213 s |
| 8 | 5.432 s | 9.087 s |
| 16 | 5.331 s | 8.961 s |

## Disk traffic and useful concurrency

Docker cgroup counters were sampled every 0.25 seconds. The figures below are medians of the available end-of-job samples and lower bounds on bytes actually written; they include SQLite WAL traffic. They are not just final database sizes. The baseline has two sampled repeat runs and the optimized version has three.

| Knot | Original writes | Optimized writes | Reduction |
|---|---:|---:|---:|
| 5_2 | 382.1 MiB | 46.5 MiB | 87.8% |
| 6_1 | 495.9 MiB | 61.5 MiB | 87.6% |

For five distinct knots through 6_1, with four workers per knot:

| Concurrent knots | Whole-batch wall time |
|---:|---:|
| 1 | 33.497 s |
| 3 | 11.809 s |

This is a **2.84x throughput improvement** in one trial per configuration. It is a batch comparison, not a claim that a single knot becomes that much faster. The scheduler bounds parents plus workers to sixteen process slots. Its peak sampled CPU usage was 5.06 CPU equivalents, with 759.4 MiB sampled cgroup peak memory. These small knots still do not saturate all 32 vCPUs or need 256 GiB RAM.

## Final full five-knot run

This separate fresh production run uses the final implementation and sixteen requested workers in a single container. Every row passed U/V reference equality, annihilation, independent replay and U-before-V publication. Times are seconds.

| Knot | U total | V total | Longitude | Annihilation | Replay | Total |
|---|---:|---:|---:|---:|---:|---:|
| 3_1 | 0.926 | 0.398 | 0.150 | 0.110 | 0.238 | 1.868 |
| 4_1 | 1.129 | 0.559 | 0.173 | 0.270 | 0.490 | 2.668 |
| 5_1 | 4.095 | 1.752 | 0.430 | 0.219 | 0.715 | 7.262 |
| 5_2 | 1.588 | 0.626 | 0.562 | 0.885 | 1.488 | 5.208 |
| 6_1 | 1.853 | 0.724 | 0.849 | 2.180 | 3.062 | 8.764 |

## Verification and retained work

- Eight compact-frontier tests include every selected 5_2 input, interrupted recovery, corrupted checkpoint rejection, legacy import and immutable-parent source reuse.
- Store/process tests cover immutable conflicts, bounded batches, atomic imports, scoped connection ownership and a killed writer with pending work.
- Exact substitution tests cover randomized rational functions, both directions and old/new matrix action; operator coefficients are compared for all five frozen families.
- Across the experiment, 94 fresh full certification runs completed successfully. Six harness/setup attempts failed and are excluded: four profiler pickling failures, one unreadable profiling input, and one unittest invocation of a script with no test cases. The corrected invocations passed. See MISTAKES.md §15.
- All top-level twobridge Python sources and certify_knot.sage in the selected remote snapshot were hash-compared with the local files. Raw timing rows and source hashes are in `results.json.gz`.
- Derived source directories retain the original `bundle_manifest.json` as base-bundle provenance. The archive’s `results/control/source_manifests.json` records the actual files including every experimental override; use it for reproduction.

Instance `i-01951a86ccc5830e1` is confirmed **stopped**. The session finished within the one-hour deadline (stop verified 29.2 minutes after the start request). The independent watchdog was then retired.

Persistent EBS volume: `vol-02d996fe9993a1367`. Private S3 prefix: `s3://jonesrec-037997917226-usw2/optimization/20261016/`. The 750,094,434-byte full archive contains trial stores, checkpoints, matrices, certificates, logs, source snapshots and control history. The compact report was downloaded; the full archive is retained on S3 and EBS, not duplicated locally.

Full archive SHA-256: `27197063bdf4174fb413617eac6e70722c9bd3271fd43929fd370107809f134a`.

Core implementation commits: `cdfbcd78` and `a5751ffe` on `awsoptimization`. This work does not establish a speedup against the newly optimized native Mac code or feasibility for 6_2/8_11. Those remain separate scaling measurements.

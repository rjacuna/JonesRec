# Completed optimized AWS benchmark

One fresh run per knot on `r8i.8xlarge`, 16 physical cores / 32 vCPUs,
256 GiB RAM, up to 16 workers, using the frozen saved presentations.
All five exact U/V comparisons, annihilation checks and independent replays passed.
U was durably published before V evaluation began in every run. No Hhat, 6_2 or 8_11 run.

Times in seconds. U/V totals include evaluation, reduction/construction and publication.

| Knot | U total | V total | Longitude | Annihilation | Replay | Total |
|---|---:|---:|---:|---:|---:|---:|
| 3_1 | 12.027 | 3.889 | 4.929 | 0.221 | 0.367 | 21.477 |
| 4_1 | 12.712 | 4.438 | 0.481 | 0.507 | 1.026 | 19.213 |
| 5_1 | 16.311 | 5.761 | 0.954 | 0.317 | 1.357 | 24.749 |
| 5_2 | 15.876 | 4.932 | 1.312 | 2.824 | 4.184 | 29.183 |
| 6_1 | 19.161 | 5.386 | 2.327 | 9.752 | 12.099 | 48.823 |

Detailed stages (seconds):

| Knot | U evaluation | U construction | U publication | V evaluation | V construction | V publication | Reference check |
|---|---:|---:|---:|---:|---:|---:|---:|
| 3_1 | 8.056 | 3.939 | 0.032 | 3.817 | 0.057 | 0.015 | 0.006 |
| 4_1 | 9.160 | 3.520 | 0.032 | 4.355 | 0.067 | 0.015 | 0.013 |
| 5_1 | 12.257 | 4.037 | 0.018 | 5.563 | 0.184 | 0.015 | 0.015 |
| 5_2 | 12.024 | 3.823 | 0.029 | 4.797 | 0.119 | 0.016 | 0.019 |
| 6_1 | 15.217 | 3.912 | 0.032 | 5.208 | 0.161 | 0.017 | 0.056 |

Total knot work: **143.445 seconds**. Container wall time, including imports and orchestration: **150.351 seconds**.

The first launch failed before any knot computation because of bind-mount ownership;
this was fixed and the same instance resumed within its original two-hour deadline.
Every reported knot run started with an empty computation store. Timings exclude
VM bootstrap, the failed startup, and final archive transfer. No repeated timing trials.

Instance `i-01951a86ccc5830e1` was confirmed **stopped** after automatic preservation.
Persistent data volume: `vol-02d996fe9993a1367` (100 GiB, encrypted gp3).
Private S3 bucket: `jonesrec-037997917226-usw2`.
Prefix: `benchmarks/optimized-through-61-20261016-b3b013f4/`.
Outputs: `results.tar.gz` and `status.json`; inputs: `source.tar.gz`.
Result archive SHA-256: `34bb430f36aa72b3b324d5cff2ed622a7a998f72683577e9668259c80e1f0475`.

The archive was downloaded and its SHA-256 checked. It contains per-knot SQLite
stores and parallel shards/checkpoints, U/V exports, certificates, replay stores,
timing event logs, and host resource samples. The source/input archive is stored
separately under the same S3 prefix. Keep both for replay/recovery.

The compute bundle uses commit `b3b013f4`; the UID/GID-aware host supervisor
uses commit `44213d00`. Full immutable binding hashes and raw timing rows are
in the result archive; this directory stores only the compact audit receipt.

The largest recorded Docker memory sample was 531.8 MiB (33 samples, roughly
every five seconds). This is a sampled cgroup working-set observation, not a
measurement of the exact peak or of all host memory.

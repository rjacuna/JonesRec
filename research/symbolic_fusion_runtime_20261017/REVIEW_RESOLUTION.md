# Resolution of the symbolic-fusion architecture review

The original 6_3 computation is stopped. Its source and checkpoint are preserved.
This successor was tested locally, starting with 5_2 and 6_1 before 6_2.
No AWS computation or 6_3 diagram evaluation was started during validation. A subsequent user instruction authorizes resuming 6_3 locally after the checks.

## Correctness and recovery fixes

| Review finding | Implemented resolution |
|---|---|
| Printed rational functions made restoration extremely slow | Streamed sparse numerator/denominator coefficients; no field expression parser or normalization on trusted structural restore; explicit legacy importer |
| Final event could be saved as incomplete | Final frontier and completion flag committed together |
| V completed before U matrix became available | U reduction and immutable matrix publication precede V publication; tested publication order |
| Existing results were trusted by existence | Source/input/runtime identity, checksums, parent binding, and immutable publication receipts checked on reuse |
| Partial writes, stale chunks, competing writers | Atomic manifest-last publication, readback verification, exclusive writer lock, latest-generation cleanup and orphan recovery |
| Source identity omitted imported code and runtime | Saved transitive local source dependencies and Sage/Python/platform versions |
| Linux peak RSS units were wrong; peak was treated as current use | Normalize peak units; use current process-tree/cgroup memory for pressure checks |
| Fixed 256-GiB-machine caps underused larger machines | Scale multiworker thresholds to actual container limit; retain explicit reserve |
| Failed or stopped parallel work could hang shutdown | Signal siblings, retain last complete frontier, bounded shutdown grace and terminate remaining workers |
| Completed channel weights caused unnecessary raw-frontier reload | Resume directly from verified completed weights; apply framing exactly once |

Nineteen runtime regression tests cover these failure paths and exact forward/reverse
parallel kernels. Five memory-policy tests cover the scaled thresholds. The full
workflow tests compare exact generic polynomials and U/V matrix entries, not sampled
colors. Insertion moments beyond those needed by the matrices are included in the
6_2 comparison to match the prior symbolic experiment's work scope.

## Implemented performance experiments

- Denominator-cleared sums: measured and retained as an option, not made default.
- One-half-first and two independent half workers: measured, not assumed beneficial.
- Persistent pools for source/destination events and recoupling groups; bounded
  optional disk task cache; private native Sage-object IPC as an alternative to
  structural transfer. Persistent checkpoints always use the checked structural codec.
- Exact reuse from identical U/V event prefixes: proof is induction from the same
  initial boundary and orientation through identical deterministic local steps.
  Framing corrections and insertion eigenvalues remain separate.
- Bounded support-only Morse-shear search, including 16 candidate shears for 6_2.
  Selected shear -10 beats +10 in operation count with the same peak support.
  This is a best measured candidate, not a proof of global optimality.

All-event parallelism and disk task caching were slower on 6_2 and are not the
recommended execution profile. Recoupling-only parallelism does help; measurements
are recorded in RESULTS.md and the immutable per-variant verified.json receipts.

## Remaining scope

The review's NUMA placement, NVMe spill and S3 transfer concurrency recommendations
require measurements on the actual rented machine; they are not claimed tested on
this Mac. No machine was started. Alternative fusion trees, native arithmetic
kernels and global contraction-order optimality remain research, not correctness
fixes. An allocation within one symbolic operation can exceed a reserve before the
next boundary check; this code does not promise impossible absolute OOM prevention.

Legacy source hashes and checkpoint digests are verified, but the old experiment
never recorded all external dependencies. Migration records that provenance gap
rather than retroactively claiming it was pinned.

The successor-store promotion was also checked on all ten saved 5_2 phases: exact state/weight and boundary equality, new identity, original retained. It copies only verified immutable chunks and publishes new manifests; it does not bypass identity checking on the old store.

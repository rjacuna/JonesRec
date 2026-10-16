# Compact boundary states: 6_1 validation and production integration

The comparison uses all 26 selected assembled inputs from
`research/burden_minimum_20261015/6_1/polished.json.gz`. Every timed evaluation
must reproduce the independently saved `merged_polynomial` exactly. Neither
benchmark starts matrix construction or annihilation certification.

## Kernel experiment

`benchmark.py` compares the previous packed step with the isolated compact
prototype. Three fresh processes per representation each perform one cold and
five warm full-family evaluations. A separate tracemalloc pass measures
Python-tracked peak allocation, excluding preloaded inputs and plans.

The completed `trials_1792131269561860000/summary.json` records:

| Measure | Previous packed | Compact prototype |
| --- | ---: | ---: |
| Median warm family time | 0.369522 s | 0.362860 s |
| Cold family plus plan setup | 0.373577 s | 0.367850 s |
| Peak Python-tracked allocation | 1,554,464 bytes | 1,107,470 bytes |
| Process peak RSS | 258,523,136 bytes | 258,637,824 bytes |

The warm improvement is 1.80%; Python-tracked peak allocation falls 28.76%.
This is a modest timing gain, and process RSS did not improve. It is not an
estimate of matrix construction or certification speed.

## Default evaluator

`prepare_shared.evaluate(spec, store)` now selects packed polynomial sharing
with compact boundary states. `representation='legacy'` explicitly retains
the previous tuple representation. `compact_boundary.py` implements the
encoding and local transitions; `compact_packed.py` implements shared,
read-only polynomial pools and durable checkpoints.

At each layer the boundary is fixed and sorted. Each perfect matching is
encoded by visiting its smallest unpaired endpoint and storing the partner's
boundary index and two signed winding labels. The omitted first endpoint is
therefore uniquely recoverable. Small values use byte lanes; arbitrary Python
integers use a signed variable-length encoding. This is a lossless change of
representation, with no truncation or assumed winding bound. Local transitions
perform the same edge attachments, two smoothings, and signed winding sums as
the previous evaluator. Polynomial coefficient arithmetic is unchanged.

Frozen frontiers expose read-only mappings and shared polynomial references.
Each checkpoint separately stores the polynomial pool and compact state IDs
in bounded, content-addressed pieces. The metadata commit is published last.
Recovery ignores incomplete writes, validates pieces and boundary encodings,
and resumes the last committed layer. Source and input changes produce new
task identities. Logical digit capacity remains comparable with old receipts;
`stored_bins` reports the smaller pooled storage separately.

Historical checkpoints are preserved. To explicitly import one, pass
`legacy_task=old_task` to the default evaluator in the same Store. Import
requires matching input and source dependencies, with the former
`prepare_packed.py` verified against its byte-for-byte retained copy in
`prepare_packed_legacy.py`. It checks exact polynomial round-trip equality,
pins the imported commit digest, and publishes under a distinct compact task.
Other historical source changes require their own justified migration;
import never silently accepts them. Order-preserving prefix relabeling shares
the immutable pool and changes only the boundary labels.

## Integrated benchmark and tests

`integrated_benchmark.py` runs both production representations on all 26
inputs, including source preservation, immutable checkpoint writes every 20
layers, and final publication. Each trial uses a fresh temporary Store, which
is removed after measurement. Completed trial receipts are saved separately;
an interrupted directory is not a completed benchmark. Run:

```sh
/usr/local/bin/sage -python research/compact_61_20261016/benchmark.py
/usr/local/bin/sage -python research/compact_61_20261016/integrated_benchmark.py
/usr/local/bin/sage -python -m unittest discover -s twobridge -p test_compact_packed.py -v
/usr/local/bin/sage -python -m unittest discover -s twobridge -p 'test_*prepar*.py' -v
```

The compact tests compare every intermediate frontier of all 20 selected 5_2
inputs with the previous kernel, including exact polynomial coefficients.
They also cover arbitrary winding sizes, more than 256 boundary endpoints,
read-only views, interrupted recovery, corrupted checkpoints, immutable
conflicts, prefix relabeling, and source-checked legacy imports.

The completed production-path trials are in
`integrated_1792131431475386000/summary.json`:

| Measure | Previous packed | Compact default |
| --- | ---: | ---: |
| Full preparation, median of three processes | 4.863565 s | 4.958099 s |
| Reusing all completed results | 3.740718 s | 3.757112 s |
| Saved checkpoint polynomial bins | 4,253 | 3,285 |
| Temporary database bytes | 3,395,584 | 3,452,928 |
| Packed applications plus template additions | 224,580 | 224,580 |

Thus complete preparation is 1.94% slower in this small-family measurement.
The compact format saves 22.76% of checkpoint polynomial bins, but separate
pool/state metadata makes the total small SQLite store 1.69% larger. Neither
figure predicts large-frontier disk usage. No reduction in arithmetic work is
claimed: the encoding reduces representation overhead, not the state sum.
The earlier `integrated_1792131381014597000` directory is an interrupted trial
and is excluded from these numbers.

`production_benchmark.py` repeats the kernel-only timing and allocation
measurement using the actual frozen production frontiers, rather than the
initial prototype. `source_snapshot.json.gz` preserves all local Python
sources used by these measurements, including untracked local dependencies.

The actual production kernel results are in
`production_1792131497405192000/trials_1792131497405584000/summary.json`:

| Measure | Previous packed | Frozen compact production |
| --- | ---: | ---: |
| Median warm family time | 0.354982 s | 0.363844 s |
| Cold family plus plan setup | 0.357264 s | 0.375959 s |
| Peak Python-tracked allocation | 1,554,464 bytes | 1,146,510 bytes |
| Process peak RSS | 257,703,936 bytes | 258,490,368 bytes |

The frozen implementation reduces Python-tracked peak allocation by 26.24%,
while warm runtime increases 2.50%. The prototype's small speedup does not
survive this integration; the default currently buys smaller state storage
and pool sharing, not a demonstrated 6_1 time reduction. This distinction is
why both prototype and actual production measurements are retained.

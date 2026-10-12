# Software architect review — 2026-10-13

Independent read-only follow-up review of commit 2a494260 and the full
longitude workflow. No jobs or code changed by the reviewer.

The route is a reasonable exact algebraic certification path for small
two-bridge knots, with simpler checks than the H-residual route. It is not yet
engineered for reliable unattended large-frontier runs. No evidence was found
that the five recorded small-knot annihilation checks are false.

## Confirmed issues

1. **Pin inputs before expensive work.** `certify_knot.sage:155–165` constructs
   geometry before selecting A and reading honest J(2). Missing values or bad
   revisions can waste days; a new preferred operator during a run changes
   what is ultimately checked. Read and preserve A, J(2), their hashes and
   selection criteria at launch and pass pinned values throughout. Calibration
   currently reads J(2) twice. Also, `annihilation_inputs.py:22` calls as_uri on
   an unresolved operator DB path, so a relative `--operator-db` fails late.
2. **Freeze the entry source.** `.sage` intentionally lies outside the broad
   Python manifest. The final barrier at `certify_knot.sage:174` checks only
   that Python manifest, while the script repeatedly reads its on-disk bytes.
   Editing it during execution can associate new bytes with previously loaded
   functions. Snapshot/hash once at launch and verify at publication. Preserve
   old identities; use explicit reuse/migration receipts when needed.
3. **Remove frontier memory amplification.** `u_laurent_engine.py:178–193`
   keeps an old-frontier items list, a new accumulator, copied normalized
   coefficient dictionaries and the last batch result through checkpointing.
   Add a serial fast path, safely normalize/filter in place, and release old
   references before persistence. Parallel batches should remain bounded and
   release returned dictionaries promptly. Measure peak RSS, not just states.
4. **Expose and use independent column scheduling.** The new builder's lines
   97–99 are serial; workers currently reach frontier batching. Expose selected
   stages in receipts and reuse column/slide scheduling. Do not automatically
   run several huge columns together. State guards remain unlimited and stops
   remain user-controlled.
5. **Retain external exit diagnostics.** `certification_progress.py:43` catches
   Python exceptions but cannot record SIGKILL or interpreter crashes. Add an
   external launcher retaining launch/PID identity, exit code/signal and last
   complete checkpoint, without a timeout or automatic stopping policy.
6. **Test interrupt behavior.** `parallel_backend.py:117` always shuts down
   with wait=True; queued cancellation does not stop a long running batch.
   Define user-stop propagation and retain completed artifacts; distinguish
   interruption from mathematical failure and record worker exit details.

## Storage and progress

Earlier problems with partial shard publication, imported-default database
routing and invisible imported events have been repaired. Store.merge now
imports a complete fact set atomically. Checkpoint chunks publish the manifest
last, validate counts/hashes and retain the previous complete checkpoint.

This is streamed serialization of a **resident** frontier, not out-of-core
contraction: `skein_checkpoints.py:81` reconstructs the whole dictionary.
In the current 6_2 attempt, saving layer 85 took about 212 seconds, compared
with roughly 277 seconds for the preceding five crossing updates. Saving
layer 90 took about 166 seconds. Optimize canonical encoding, hashing and
transaction batching while preserving deterministic chunks and publication
ordering. A user-selected checkpoint cadence can trade I/O for redo cost
without deleting earlier checkpoints.

## Certificate/replay assessment

The direct checker uses the actual empty-vector orbit and stored coefficients;
it does not cancel left factors. Semilinearity, index conversion, mirror
meridian transport and positive-color denominator checks appear consistent.
Geometric identification remains a trusted premise. Ambiguous J(2) matches
need independent convention justification.

Cached checked_result replay proves idempotence, not an independently executed
verifier. Add a separate verification-only reader for exported certificates.
The current default-one-worker regression does not establish parallel
determinism or safe interruption of the full longitude route.

## Recommended order

Pin/validate inputs and entry source; retain exit/signal receipts; reduce
serial frontier copies; measure compute versus persistence and peak RSS;
then add explicit column/frontier scheduling and parallel regressions.
Optimize rational empty-orbit arithmetic later if profiling warrants it.

Small-knot success establishes neither large-knot feasibility nor an ETA.
No changes to the active 6_2 worker, and no restart of the user-stopped 6_3
or 8_11 jobs, were recommended as part of this review.

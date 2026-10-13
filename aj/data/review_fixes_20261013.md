# Code-review fixes implemented — 2026-10-13

The user authorized implementation after the earlier read-only review.
Four corrections are now in the working tree.

## Changes

1. **Worker shard identity survives supervisor snapshot paths.**
   `parallel_backend.code_fingerprint` recursively normalizes `co_filename`,
   including nested functions and comprehensions. Executable code,
   constants, names, line information, explicit work keys and item identity
   remain bound. The new routing schema is `parallel-item-v2`. A regression
   kills a real worker after it commits an unmerged checkpoint, recompiles
   the same function at the next attempt's path, and verifies checkpoint
   reuse. A changed nested function produces a different fingerprint.

2. **Consumed Future results are released before the queue refills.**
   Completed futures are popped from `ready`; both the Future and the
   consumed result references are dropped promptly. The caller may retain
   results intentionally, but the generator no longer retains the previous
   batch. A deterministic immediate-completion pool uses weak references
   to verify all four consumed payloads are gone before the next submission.
   The pending-work bound and exact shard merge behavior are unchanged.

3. **Automatic discovery pins both operator revisions through checking.**
   Every post-discovery certifier path receives the H and A revision IDs
   selected for its task. The certifier reloads those exact database rows.
   The new end-to-end test publishes a newer preferred H and a deliberately
   false preferred A between discovery and checking. The completed exact
   trefoil certificate and independent replay both retain the original
   revisions. Witness-only entry continues its existing selection behavior;
   no in-progress automatic discovery occurs on that path.

4. **Only the residual recurrence needs a nonvanishing leading numerator.**
   Producer and independent verifier now require H's coefficients to be
   defined, without requiring H-leading to be nowhere zero. The checks on
   R-leading, trace beta, all denominators, orbit identities and independently
   computed initial residuals remain. The certificate schema is version3,
   shared by discovery and producer instead of duplicated literals.
   A full certificate and independent replay succeed for `(s-1)H` on the
   trefoil; its leading coefficient vanishes at index0. Its independently
   checked residual multiplier is derived from `E R H`, with no poles on
   the nonnegative index orbit.

The existing CRT cohort test's worker stub was also updated to accept the
production `store` keyword; its certifier stub now asserts revision pinning.

## Validation

All three original failure regressions failed against the pre-fix producer
and passed after the fixes. The H-leading regression also reproduced its
previous rejection before being expanded to full certification and replay.

- 15 standard-library tests: `test_parallel_backend`, `test_skein_store`.
- 4 Sage `Upgrade` unit tests: operator schema, handedness/source barrier,
  trefoil quotient/frontier migration and parallel equivalence, running-pool
  interrupt cleanup.
- 5 Sage regression scripts: `test_stored_annihilation_revision_pin.py`,
  `test_stored_annihilation_fresh.py`, `test_automatic_annihilation_crt.py`,
  `test_annihilation_cohort_driver.py`, `test_h_leading_regularity.py`.
- `git diff --check` passed.

The standard-library run emitted existing non-failing SQLite ResourceWarnings.
No large-knot benchmark was run. New certificate bindings and exports in the
regressions use temporary stores; these tests do not add a new large-knot
annihilation claim.

## Existing work and version boundaries

Before edits, 274 Python source files and the longitude entry script were
copied to `out/skein_sources/before-review-fixes-879bc1ca30f1db4c/`, with a
SHA-256 manifest. No production database or existing checkpoint was edited,
renamed or deleted, and no stopped job was restarted.

The stable shard identity fixes restarts **within the new version**. Existing
version1 shards and old source-bound tasks retain their original identities;
they are not silently relabeled as version2 results. Reusing those facts
under new producer sources still needs the existing explicit import and
geometry/domain-checked frontier migration, or replay with the preserved
original sources. This preserves the mathematical provenance boundary.

## Triangulation approach checked

[Dimofte Section5.2](https://arxiv.org/html/1102.4847v3) still requires
noncommutative elimination. [Brown–Jordan Remark1.7 and Section1.4](https://arxiv.org/html/2505.14836v1)
explicitly identify it as the expensive step. The newer paper supplies no
demonstrated speedup for this task. No implementation of that approach or
of the rejected finite-parameter prototype was promoted.

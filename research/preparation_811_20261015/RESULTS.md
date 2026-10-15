# Complete slide preparation for 8 11

All 52 marked slide inputs were evaluated exactly: left and right at core powers 0 through 25. All 26 differences have the required degrees 14 through 39 and leading units, and the actual `SlideReducer` accepted them. U and V matrices and annihilation were not computed.

## Evaluation cost

Preparation defaults to exact polynomial sharing with packed Laurent coefficients. Three paired runs on the selected left power-2 slide gave median evaluation times of 53.16 seconds for scalar sharing and 29.27 seconds for packed sharing, a 44.9% reduction. Median peak RSS was 1.323 GB and 0.459 GB, respectively. These are kernel timings with other family workers active; checkpoint writes and matrix construction are outside the timer.

Each input records packed operations, template additions, and final scalar operations separately. These units must not be conflated with scalar coefficient multiply-add counts. Per-input traces include their shared prefixes, so summing them repeats borrowed work.

## Recovery and verification

Results, source snapshots, checkpoint chunks, and migration proofs are immutable. Caps increase automatically. Exact, order-preserving prefix isomorphisms allow reuse between core powers; 18 completed slides used verified imported prefixes. Both decoder changes retain explicit source-equivalence proofs and preserve previous committed work.

The scalar-sharing and packed kernels match the 20 saved 5_2 reference outputs. Signed coefficients, widening, cancellation, interruption before commit, resumption, and corrupt checkpoints were tested. All selected 8_11 marked move paths, result hashes, source migrations, used prefix frontiers, relation degrees, and leading units were checked.

42 completed stores were archived losslessly with SHA-256 round-trip checks. The family result cache remains live; archived histories can be restored or read through verified temporary views.

## Use the prepared data

`results.json.gz` contains the inputs, exact polynomials, operation traces, and source manifest. `source_snapshot.json.gz` retains the exact source texts, and `MANIFEST.json` binds the code and artifacts by SHA-256. `matrix_inputs.py` loads the complete family and returns the prepared rows for `SlideReducer`. Use these rows with U/V data from the same recorded marked presentation family. The orders are best-found plans; no global minimum is claimed.

See `README.md` for commands, metric definitions, and recovery details. `row_verification.json`, `prefix_verification.json`, `migration_verification.json`, and `bundle_verification.json` contain the audit receipts.

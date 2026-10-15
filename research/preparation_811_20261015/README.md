# Recoverable shared preparation for 8 11

The preparation evaluator uses exact integer Laurent polynomials and shares identical frontier polynomials before expansion. The family runner covers the 52 left and right slides at core powers 0 through 25. It uses the previously selected marked graphs, reversed orders for positive powers, and the improved orders for power zero. Every selected graph is checked by replaying its recorded marked Reidemeister moves.

## Run and recover

```sh
/usr/local/bin/sage -python research/preparation_811_20261015/run.py
/usr/local/bin/sage -python research/preparation_811_20261015/status.py
```

Rerun the same command after interruption. Completed polynomials are reused, and unfinished evaluations resume from their latest committed frontier. The default store is `out/preparation_811_20261015.sqlite`; it is separate from production databases. `--store` selects another store. `--checkpoint-interval` controls the maximum number of completed layers between checkpoints. `--power` selects both slides at one power for diagnosis.

The initial limits are two million frontier monomial slots and 75 million arithmetic updates. Crossing a limit doubles it and emits an append-only event. Exhausting these limits does not discard a slide or restart its prefix. These counters are not estimates of resident memory: polynomial interning, templates, Python allocation, and checkpoint serialization also use memory. A process killed for memory pressure can recover committed work but needs a different execution strategy if the next layer still exceeds available memory.

## Immutable evidence

The task identity hashes the full marked input, its crossing order, the kernel schema, and every Python source file under `twobridge`. Exact source texts are saved in the immutable store. Changed sources or inputs create a different identity. Source changes during a calculation prevent publication of its result.

Frontiers use the existing bounded, content-addressed checkpoint chunks. A separate immutable commit binds the frontier digest, operation counters, trace, and current adaptive limits. A partially saved frontier without this commit is not resumed. The result is published only after the final closed-boundary and source checks. Existing results cannot be overwritten with different contents. Attempt events are separate from mathematical results.

`status.py` reads the store without modifying it and checks result content hashes. `--export PATH` writes an immutable compressed result snapshot; a conflicting existing path is rejected. The store itself retains frontier checkpoints and exact source snapshots. Neither command builds matrices or starts annihilation.

## Why sharing is exact

For a source connectivity state with polynomial P, each smoothing contributes a shifted loop-factor multiple of P to a target connectivity state. Equal P values can be interned even when their source connectivity differs. Grouping contributions by the triple (target connectivity, interned polynomial, monomial shift) adds their integer factors first. Distributivity gives the same target polynomial as applying each contribution separately, including exact cancellations. Different target connectivities are never combined. The specialization merging the two meridian variables is the same specialization as the existing version 3 engine.

The operation count includes both template additions and coefficient applications, plus both final factor products. It does not count hashing, sorting, allocation, checkpoint writes, or integer bit complexity. Reduced counts do not by themselves certify a runtime speedup or a minimum over all presentations.

## Verification

```sh
/usr/local/bin/sage -python -m unittest discover -s twobridge -p test_prepare_shared.py -v
```

The tests compare all 20 previously certified 5_2 polynomials and shared operation counts. They also simulate interruption, resume the exact frontier, exercise adaptive caps, reject conflicting immutable writes and corrupt checkpoints, and reject an inconsistent source identity. The 8_11 power-zero results are checked against their previously verified exact outputs on every run.

## Packed default and the complete family runner

The default `prepare_shared.evaluate` now selects packed polynomial sharing. Pass `kernel='scalar'` to retain the coefficient-by-coefficient shared evaluator. The original `run.py` explicitly uses that scalar kernel; the complete parallel run is:

```sh
/usr/local/bin/sage -python research/preparation_811_20261015/run_packed.py --workers 2
/usr/local/bin/sage -python research/preparation_811_20261015/status.py
```

Each slide has its own immutable store under `out/preparation_811_packed`. The family store contains completed results and links to those checkpoint stores. Rerunning reuses completed slides and resumes unfinished ones. The input manifest always lists all 52 slides. Worker stores are independent, and the parent alone publishes family completion.

The runner defaults to two workers because large frontiers require several GB per process. Increase `--workers` only when memory permits; operation caps are not memory limits. Do not launch overlapping batches for the same slides: immutable writes remain protected, but the duplicate evaluation wastes resources.

Packing groups the A coefficients of each fixed pair of x and y exponents into a signed balanced-base integer. Every bin carries a rigorous upper bound on the absolute value of its coefficients. Before any addition or integer multiplication, the representation widens when the resulting bound would reach half the base. Exact digit extraction can tighten a conservative bound before widening. This prevents carry ambiguity; there is no numerical interpolation or probabilistic equality test. Crossing parity allows consecutive digits to represent powers of A squared. The polynomial and its connectivity are still separate, and sharing never merges different target connectivities.

Packed checkpoints retain the digit widths and coefficient bounds. Pieces are content addressed and commits are published last. A fixed ordering of source states makes resumed and uninterrupted arithmetic traces agree. The tests include coefficients beyond 64 bits, negative coefficients, complete cancellation, automatic widening, corruption checks, and equality of resumed and uninterrupted results and traces.

Packed updates count integer operations on whole bins. They must not be compared as if they were scalar coefficient updates. The slot telemetry counts the base digits needed to store the packed integer magnitudes in the old and new frontiers. Signed borrowing means this is not an upper bound on expanded monomial support, and it is not a resident-memory measurement. Final scalar multiplications are reported separately. Runtime comparisons require like-for-like timing.

## Reusing exact prefixes across core powers

`reuse_prefixes.py` compares processed crossing graphs with one distinct stub for each boundary edge. It requires identical crossing order, port order, internal edges, and winding labels, and a strictly increasing relabelling of all involved half-edges. These conditions preserve every frontier transition, its sorted state order, polynomial sharing, digit bounds, and operation trace. An exact comparison with a separately computed frontier at another core power validates the implemented relabelling on each side before reuse begins.

The coordinator imports a source checkpoint only into a slide that has not started, retaining an immutable proof with the source commit digest and port map. It publishes the target checkpoint through the same commit mechanism as ordinary evaluation. Final framing factors remain those of the target slide. Imported prefix costs remain in each slide's standalone cost trace; summing those traces therefore counts reused work repeatedly. The import proofs and resume events identify work that was actually shared between slides.

```sh
/usr/local/bin/sage -python research/preparation_811_20261015/reuse_prefixes.py
```

`matrix_inputs.py` loads a complete family, verifies all result and input hashes and marked move paths, and converts the prepared differences into the exact rows accepted by `SlideReducer`. It refuses an incomplete family. It does not construct U or V or invoke annihilation.

## Source compatible decoder migration

`migrate_bit_decoder.py` handles the specific change from division by powers of two to bit masks and shifts in `digits`. It rejects any other changed source file or any other changed function. The identities `z % 2**k == z & (2**k-1)` and `z // 2**k == z >> k`, including negative Python integers, preserve every iteration of the decoder. The migration also checks 16,000 signed examples and records the old and new source manifests.

Completed results and frontier chunks are transported to new task identities with an explicit equivalence receipt. Existing chunk bytes are rebound through the immutable Store transaction API; coefficients are not expanded or recomputed. Historical results and checkpoints remain available under their original identities. A partial migration can be rerun without replacing existing facts.

The subsequent `migrate_byte_decoder.py` migration preserves the same packed states while using fixed-size byte lanes for 32-bit and 64-bit digits. Other widths retain the bit decoder. If B is the digit base and r_i is a raw unsigned lane, it computes c_i = r_i + carry_i - B carry_(i+1), choosing carry_(i+1) so c_i lies in the balanced interval. The sum telescopes. An extra sign lane cancels the final carry for negative integers and contributes zero for nonnegative integers. Thus the yielded nonzero coefficients equal those of the original balanced decoder. Little-endian, standard-size lane formats make this independent of host byte order.

This replaces repeated operations on a shrinking large integer with one byte conversion and a linear pass through fixed-size lanes. The migration checks the unchanged source outside the decoder, compares 16,000 signed examples, and preserves the complete polynomial outputs and arithmetic traces. The ordinary preparation test suite also checks coefficients beyond 64 bits, widening, cancellation, and recovery. These two migration scripts are deliberately limited to the recorded source transitions; normal recovery uses `run_packed.py`.

The current decoder's paired evaluation benchmark is `benchmark_summary_bytes.json`. It measures the complete coefficient evaluation kernel for the selected left slide at power 2, with three runs per implementation and other family workers active. Checkpoint serialization and matrix construction are outside that timer. Peak RSS includes the interpreter. The earlier benchmark files record earlier decoder versions; their source transitions are retained in the equivalence receipts.

A Cython compilation of the unchanged connectivity step was also tested separately (`native_step_benchmark.json`). It matched 2,000 transitions and reduced that small kernel's timing modestly; it is not part of the default preparation engine. The byte decoder requires only the standard library.

To wait for full coverage, verify all relations and reused checkpoints, audit source migrations, and export one immutable result bundle:

```sh
/usr/local/bin/sage -python research/preparation_811_20261015/finalize.py --wait
```

The finalizer refuses incomplete coverage without `--wait`. It runs the real reducer's degree, leading-unit, and coefficient-domain checks, and verifies the source and prefix migration chains before writing `results.json.gz`. Verification artifacts are idempotent: rerunning must reproduce the same contents.

## Checkpoint storage

The completed powers 0 through 14 can be archived with `archive_completed.py`; these inputs were already complete when the current workers started. Each SQLite file is streamed into gzip, decompressed again to verify its SHA-256 and byte count, and replaced only after the archive and receipt are durable. Active WAL files and stores that change during compression are rejected. This preserves the database bytes and all immutable history while freeing disk space.

The family result cache remains live. The verification tools read archived histories through temporary, hash-checked views, and the runner restores an archived store automatically if it needs to open that case again. Archive and restore use per-store locks. Keep each `.sqlite.gz` together with its `.sqlite.archive.json` receipt; `checkpoint_archives.restore_store(path)` restores the original SQLite path without deleting its archive.

`archive_completed.py --min-power 15 --max-power 20 --receipt archive_receipts_15_20.json` archives a further completed interval. Only select idle stores: stop or restrict any worker batch that could still evaluate those inputs before archiving them. Summary generation combines the immutable receipt files. Exports are also published atomically: a write or publication failure leaves no partial result bundle at the final path, and retrying accepts only identical bytes.

`matrix_inputs.load` and `matrix_inputs.slide_rows` accept either the live family SQLite path or the exported `results.json.gz`. Both paths verify the same input, result, and source-manifest hashes and marked move paths. The final audit compares the portable bundle with the live cache. Use the rows with peripheral U/V inputs from the same recorded marked family.

Finalization also writes `source_snapshot.json.gz`, preserving the exact Python source texts named by the completed family's source manifest, including locally present files outside Git. `MANIFEST.json` binds that snapshot, the result bundle, the audit receipts, and the reviewable code by SHA-256. The source files are rechecked against the completed computation before export.

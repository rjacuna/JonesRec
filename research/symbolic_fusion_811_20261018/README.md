# Local 8_11 symbolic-fusion attempt

Uses the production v1.38.0 symbolic U/V evaluator. The saved enhanced family's
28 marked move paths were replayed, both zero-core peripheral geometries match,
23 source diagrams have direct geometry bindings, and five retain their saved
parallel-core deletion provenance. All 52 prepared slide polynomials were
validated and reused. The symbolic cut is compiled from this same saved marked
geometry; the old packed contraction orders and frontier states do not transfer
to the fusion representation. No fresh knot projection or naive column sweep.

The local supervisor starts at most two fusion/weight workers. Four GiB of
available memory are reserved, sixteen GiB process-tree RSS is a soft stop,
and critical memory or disk conditions have a final emergency stop. Normal
checkpoints occur after eight elapsed minutes at completed work boundaries.
Only the latest verified referenced generation is retained. A pressure stop
requires explicit resumption; the supervisor never retries automatically.

Startup included a successful checkpoint-stop test at U-left event 1; the
resumed evaluator reads that checkpoint. U is published before V, followed by
the direct stored-A check. No optional Hhat route, independent replay, or AWS
operation is started.

Watch `status.json` for live resources, `fusion.log` for mathematical progress,
and `fusion/checkpoints/*.head.json` for committed progress. `launch.json` and
`inputs.json` bind the exact inputs and driver source. The production runtime
also saves its transitive source snapshot. Completed certificates go to
`A_certificate.json` and `result.json`.

# Repository layout

| Directory | Responsibility |
| --- | --- |
| [jonesrec/](../jonesrec/) | Public Sage notebook API and the interface to the computation workers. Start with `api.py` or the [notebook guide](NOTEBOOK_API.md). |
| [jonesrec/visualization/](../jonesrec/visualization/) | Rendering and layout shared by the notebook objects. `box/` owns box models and paper nets, `planar/` owns projections and grids, and `slides/` owns slide animation and recording. |
| [skein/](../skein/) | Knot presentations, recoupling, and exact or modular Jones evaluation. `cjones.py` and `modjones.py` are the computation entry points. |
| [aj/](../aj/) | Recurrence and operator workflows, including Hologuess dispatch, Jones and operator SQLite stores, pretty-printing, and the knot pipeline. Start with `pipeline.py`, `qholo.py`, or `knot_solver.py`. |
| [twobridge/](../twobridge/) | Peripheral geometry, fusion, and annihilation proofs for two-bridge knots. Start with `certify_knot.sage` or `symbolic_fusion_runtime/`. |
| [minimality/](../minimality/) | Exact algebra and checks for the minimality of an annihilator. Start with the [minimality guide](../minimality/README.md). |
| [lean/](../lean/) | Lean definitions, proofs, and executable checkers. |
| [sites/jonesrec/](../sites/jonesrec/) | Atlas application, data exporters, and offline packaging. |
| [examples/](../examples/) and [tests/](../tests/) | User notebooks and cross-component tests. Geometry and rendering integration tests live under `tests/geometry/`. Engine-specific tests live beside their implementations. |
| [docs/](.) | Current guides and plans. |

## Data

- `skein/data/` contains the bundled bridge presentations. Small exact test inputs live in `skein/fixtures/` and `tests/fixtures/`.
- `aj/data/` and `twobridge/data/` contain checked-in proof inputs and records. Keep the recorded paths and hashes when revising a published or replayable calculation.
- `out/` is local generated state. The working SQLite files are `jonesrec.sqlite`, `jonesrec_ops.sqlite`, and `skein_longitude.sqlite` within that directory.
- Keep one-off run outputs under `out/`. Local deployment scripts live in the ignored `aws/` and `deployment/aws_sage/` directories.

Put reusable code beside the engine that owns it. Add an API example under `examples/` when exposing it to notebook users, and keep a small exact fixture with the tests when it needs a regression check.

# Changelog

## Versioning

[Semantic Versioning 2.0.0](https://semver.org): `MAJOR.MINOR.PATCH`, tagged `vX.Y.Z`.

* **MAJOR** — the stored data or the command interface changes in a way that existing databases or scripts cannot
  follow (a new store layout, a renamed command, a different operator convention).
* **MINOR** — new capability that leaves existing data and commands working (a new knot route, a new solver mode).
* **PATCH** — fixes and speed-ups with no change to what the code can do or to what it stores.

The Lean proof library and the q-holonomic solver have separate maturity milestones within this **shared tag
sequence**, as in v1.29.0 (solver) and v1.30.0–v1.31.0 (Lean). Keep scoped commits between milestones; tag completed
capabilities with a changelog entry recording validation, proof hypotheses and unfinished work. Keep experimental
certificates and unrelated concurrent runs out of a release that does not validate them. Commit locally at tested
milestones rather than accumulating all work until the entire research program is complete.

Everything before `v1.0.0` is `v0.x`: it worked, and much of it is still here, but its answers were not certified
minimal and its stores could be corrupted by ordinary use.

---

## Unreleased

* Use Hologuess FLINT by default for the Habiro recurrence and Jones operator
  when the bridge is installed. The pipeline and both reconstruction commands
  accept `--kernel-backend`. The operator metadata records the selected engine.
* Probe the classical degree estimate and check its neighbouring margin before
  trying the full cap. Reuse Jones evaluations when the interpolation grid grows.
  The four cold knot comparisons reproduced every stored operator coefficient.
  On 6_1, reconstructing both the Habiro and Jones operators took 4.69 seconds
  with the new default and 8.98 seconds with the previous one.

## v1.39.1 — adaptive resident concurrency and bounded event memory — 2026-10-18

* Reuse the existing scaled memory thresholds for worker-owned evaluation.
  Keep partition owners fixed and warm while limiting concurrent tasks. Pressure
  reduces admission; growth requires distinct completed arithmetic work, a
  cooldown, and measured headroom. Checkpoints, restoration and duplicate notices
  do not unlock growth. Preserve a safe concurrency limit across recovery.
* Stream event output in bounded batches and read peer files incrementally.
  Release old input heaps only after all maps finish, retaining the last durable
  checkpoint. A partially reduced frontier cannot become a global checkpoint.
  Clear transient caches and return freed Linux heap pages between these stages.
* Count clean inactive peer-file cache as reclaimable capacity. Keep one-task
  operation available inside the existing single-worker reserve policy, and stop
  resumably instead of automatically retrying when even that task cannot fit.
* Validate exact saved U/V matrices and columns for 5_2, 6_1 and 6_2, cooldown and
  completion gating, single-worker thresholds, streamed-file truncation, and
  recovery after input release and interrupted reduction. Baselines are reused.

## v1.39.0 — worker-owned symbolic fusion default — 2026-10-18

* Make worker-owned symbolic frontiers the default for public U/V construction.
  Actors restore their own checkpoint shards and exchange exact contributions
  through private local peer files; bulk frontiers do not pass through the
  coordinator. Keep the previous central fusion evaluator selectable with
  `--backend fusion-central` on certification commands, or `--backend central`
  on runtime commands. No external Dask dependency is required.
* Publish a global layer manifest only after every shard commits. Pin backend
  and shard count, snapshot actor source, reject incompatible recovery, retain
  the last committed generation, and checkpoint the first completed event plus
  later elapsed-time boundaries. Avoid rewriting unchanged checkpoints and
  release temporary map-output references before merging destination shards.
* Keep U publication before V, exact prefix reuse, optional replay, and the
  existing exact descent, matrix reduction and annihilation checks. Version
  public adapters independently: fusion certification 1.1.0, enhanced 1.3.0,
  longitude certification 2.3.0; resident runtime 1.0.0.
* AWS evidence is stage-specific: direct U-left 324 restoration took76 seconds
  versus 1010 seconds centrally, and event 325 completed in 300.45 seconds while
  the central attempt did not complete it before being stopped. Later event 326 caused
  heavy swapping; this is not a claim that 8_11 is certified or all stages fit.
  The Mac 6_2 prototype was 5.9% slower than its saved four-worker baseline.
* Validate public default dispatch, the central fallback, exact U/V matrices
  and columns against saved 5_2, 6_1, and 6_2 results, cached publication recovery,
  direct shard restoration and interrupted global publication. Saved baselines
  are not rerun; current AWS computation keeps its frozen source unchanged.

## v1.38.0 — symbolic fusion U/V default — 2026-10-18

* Promote the fully symbolic fusion evaluator to both direct U/V certification
  commands. Keep the previous evaluators available through explicit backend
  options; the Hhat route and independent replay remain opt-in.
* Reuse exact U event prefixes when extending V, retain verified immutable
  checkpoints, and publish U before V. Bound parallel V-weight batches and adapt
  admission to available memory with a maximum of two weight workers.
* Include validated presentations for 5_2, 6_1, 6_2, and 6_3 and preserve the 6_3
  rank-seven certificate: stored A revision 383 has exact zero residual and
  57 passing regularity checks. Geometry remains trusted; minimality and a
  formal Lean certificate are not claimed.
* Validate public default dispatch, exact prefix continuation and checkpoint
  retention, and full U/V plus annihilation checks on small knots. No AWS
  computation is required by this release.

## Unreleased — character varieties, multiplicity and certification repair — 2026-10-08

* Replace the incorrect Riley and character-component table in `PLAN.md` with
  exact word computations for all 43 two-bridge knots at 7–9 crossings.
  Separate parabolic factors, complex character curves and recurrence order.
* Add the `JonesRec.Character` algebraic development, reproducible certificate
  generators, seven explicit surjections of presentations to the trefoil,
  and nine integral Smith forms with explicit cokernel isomorphisms. `PLAN.md` records validation and remaining work.
* Withdraw the unsupported multiplicity-AJ theorem in `MULTIPLICITY_PLAN.md`:
  characteristic multiplicity also depends on the degree of the boundary map.
  Prove the corrected finite-algebra formula in Lean: characteristic
  polynomials multiply in the concrete quotient exact sequence, agree with
  the Sylvester resultant, and have exponents `e*[E:K(psi)]`. A separate
  generation criterion proves when the minimal polynomial agrees. The
  general peripheral calculations and specialized knot-module comparison remain open.
* Prove full character trace sets for every odd two-strand torus presentation,
  including point realization, irreducible witnesses, separability and a split
  rank-n generic algebra. Evaluate the actual longitude and prove its norm is
  `(L+M^(-4n-2))^n` while its minimal polynomial is `L+M^(-4n-2)`.
  The longitude does not generate the algebra for n>1.
* Construct polynomial-coordinate quotients of the reduced trace algebra and
  identify the Schubert kernel with an explicit radical ideal using the
  Nullstellensatz. Prove character pullback for arbitrary group epimorphisms.
* Check three ORS continued-fraction witnesses and complete peripheral word
  certificates, including longitude cubing for 9_1, 9_6 and 9_23. Prove the
  resulting boundary matrix on the trefoil loci of 9_6 and 9_23, and an infinite
  family of peripheral-preserving odd torus epimorphisms. General ORS and AJ
  are not claimed.
* Construct specialization on the localization of `K[q]` at denominators
  nonzero at the evaluation point. Prove that companion form over this
  regular model preserves equality of characteristic and minimal polynomials;
  retain the counterexample showing that regular entries alone do not.
* Replace three expensive Riley matrix certificates by polynomial-quotient
  Frobenius chains with proved integer coefficient-list checking. Keep the
  same public irreducibility statements and test rejection of corrupt data.
* Fix `aj/certify_minimal.py` so completed factor exclusions remain conditional
  on all-index annihilation. The store's legacy `valid` flag does not prove
  that premise. `certified_minimal` remains false until a verifier supplies it.
  Apply this scope to `mincert.py` and its independent checker too; partial
  checks cannot claim complete exclusions. AJ commands report polynomial
  comparisons. This corrects the unconditional certification wording in the
  historical entries and `NOTES.md` §11.

---

## v1.37.1 — Largest-first knot scheduling — 2026-10-17

* Schedule diagram work largest first for every knot certification, retaining
  original matrix column order. Saved arithmetic counts take precedence;
  core power is the deterministic fallback when counts are unavailable.
* Default the frozen 6_2 runner to this order and allow checkpoint recovery.
  U remains durably exported before V; replay and Hhat remain off by default.
* Local 6_2 comparison: 147.5 to 131.2 seconds with exact U/V and annihilation.
  Destination-split kernels were slower and remain experimental.

## v1.37.0 — Bounded transport and recoverable cloud batches — 2026-10-17

* Bound pending process input bytes and optional estimated working memory.
  Large results use private, hash-checked transient files; small results stay
  inline. Count limits use the actual pool size. Mathematical stores and
  certificate formats are unchanged.
* Add a warm frozen-workload batch runner with explicit job descriptors,
  disjoint stores, core/memory admission, resident-worker reservations, process
  recycling and process-group cancellation. Completed batch inputs are pinned.
* Replace whole-archive cloud export with resumable content-addressed chunks
  and a checksum-verified manifest published last. Checkpoint quiescent SQLite
  WAL before export; retain local EBS on failure. Bound final network work in a
  separate process, and provide a checked restore command.
* Add read-only topology/cgroup diagnostics for the next authorized cloud run.
  Local correctness, corruption, interruption and deadline tests pass; live
  r8i throughput and S3 integration are not yet claimed.

## v1.36.2 — Solver: sparse exact algebra and coarse checks — 2026-10-17

* Check semilinear inverse identities with denominator-cleared polynomial dot
  products, without normalizing a full product matrix solely to test equality.
* Build the meridian-to-index regularity substitution sparsely, clearing
  coefficient denominators once and normalizing the resulting fraction once.
* Schedule independent inverse columns and regularity checks through the
  existing bounded process backend; retain serial orbit transitions and tiny
  rank-two checks. Expose the worker budget in the enhanced runner.
* Reject the measured regressions from cleared general matrix-vector products
  and final residual accumulation; do not introduce whole-orbit fraction-free,
  modular or native-kernel backends without evidence.
* Validation: 24 targeted regression tests; exact old/new algebra comparisons
  on all six knots through 6_2; fresh full U/V certifications through 6_1.
  Five repeated algebra-only comparisons improve 6_2 from 6.83 s to 4.24 s.
  Replay remains opt-in. No AWS run, no new large-knot feasibility claim.

## v1.36.1 — Solver: opt-in certificate replay — 2026-10-17

* Make exported-certificate replay opt-in with `--replay` in the enhanced
  U/V certification and frozen benchmark runners. Default runs still construct
  and store U before V, check longitude identities, and certify exact annihilation.
* Keep the enhanced runner's altered-operator negative control with explicit
  replay. Publish its successful verification separately in `replay_result.json`;
  the construction result no longer claims replay happened unconditionally.
* Version frozen benchmark results as v2, record whether replay was requested
  and completed, and bind that choice to the immutable run inputs. Historical
  v1 timings continue to include replay and are not rewritten.
* Bump longitude certification to v2.1.1 and enhanced certification to v1.1.0.
* Validation: fresh trefoil certifications with and without replay, immutable
  resume/mode-conflict checks, and enhanced CLI/default regression tests.

## v1.36.0 — Solver: pinned minimality searches and optional discovery replay — 2026-10-14

* Add the revision-bound minimality driver, certified numeric-q specialization,
  exact factor/residual checks, generic qHyper/Casoratian fallback and explicit
  conditional results when all-index annihilation of J is assumed.
* `python3 -m minimality serial` skips completed pinned results and performs
  one complete search per successful case. Full discovery replay is opt-in
  with `--replay-discovery`; the explicit `verify` command remains available.
  Separate modular witness checking remains mandatory before acceptance.
* Share optimized exact coefficient shifts/product checks with the pinned Ore
  patch and compute each longitude inverse-check column once. Preserve source
  manifests, immutable packets, and honest trusted-backend/geometric scopes.
* Validation: 25 small targeted tests passed in 1.47 s; the only knot test for
  this default-policy change was 5_2, minimal E-order 4 in 4.29 s with exact
  checks and no repeated discovery. No new large-knot or stress run was used.
* The user-requested stop terminated the serial runner and active 8_13 search.
  Previously completed packets remain unchanged. Assuming annihilation remains
  a conditional mathematical premise; no new Lean certification is claimed.

## v1.35.0 — Solver: resumable memory supervision and certification fixes — 2026-10-13

* Keep fast in-memory contraction as the default. The longitude supervisor CLI
  now watches system memory pressure externally, terminates its own process
  group, waits for recovery and resumes from durable checkpoints. Configurable
  retry and progress limits prevent repeated failure at the same frontier;
  cancellation, source changes and ordinary computation failures do not restart.
* Add opt-in SQLite live frontiers for the v2 and v3 Laurent evaluators, with
  bounded term batches, exact arbitrary-precision coefficients, atomic batch
  resume and streaming checkpoints. Expose machine-specific cache, chunk and
  process-tree RSS limits without changing mathematical result identities.
* Normalize nested worker code fingerprints across source-snapshot paths,
  release consumed Future results before refilling the queue, and close
  parent/progress SQLite read connections explicitly.
* Pin discovered H/A revisions through certification. Correct producer and
  independent verifier to allow zeros of H's leading numerator while retaining
  H denominator regularity, residual-leading nonvanishing and all other checks.
  Share the version-3 residual certificate schema.
* Add the 22-paper literature collection, provenance manifest and mathematical
  shortcut audit. No new general membership shortcut was found. The complete
  finite-parameter pilot was about 110 times slower on 4_1 and was rejected;
  no completed 5_2 result is claimed. Record the local knot limit and benchmark
  stopping rule in `MISTAKES.md`.

Validation: the review fixes passed 19 unit tests and five Sage regression
scripts, including pinned-revision and H-leading certification/replay. Disk
frontiers passed 27 standard-library tests, three Sage integration tests and
two existing longitude regressions, plus full trefoil certification and
independent replay. External supervision passed 24 standard-library tests,
the real 4_1 checkpoint kill/resume test, two existing lifecycle regressions
and full trefoil certification with the default in-memory mode. These suites
overlap; their counts are not a count of distinct tests. Detailed commands,
measurements and scope are indexed in `NOTES.md`.

Limits: disk mode trades runtime for bounded frontier buffering; final matrix
and polynomial phases remain in RAM. The watchdog is sampled protection, not
an allocation ceiling, and restarting cannot make an oversized frontier fit.
Source-bound checkpoints keep their provenance and need explicit compatible
migration or original-source replay. No 6_2 or larger run was launched for this
release. The earlier unreleased character/Lean work remains separately scoped;
this tag adds no new general annihilation or minimality theorem.

---

## v1.34.0 — Lean: all-index Jones and cyclotomic q-holonomicity — 2026-10-01

* `JonesHolonomicity.jones_hasRecurrence` proves existence of a nonzero
  polynomial Ore operator annihilating the actual formal Jones sequence for
  every plat knot presentation. The only input is the presentation and its
  `IsPlatKnot` proof; no source recurrence or guessed annihilation is assumed.
* `CyclotomicHolonomicity.hasRecurrence` proves the same for the actual inverse
  Habiro sequence `HabiroSource.habiroFromPlat`, with all source identities,
  support, inverse-kernel and framing obligations discharged.
* `MixedFactorialRelation.source_multisum_hasRecurrence` completes finite-slice
  summation closure for the mixed factorial/reciprocal grammar, polynomial and
  geometric weights, and quadratic phases. Boundary terms are retained and
  annihilated by induction before generating-field specialization.
* Exact full-source recipes, lattice coordinates, residue assembly and parameter
  transports use the convention Q F(n)=q^n F(n), with q=A^-4 for both sequences.

Validation: full `lake build` passes 9057 jobs. Final J, C and mixed closure
axiom reports contain only propext, Classical.choice and Quot.sound; the new
route uses no sorry/admit, new axioms, native_decide or ofReduceBool.
This is a Lean maturity milestone; the solver release remains v1.33.0.
Executable operator extraction, quantitative mixed-source order/singularity
bounds, guessed Ghat membership and Hhat reduction/minimality remain unfinished.

---

## v1.33.0 — Solver: constructive Ann certificates, reduction and generic telescoping — 2026-10-01

* `aj/ann_cert.py`: for arbitrary nonzero candidate G, construct and exactly verify T G = U P by Ore linear
  dependence; no right-factor hypothesis. Report the required residual window and export the conditional proof.
* `aj/holonomic_state.py`: construct P and exact values from supported polynomial finite-state definitions,
  including sums, products, shifts, weights and prefix sums. Export proofs with those premises discharged.
  Check a finite prefix separately before claiming pointwise annihilation; otherwise report a germ theorem.
* `aj/reduce_window.py`, `reduce_sage.py`, `reduce_search.py`: exact division with denominator clearing, finite
  residual windows, bounded factor discovery and recursive proof composition from one initial recurrence premise.
* `aj/telescoping.py`, `multitelescoping.py`, `rational_identity.py`: bounded rational certificate search,
  modular projection diagnostics, triangular/fraction-free solves, gauge restoration and independent algebra
  export. No failed bounded ansatz is promoted to nonexistence, and local algebra never implies zero boundary.
* `aj/knot_sum.py`, `knot_hypergeom.py`, `habiro_source.py`: presentation-derived sums and shift-ratio adapters,
  including the inverse Habiro source. A local 8_9 H-source identity is verified exactly before and after gauge
  restoration (114.045 s for discovery). It eliminates one internal sum, not the global Hhat recurrence.
* The display states Q F(n)=q^n F(n) for each sequence's index, including C(k); stored coordinates are unchanged.
  Add examples, replay generators, non-knot regressions and independent kernel rejection controls.

Validation: `sage -python tests/run.py --quick` passes all four layers (unit, pretty, solver, pipeline); 31 stored
operators round-trip through the pretty printer. Kernel acceptance/rejection controls pass for residual windows,
state definitions, packed inverses, univariate telescoping and generic rational identities. All 20 included generated certificate
modules pass separate Lean checks (123.92 s); the unfinished `H89LocalAlgebra.lean` is excluded.

Scope: the concrete state exporter requires Laurent-q, polynomial-Q coefficients and exact integer Laurent values.
General presentation-to-Hhat source identification, concrete boundary closure, remaining eliminations, generic
factor lifting and full L9 minimality certificates remain open. The generic operator core has no knot assumptions;
this release does not assert support for every possible constructive q-holonomic presentation.

History audit changes the next implementation step: reuse the already-proved Racah recurrence and endpoints
(`068588e`, `35bddb8`) and `sixjFacts_of_generic` (`f710fac`, v1.10.0), and use the Kronecker-checking approach in
`ListPoly` (`c4ea3ee`, v1.30.0) for large algebra instead of an expanded direct-ring proof.

---

## v1.32.0 — Lean: constructive zero windows, sequence sources and packed witnesses — 2026-10-01

The generic certification foundations, separately from the recurrence-search implementation:

* `Ore/ZeroWindow`, `SingularWindow`, `PolyAction`: a finite zero window implies a zero tail under a proved
  recurrence and leading-coefficient condition; a checked prefix gives pointwise zero. Symbolic-q exponent
  separation supplies a computable singularity bound. Ore composition agrees with the germ action.
* `Ore/StateSequence`, `Telescoping`: a recurrence follows from shifted-row dependence in a defined finite-state
  system; finite-sum telescoping carries support and endpoint obligations explicitly.
* `Ore/HabiroTerm`, `PlatSource`, `HabiroInverse`, `HabiroSource`: the forward kernel's cleared shifts and support,
  the formal plat source, generic triangular inversion, nonvanishing inverse denominators, inverse support and a
  cleared shift identity. The inverse-transform source is linked to the formal plat Jones invariant.
* `Ore/PackedNat`, `Sys/WitnessPacked`: carry-bounded packed modular products and inverse witnesses, with a bridge
  to the existing system-rank witness. These are foundations for the L9 route, not a completed minimality run.

Validation: full `lake build` passes (8,925 jobs); the build's 1067 axiom reports contain only `propext`,
`Classical.choice`, and `Quot.sound`. No generated 8_9 local algebra check is included in this milestone.
Still open: the generated multisum's all-index identification, concrete local boundary discharge and elimination
for Hhat, generic lifting of its proposed factors, and complete packed minimality integration. These theorems do
not assert that a reconstructed knot operator annihilates every color.

---

## v1.31.0 — Lean: the complete Casoratian search (no right factor of order k, from a finite certificate) — 2026-10-01

**`lean/JonesRec/Ore/Sys/`** (26 modules, 9,394 lines; no `sorry`, no `native_decide`, no axioms beyond propext,
Classical.choice and Quot.sound across all 2,834 theorems in `Ore/`; full build passes). The formal version of the
system route of `aj/mincert.py`: `no_rightFactor_of_system` proves that `P ∈ ℚ(x)[E; x ↦ gx]` has no right factor of
exact order `k` from the integer coefficients of `P`, a certificate in the `aj/MINCERT_FORMAT.md` format with
kernel-checked hints, and `SysFacts` (orbit polynomials irreducible over `ℚ`, one `Φ₀` divisibility per orbit).
- W1: the Plücker vector determines the factor (`pl_erase_eq`); `r_n Λ^k C` is polynomial; reduction mod `p` of the
  class system (`ModP`); the orbit-evaluation rank witness (`OrbitEval`, `Witness`).
- W2: twisted edge polynomials multiply at 0 and ∞ (`inForm_mul`, C's Theorem 5), their constants (`edgeData0`,
  `edgeDataInf`); the tropical bounds with integral duals (`Trop`; 515 certificate cases checked by `decide +kernel`);
  the finite-orbit gauge normal form from window unimodularity and crude pole bounds (`Gauge`, `OrbitCert`), with
  orbit separation from irreducible normalised orbit polynomials; no Smith theory.
- W3: Theorem 7 (`Thm7`), the class regeneration on lists (`Cert`, `Dec`; 1,075 classes, 0 mismatches with the
  certificates), the bridges (`CertBridge`), the witness on lists equal to `witnessM` (`WitnessComp`), the headline
  (`System`) and the M7 discharges `Hs_of_noRightFactor`, `Hs_of_cofactor` (`Discharge`).

This replaces both assumptions the checker's ore-based route had (completeness of the order-1 search; the adjoint): the
same theorem covers `k = 1` and `k = n − 1`. Built as a workflow of 11 agents (four pilots, a critic, three landing waves
each independently reviewed; nothing blocking). Still to do for 8_11 in Lean: the certificate data for orders 1, 2, 3,
11, 12, the `SysFacts` (irreducibility over `ℚ` from a Rabin certificate mod `p` needs a transfer lemma; the orbit
polynomials of 8_11 have degree 66 and 82), and cheaper witnesses: one witness at `d = 30` took 4.7 GB in the kernel,
and orders 1, 2, 12 need `d` up to 81, 74, 208.

---

## v1.30.0 — Lean: order 10 of Â(8_11) excluded end to end — 2026-09-30

The first order of a real knot's minimal annihilator excluded entirely in Lean. **`lean/JonesRec/Ore/ListPoly.lean`**:
operators as coefficient lists, and kernel checks of polynomial identities by Kronecker substitution (one evaluation
at `x = 2^K`, with a proved coefficient bound, `eq_of_kron`, `kronCheck_spec`); schoolbook list products in the kernel
took 174 s and 5 GB for one 280 × 280 product, Kronecker substitution a few seconds per identity.
**`lean/JonesRec/Ore/Check/K811/`** (37 files, 12 MB, mostly generated data):
- Â(8_11) as data (457,100 coefficients), `IntCoeffs`, exact order 13, `lc` and `tc` nonzero at `q = 2`;
- the cofactor identity `C D · specAt 2 Â = X' · R` (14 Kronecker checks), `R` of exact order 12;
- `hM`: the matrix of `Check/DCurv811` is the d-curvature of this `R` at `p = 89`, `d = 11`, `x₀ = 19`, so `R` has no
  right factor of order 3, 4, 8 or 9 (`no_rightFactor_of_dcurv`);
- the `q = 1` step: `ε(Â)` has degree 13 and every divisor of degree in `(0, 13)` has degree in `{1, 2, 3, 10, 11, 12}`
  (`M = 3`, reduction mod 13, `(Y + 11)(Y + 2)² f₁₀` with `f₁₀` irreducible by a degree-10 Rabin certificate);
- the window: `R f₂ ≠ 0`, from the table of values.

Headlines (`JonesRec.Ore.Check.K811`): `Hs10`, `no_order10_rightFactor` (over `ℚ(q)`), `frequently_ne_zero`, and
`ann_eq_span_of_remaining`, (M7) for 8_11 with only orders 1, 2, 3, 11, 12 left as hypotheses. Hypotheses:
`PointwiseAnn f` (Â kills `f` at every `N` over `ℚ(q)`, the operator's own certificate) and 13 values of `f` at
`q = 2`. No `sorry`, no `native_decide`; all 1,476 theorems in `Ore/` use only the three standard axioms; the full
build passes. `lean/gen/k811/` regenerates the data byte-identically from the store and `R_8_11_g2.json`.

---

## v1.29.0 — all 31 stored Â certified minimal at q = 2, by certificates an independent checker re-derives — 2026-09-30

**`aj/mincert.py`** (generator) emits, per knot and per admissible order `m` (from the `q = 1` step), one certificate
by the cheapest of four routes, and records which one closed each order:
- **order 0**: a nonzero honest value past the last zero of `tc(Â_g)` at `g^k`;
- **dcurv** (the d-curvature test of v1.28.0): a prime `p ∤ g`, a point `x₀`, the characteristic polynomial of
  `Φ₀(x₀) = C₀(x₀) C₀(ḡx₀) ⋯ C₀(ḡ^{d-1}x₀)` over `𝔽_p` and its factor degrees; applied to the cofactor `R`
  (`Â_g = X R`, order `m` ↔ `k = m − 1`) or to `Â_g`;
- **squeeze**: a characteristic-0 bound on the degree of `c₀` of any order-`k` right factor (from the local data of the
  operator: Newton polygons and twisted edge polynomials at 0 and ∞) against the exact degree of the unique order-`k`
  right factor mod `p` (unique when the characteristic polynomial of `Φ₀(x₀)` has exactly one degree-`k` divisor,
  coprime to its cofactor), checked by exact right division mod `p`; the mod-`p` factor is an artefact of `ḡ` having
  finite order, and its degree grows with `d`;
- **system**: the complete list of candidate classes for hypergeometric solutions of the Plücker system `Λ^k C_R`
  (Theorem 7 of the design study; tropical pole and degree bounds), each excluded by one orbit-evaluation rank witness
  mod `p`; a class holding a known factor is resolved by exhibiting it. No adjoint anywhere: order `r − 1` is `k = r − 2`
  on `R`.

**`aj/mincert_check.py`** (checker) was written from **`aj/MINCERT_FORMAT.md`** and the mathematics alone, without
reading or importing the generator. From the stored `Â` and the honest `J` it re-derives every number: `Â_g`, `Â_g J_g
= 0`, `L Â_g = (c₁E + c₀) R` exactly, the windows, `ε(Â)` and its factorisation, each characteristic polynomial, each
bound, each mod-`p` factor by exact division, and the complete class list for the system route (a missing class
fails), rebuilding every witness matrix. It uses no ore_algebra. Controls (114): tampered certificates, the cofactor's
own order, planted factors `Y·G` (116 records, none accepted) and the unsound product order are all rejected.

**Result.** For all 31 stored `Â` at `q = 2`: 31 of 31 certificates generated (32 min) and confirmed by the checker
(23 s). Of the 106 orders, 31 closed by the order-0 window, 37 by the squeeze, 30 by the d-curvature test and 8 by the
system search (orders 1 of the torus knots 3_1, 5_1, 7_1, 9_1 and of 8_5, and orders 1, 2, 12 of 8_11). The three
knots v1.26.0 left open are now certified: 7_7 (orders 1, 4, 5 by the squeeze; 3, 7 by d-curvature), 8_5 and 8_11
(3, 11 by the squeeze; 10 by d-curvature; 1, 2, 12 by the system search). With the system route alone, every order of
7_7, 8_5 and 8_11 is excluded again, so each has two independent routes. At `q = 3` the seven knots 3_1, 4_1, 6_2, 7_4,
7_7, 8_5, 8_11 are also certified and confirmed. `tests/run.py` layer `mincert`: 3_1, 4_1, 7_4 generated and checked.

**Not certified by this layer.** That `Â` annihilates `J` for every `N` (the operator's own certificate); the
irreducibility of the factors of `ε(Â)` (Sage's factorisation); the paper theorems the routes rest on (the d-curvature
test is formalised in v1.28.0; the squeeze's degree bound and Theorem 7 are not). The Habiro recursions `Ĥ` are not
covered: at `q = 2` some of them appear to have lower-order annihilators, which must be settled over `ℚ(q)`.

---

## v1.28.0 — Lean: the d-curvature exclusion of right factors, with kernel-checked certificates — 2026-09-30

A right factor of an operator over `ℚ(x)` (`q = g`) survives reduction modulo a prime `p ∤ g`; there `ḡ` has finite
order `d`, `E^d` is central, and a right factor of order `k` forces a degree-`k` factor of the characteristic
polynomial of the matrix of `E^d` (the d-curvature, a product of `d` companion matrices), also after evaluation at a
point. So one matrix over `ZMod p` and its factor degrees exclude orders with no factor search.

**`lean/JonesRec/Ore/`** (14 new files, 1,944 lines; `ExtPow.lean` extended; no `sorry`, no `native_decide`; all 1,007
theorems in `Ore/` use only propext, Classical.choice and Quot.sound):
- `DCurv`, `DCurvSpec`: `charpoly_dvd_of_surj` (not in Mathlib), `E^d` central, `D/DP ≅ Fⁿ` by remainders, the
  d-curvature matrix `dmat` (column companion; the row-companion product in the other order is unsound, found by the
  controls), `exists_monic_factor_dmat`, and specialisation through Gauss's lemma for monic divisors.
- `QShiftPow`, `GaussP`: `σ` of finite order when `ḡ^d = 1`; the p-adic Gauss valuation as a `GaussData`, so
  `exists_rightFactor_modp`.
- `DCurvGlue`: `no_rightFactor_of_dcurv`, from the integer coefficient lists of `R`, `p`, `x₀` and a charpoly
  certificate, with a computable matrix `C0L` the kernel evaluates.
- `CertFp`, `Rabin`: characteristic polynomials by LU certificates; irreducibility over `ZMod p` by a matrix Rabin test.
- `ExtPow`: the cofactor route split into `exists_rightFactor_of_leftFactor` and the new discharge
  `not_smul_of_leftFactor_noRightFactor` (the old `not_smul_of_leftFactor_extPow` keeps its statement).
- `Check/DCurv811*`: the certificate that excludes order 9 for the cofactor `R` of `Â(8_11)` (hence `m = 10`), for the
  explicit matrix at `p = 89`, `d = 11`, `x₀ = 19`; its link to `R(8_11)` over `ℚ` is not yet in Lean.
- `Pluecker`, `Adj`: the Plücker vector of a right factor is a hypergeometric solution of the exterior power of the
  companion system, for every order (the start of the Casoratian search without an adjoint); the adjoint, kept as a
  fallback.

The certificates were found by a Sage probe: on the open knots the test excludes `m = 10` for `Â(8_11)` and `m = 3, 8`
for `Â(8_5)` (through the cofactor `R`); on `Â` or `Ĥ` themselves it adds nothing to the `q = 1` step. `R(8_11)`
keeps a 2-dimensional scalar block modulo every prime tried, so its orders 2 and 10 need a characteristic-0 argument.

---

## v1.27.0 — Lean: the minimal annihilator of an integral q-holonomic sequence, from a certificate; the checker's windows — 2026-09-30

**`lean/JonesRec/Ore/`** (12 files, 2,928 lines, no `sorry`; all 427 theorems in it use only propext, Classical.choice
and Quot.sound). For `f : ℕ → ℤ[q^±]` and `Â ∈ ℚ(q)(x)[E; x ↦ qx]` with coefficients in `ℤ[q][x]`, of exact order `r`,
killing `f`, (M7) `ann_eq_span_of_certificates` proves `ann(f) = Dq · Â` from: `f` not eventually zero; `ε(Â)` of degree
`r` in `L`; a set `S` containing the degree of every divisor of `ε(Â)` strictly between `0` and `r` (or a factorisation
of `ε(Â)` into irreducibles over `ℚ(M)`); and, for each `s ∈ S`, a rational `g s ∉ {0, ±1}` with `lc(Â)` nonzero there
at which no right factor of `Â_{g s}` of exact order `s` kills `f_{g s}`. On the way:
- germs of sequences as a module over the Ore ring, and the annihilator ideal generated by any annihilator of minimal
  order (`ann_eq_span`);
- a Gauss lemma for Ore polynomials under reduction, giving the specialisation at `q = g` (M4,
  `no_rightFactor_of_spec`) and the `q = 1` step (M5, `rightFactor_order_dvd_eps`; Garoufalidis–Koutschan Prop. 4.3);
- Cauchy–Binet, Casoratians and exterior powers (M6, `extPow_rightFactor`), with the hypothesis "W kills every
  Casoratian" proved from one vector identity built from the companion matrix (`extPowAnn_of_vec`), so no
  exterior-power algorithm is trusted;
- discharge lemmas for order 1, for a list of order-`s` factors, for an exterior power and for the cofactor route
  (`not_smul_of_leftFactor_extPow`, Garoufalidis–Koutschan Thm. 4.8).

Not yet formalised: that the factor searches' candidate lists are complete, and the adjoint route; so no knot is
certified in Lean yet.

**`aj/certify_minimal.py`: windows.** The Lean review found that the order-1 and order `r − 1` tests, and the choice of
the cofactor `R` for exterior powers, took any nonzero value of `v = P J_g` as "P does not kill J_g". That is a
statement about the tail of `v`: `v` satisfies `Q v = 0` with `Â_g = Q P`, and a zero tail runs backwards only to the
last index `k` with `tc(Q)(g^k) = 0`. A nonzero value now counts only past that index (`window_test`; `order0_test`
already did this, and now finds the index exactly instead of by a floating-point logarithm), and a factor that is
nonzero only before its window is flagged. `aj/test_certify_window.py` (unit layer): a constructed `v` that is nonzero
on indices 0..3 and has zero germ. Rerun of all 62 operators: no verdict changes (every window starts at index 0);
Â 28/31 and Ĥ 26/31 certified.

---

## v1.26.0 — minimality certified for 28 of 31 knots: a fixed ore_algebra search and the Garoufalidis–Koutschan procedure — 2026-09-30

**`aj/ore_patch.py`.** A runtime patch for ore_algebra 0.5's q-case `right_factors(order=1)`, which is incomplete as
shipped: the local data at x = 0 and ∞ use the Newton-edge polynomial without the twist `c_b q^(γ·C(b,2))`, the merge at
infinity ignores γ, and the pruning over-counts when a class of solutions has dimension ≥ 2 (at q = 2, stock 0.5
returns nothing for `(Q − 3x).lclm(Q − 5x)`). `install()` refuses any other ore_algebra version or changed source, and
the patched search accepts only q ∈ {2, 3, 5}, where `aj/test_ore_patch.py --full` checks 996 operators: 0 missed
factors, 0 non-factors, 0 overlapping classes.

**`aj/certify_minimal.py`.** Every step a certificate rests on: lc and tc of Â nonzero at q = g; order 0 and the
order-1 right-factor search on Â; the order-1 left-factor search (order r − 1); the q = 1 step of Garoufalidis and
Koutschan (after removing the content, the q = 1 Newton polygon is horizontal, and a right factor's order is an L-degree
of a divisor of ε(Â), factored in ℚ[M, L]); exterior powers of the cofactor R and of its adjoint for middle orders
(up to binomial 21); a guard that turns a search with an overlapping or higher-dimensional class into CHECK. Factors
over ℚ at q = g suffice, because the minimal annihilator of a sequence in ℤ[q^±] is defined over ℚ(q)(x). Also
`--kind C` for Ĥ (Habiro values computed exactly from the honest J).

**Results.** 28 of 31 stored Â are MINIMAL at every order and degree (7_4 in 28 s, through ∧²R and ∧²R* at q = 2, as
Garoufalidis–Koutschan do it by hand). Open: 7_7 (orders 4, 5), 8_5 (3–8), 8_11 (3, 10, 11). Ĥ: 26 of 31
certified; 8_5, 8_6, 8_9, 8_11, 8_13 have open middle orders beyond the exterior-power cap, and none has an order-1
right or left factor. This supersedes v1.25.0's "(today r <= 2)", which also rested on the unpatched search.

---

## v1.25.0 — operators printed in Garoufalidis' E, Q notation; the minimality checker separates proof from evidence — 2026-09-30

**`aj/pretty.py`.** A q-holonomic operator is printed as `Σ_b a_b(Q, q) E^b` with `(Ef)(N) = f(N+1)`, `(Qf)(N) = q^N f(N)`,
`EQ = qQE`, Q to the left of E: each `a_b` as sign · `q^a Q^b` · the exact factors `(1 ± q^a Q^b)` and `Φ_n(q^a Q^b)` it
has · a core grouped by powers of Q (optionally abbreviated with `max_core`). Styles: unicode, ascii (pastes into
Sage), LaTeX, the stored x-convention, a normalised gauge, and the q = 1 form in M, L as `aj/check_aj.py` orients it.
Every style parses back to the stored operator (`aj/test_pretty.py`: all 62 stored operators). Wired into the qholo
logs, `pipeline.py --show`, `check_aj.py --show` and `opstore.py show`. Example:
`Â(3_1) = (1 - q²Q)(1 - qQ²)E² - q(1 - q²Q²)(1 - qQ + q²(1 - q)Q² - q³Q³ + q⁴Q⁴)E - q³Q³(1 - Q)(1 - q³Q²)`.

**`aj/certify_minimal.py`.** The factor test (order r - 1 at any degree) is a certificate; the rectangle probe
(lower orders up to a q^N-degree span) is evidence only, because a right factor of Ahat can have larger degree than
Ahat (desingularization). A knot is reported MINIMAL (certified) only when every lower order is excluded at any degree
(today r <= 2).

---

## v1.24.0 — plats: the sharp coefficient bound; certified plat runs at the stored colours — 2026-09-30

**Lean.** For every plat knot on `2b` strands, `|coefficient of jonesPolyP| ≤ (n + 1)^{b−1}·3^{n|w|}`
(`abs_coeff_jonesPolyP_le_lin`, `CoeffLinP.lean`), never larger than the crude bound and equal to the Markov bound on
nested plats; `pipeline_sound_sharpP` and `jones_integrality_sharpP` (`SharpSoundP.lean`). The route
(`Recon/CoeffP/`): the explicit coefficients of a cabled crossing in the q-symmetric basis, proved in the tensor model
for both signs and any block sizes (`Xab_place2_pos`, `Xab_place2_neg`), give `3^n` per crossing for every orientation
of the strands at every `A` on the unit circle (`cross_bound_pos_E`, `cross_bound_neg_E`); the Jones–Wenzl box in
coordinates and the projected cup as the inverse of the q-binomial cap pairing (`Cup.lean`); the plat's coefficient
model with cups of weight `n + 1` (`Model.lean`); the value as a sum over `(n + 1)^{b−1}` highest-weight states with
one cup cut (`Cut.lean`, no projector merge needed, because the image is q-symmetric on every cable); the discrete
Cauchy bound (`Norm.lean`). About 3,500 new lines; standard axioms only; no `sorry`; `lake build` gated.

**Python.** `--certify` on plats uses the sharp bound and cites `pipeline_sound_sharpP`; the crude-bound stage stays
only as a recorded fallback. Certified primes at N = 10 / 20 / 30: 4_1 2 / 5 / 7 (crude: 19 / 79 / 180), 7_7
4 / 7 / 11, 8_9 4 / 8 / 13, 9_42 5 / 10 / 14 (crude: 42 / 175 / 401). Certified and equal to the stored polynomials:
4_1 to N = 30, 7_7 and 8_9 to N = 20, 9_42 to N = 12. This supersedes v1.23.0's limit of about N = 12–15.

---

## v1.23.0 — plats: the certified chain for every plat knot, and --certify on the 4-plat and 6-plat routes (crude bound) — 2026-09-30

**Lean.** For a plat on 2b strands with any non-crossing cup and cap pairings (`Engine/Plat/Data.lean`):
- The plat is the trace of its cabled word, braid then the cup-cap word `Eword`, and for a plat knot the 2b projectors merge
  into one along the single component (`Recon/Plat/{Word,Merge}.lean`).
- Integrality: one `jonesPolyP P n ∈ ℤ[A, A⁻¹]` is the plat engine's value at every `A` with `[k] ≠ 0` for `k ≤ bn + 1`
  (`jonesP_eq_eval_engine`), and it is `jonesPolyM` on nested plats.
- The q-variable fact: every exponent is divisible by 4 under `PlatParity P`, a decidable parity that each certified run
  proves by `decide +kernel` (`Recon/Plat/{Twist,QVariable}.lean`); a general proof is not attempted.
- Lê's band with its centre for plats, with the exact cabling lemma `LAP P n = n(platSA P − 1)` and no correction for
  the caps and cups (`Recon/Le/{StatesP,BandP,WindowP}.lean`).
- The crude coefficient bound, which charges each cabled cup-cap letter (`Recon/Plat/Bound.lean`), and
  `pipeline_sound_q_leP` with `jones_integrality_P` (`Recon/Plat/QSound.lean`).
Standard axioms only; no `sorry`; `lake build` gated. The sharp plat coefficient bound `(n + 1)^{b−1}·3^{n|w|}` is
not proved: its route needs a coefficient formula that is checked numerically only, so plat certification is practical
to about N = 12–15 (4_1 needs 7, 19 and 44 primes at N = 6, 10 and 15).

**Python.** `--certify` works on `--bridge` 4-plats, `--plat2b` and the new `--plat W --bottom … --top …`: the sparse
direct-6j engine that Lean's `EngineP` mirrors (not `plat_closure_fast`), Lê's plat window, primes until
`∏ p > 2·jonesCoeffBoundCrudeP`, the all-points and lift checks, and a per-run Lean file that proves the plat is a
knot, the parity, the writhe, the window, the primes and the modulus bound, citing `pipeline_sound_q_leP`. Certified
and equal to the stored polynomials: 4_1 and 5_2 as 4-plats, 9_42 as a 6-plat. Default plat runs try the proved
window first and raise when a plat knot fails there. A link on a plat route is refused cleanly.

---

## v1.22.0 — completeness of the Temperley–Lieb presentation; the tensor model is the non-crossing TL category for every A ≠ 0 — 2026-09-30

**Lean.** Two structural facts about the diagram calculus, over every field and at every loop value, roots of unity
and `δ = 0` included.
- **Completeness** (`TL/Complete.lean`, `TL/Complete/`): the non-crossing matchings model `matchCat δ` is the initial
  Temperley–Lieb category with loop value `δ`. For every `T` with `T.δ = δ` there is exactly one TL-functor
  `matchCat δ → T` (`matchCat_initial`, `lift`, `lift_unique`), and none when the loop values differ
  (`nonempty_fun_iff`); it keeps the closure (`map_tr`) and intertwines the mirror with any dagger (`lift_dagger`).
  Equationally: an identity between expressions in the generators holds in every `TLCat` with loop value `δ` iff it
  holds in `matchCat δ` (`eval_eq_iff`, `tr_eval_eq_iff`). The proof is a diamond lemma on loop-free derivations of
  diagrams (`Ev.unique`); no normal form is chosen. `TLCat.trace_eq_on_gen`: on generated morphisms the closure is
  determined by cyclicity, the Markov property and its value on `id 0`.
- **The isomorphism** (`TL/Faithful.lean`, with `TL/Match/Lead.lean`, `TL/Tensor/Entry.lean`): for every `A ≠ 0`
  the unique TL-functor `matchCat (−(A² + A⁻²)) → tensorCat A hA` is injective (`faithful`) and onto, so the tensor
  model is isomorphic to the non-crossing Temperley–Lieb category (`tensorIso`, a strict isomorphism: identity on
  objects, inverse TL-functor, keeping the closure both ways; unique, `tensorIso_unique`). The images of the
  non-crossing matchings form a basis of every tensor `Hom` (`Tensor.diagBasis`, `Tensor.finrank_HomS`), and
  matrices decide TL identities (`tensor_eval_eq_iff`). The key is a leading labelling of each diagram's image,
  injective in the diagram (`leadL_inj`).
- **Functors and isomorphisms** (`TL/Fun.lean`): `TLFun` moves here from `Recon/MStrand/SignIso.lean` with every
  fully qualified name unchanged, with `TLFun.δ_eq`, `map_tr_of_hom00`, `eq_of_gen`, `surjective`, identities,
  composition, opposites, `klJonesM_eq`, and the structure `TLIso` (`homEquiv`, `ofBijective`, `refl`, `symm`,
  `trans`). The matching helpers `SignIso` shared with the new files move to `TL/Match/Skip.lean`, names unchanged.
- **Model independence without genericity** (`TL/KLJonesIndep.lean`): `klJones`, `klJonesM` and `klJonesP` take the
  same value in every `T` with `T.δ = δ` as in `matchCat δ` (`Match.klJones_eq_match`, `klJonesM_eq_match`,
  `klJonesP_eq_match`; `klJones_tensor_eq_match'` and its siblings in the tensor model, every `A ≠ 0`). So the engine
  theorems hold in every Temperley–Lieb category with loop value `−(A² + A⁻²)`, with no dagger
  (`TLCat.jones_eq_klJones_any`, `jonesM_eq_klJonesM_any`, `jonesP_eq_klJonesP_any`), at the genericity the engines
  themselves need.
- **Weaker hypotheses, same names** (`Recon/CoeffM/`): `klJonesM_tensor_eq_match` drops its validity and
  `[j] ≠ 0` (`j ≤ 2(k + 1)n + 2`) hypotheses; `jonesPolyM_eval_hw_of_model` and its complex version drop the model
  hypothesis `hmod`, now a theorem; `jonesPolyM_eval_hw`, its complex version and `norm_jonesPolyM_eval_le` need
  `[j] ≠ 0` only for `j ≤ n + 2`. Every statement is stronger than before.

Eleven new files, about 2,350 lines including the moved ones; no `TL/` file imports a `Recon/` file. Standard axioms only; no `sorry`; `lake build` gated.

**Tests.** `skein/test_tl_rank.py`, run as the new `tlrank` layer of `tests/run.py` (not with `--quick`): the images
of the non-crossing matchings in the tensor model have full rank for `n + m ≤ 8` at 33 points (`A` a root of unity
of order up to 48, `δ = 0`, characteristics 2, 3 and 5, generic points), with the leading-labelling certificate of the
Lean proof and the closure checked against independent loop counts.

---

## v1.21.0 — any number of strands: the certified chain for closed braids on m strands, through the plat engine — 2026-09-30

**Lean.** Every v1.20.0 headline now has an analogue for the Markov closure of a braid on any number `m` of strands.
The 3-strand theorems are unchanged; compatibility lemmas show they are the case `m = 3`.
- The plat engine computes the Kauffman–Lins invariant of every plat on `2b` strands, with any cup and cap pattern,
  in every Temperley–Lieb category with a dagger (`jonesP_eq_klJonesP_of_qint`). A closed `m`-braid is the plat with
  nested caps, so the `m`-strand statement follows (`jonesM_eq_klJonesM_of_qint`).
- Integrality, with genericity from the engine's own denominators: `[j] ≠ 0` for `j ≤ mn + 1`
  (`jonesM_eq_eval_engine`).
- The q-variable fact (`jonesPolyM_exponent_dvd_four`), Lê's band with its centre (exact cabling lemma on the cable
  functor of any non-crossing matching), and the coefficient bound `(n + 1)^{m−1}·3^{n|w|}`.
- `pipeline_sound_sharpM` and `jones_integrality_sharpM`.

Thirty-three new files, about 10,000 lines, two of them outside the library build. Standard axioms only; no `sorry`;
`lake build` gated.

**Python.** `skein/modjones.py --braid W --strands m` runs any number of strands through the nested plat on a new
sparse plat engine, bit-identical to the dense one and much faster (8_1 as a 10-plat at N = 5: 0.8 s against 21 s;
10_1 as a 12-plat is now reachable). Three strands keep the 3-strand engine. `--certify` works for every `m ≠ 3`,
and for `m = 3` with `--nested`: the direct 6j families the Lean engine mirrors, Lê's window, primes until
`∏ p > 2(n + 1)^{m−1}3^{n|w|}`, the all-points and lift checks, and a per-run Lean check that cites
`pipeline_sound_sharpM`. Certified end to end and equal to the stored polynomials: 3_1 on 2 strands, 4_1 on 3
(nested), 6_1 on 4, 10_1 on 6.

**Fix.** The point filter covers every quantum integer the plat engine divides by: `max(3N + 3, 4n + 2, (b + 1)n + 2)`
for a plat with `b` bridges. The old filter missed it for 4 or more bridges, and for 6 bridges at n = 2, where the
engine could raise ZeroDivisionError. The q-holonomic solver's point filters use the same bound. A one-bridge plat no
longer crashes.

**Data.** The stored 9_42 run and the 7_2 cache are the mirror images of the KnotInfo braid words for those knots;
the polynomials are right for the presentations they were computed from.

---

## v1.20.0 — sharper certificates: Lê's centred window, a linear coefficient bound, genericity from the engine; modjones --certify — 2026-09-29

**Faster by default.** `skein/modjones.py` interpolates on Lê's degree window with its centre, computed from the
braid word's all-A and all-B circle counts, instead of a window centred at 0. Measured at N = 20, with identical
polynomials: 2.3–2.4× faster on 3-braid knots, 3.1× on 4_1 as a plat, and 11.5× on 7_1, which used to widen. On a
3-braid knot word a failed interpolation on the proved window now raises. The point filter asks `q^k ≠ 1` for
`k ≤ max(3N + 3, 4n + 2)`.

**Certified runs.** `--certify` meets the hypotheses of `pipeline_sound_sharp`: the proved window, primes until
`∏ p > 2(n + 1)²3^{n|w|}`, the interpolant checked at every point, the lift checked against every residue, and a
per-run Lean file that re-proves the word, window, prime and modulus facts after rebuilding the library. It is
opt-in and numpy-only. Certified primes for 8_5: 4, 9, 13 and 29 at N = 10, 20, 30 and 70; the stored heuristic runs
used 2–5. The stored runs are not recertified.

**Lean.** Genericity from the engine's own denominators: `[k] ≠ 0` for `k ≤ 3n + 1` instead of `30n + 8`,
including the σ₂-power shortcut the Python uses; `EngineGeneric` is redefined, and every earlier theorem keeps its
statement under the weaker hypothesis. The q-variable fact. Lê's band with its centre, with the exact cabling lemma
`LA w n = n(s_A − 1)`. The coefficient bound `(n + 1)²3^{n|w|}`, down from `3^{|w|n²}16^n`. `pipeline_sound_sharp`
and `jones_integrality_sharp`. Sixteen new files, about 7,600 lines, one of them outside the library build. Standard
axioms only; no `sorry`; `lake build` gated.

---

## v1.19.0 — J_K(N) of a 3-braid knot is an integral Laurent polynomial; the reconstruction arithmetic is verified; a ratrec fix — 2026-09-29

**Fix.** `aj/qhsolve.py`'s `ratrec` now rejects a result whose denominator shares a factor with the modulus (von zur
Gathen–Gerhard, Theorem 5.26). Before, `ratrec(36, 105)` returned `(3, 3)`, and 3/3 is not 36 mod 105. With three
or more primes the search bound exceeds each prime, so a solver prime could divide a returned denominator. The exact
certificate rejects any operator built on such a pair, so no certified operator was affected. `aj/test_qhsolve.py`
has five new checks: the counterexample, the failure mode at the solver's three-prime modulus, soundness, Wang
completeness, and agreement with the Lean mirrors.

**Integrality.** `lean/JonesRec/Recon/`: for every 3-braid knot word, one `jonesPoly w n ∈ ℤ[A, A⁻¹]` is the
engine's value at every generic point of every field (`jones_eq_eval`, `jones_zmod`), with explicit exponent and
coefficient bounds (`jonesPoly_supportedIn`, `abs_coeff_jonesPoly_le`), gathered in `jones_integrality`.

**Reconstruction.** Laurent Lagrange uniqueness, the symmetric Chinese remainder theorem and Wang's rational
reconstruction, each with a proved mirror of the Python function, composed in `pipeline_sound` and
`jones_coeff_of_crt_knot`. At this version `skein/modjones.py` did not meet those theorems' run conditions; v1.20.0
closes that gap.

Fourteen new files, about 3,100 lines, one of them outside the library build. Mathlib had the polynomial Lagrange
uniqueness, the Vandermonde kernel lemma and `Nat.chineseRemainderOfList`; it has no rational reconstruction, no ℓ¹
norm on Laurent polynomials, and nothing on Jones or Temperley–Lieb. Standard axioms only; no `sorry`; `lake build`
gated.

---

## v1.18.0 — the engine computes the Kauffman–Lins skein coloured Jones polynomial — 2026-09-29

`lean/JonesRec/TL/KLJones.lean`, **`jones_eq_klJones_of_qint`**: for every Temperley–Lieb category with a dagger and
loop value `−(A² + A⁻²)`, with `[1], …, [30n+8] ≠ 0`, and every braid word `w`,
`Engine.jones A w n = ((−1)^n A^{n²+2n})^{−writhe w} · ⟨closure of the n-cabled braid w, f_n on each cable⟩ / Δ_n`,
the cabled crossing being the product of elementary Kauffman crossings `A·1 + A⁻¹·e_i`. Instantiated in the
non-crossing matchings model (`jones_eq_klJones_match`, with a new mirror dagger `matchDagger`; there `⟨·⟩` is the
Kauffman bracket, and `matchCat_tr_prod_X` gives the state sum with explicit loop counts for products of crossings)
and in the tensor model (`jones_eq_klJones_tensor`); their only hypotheses are `A ≠ 0` and `[k] ≠ 0`.

Eleven new files (about 2,300 lines): `Crossing`, `Braid` (cabled crossings, naturality, block Yang–Baxter), `Arc`,
`HalfTwist` (Masbaum–Vogel's Theorem 3 in the engine's `twist` form), `BraidRep` (the cabled crossings act on the
y-trees by exactly `Engine.sigma1`, `Engine.sigma2`), `TreeChange`, `TreeClosure` (the closure is
`Σ_j Δ_j tr ρ_j`), `KLArith`, `KLJones`, `MatchDagger`, `KLJonesModels`. The conventions — which crossing is a
positive letter, word order, the engine's basis and row convention — were fixed by exact comparison with the
engine in the tensor model before the design; the one risky lemma (`arc`) was piloted first. Reviewed; the review
narrowed two docstrings to what is proved and made the matchings state sum's loop count explicit.

Over `K = ℚ(A)` genericity is automatic and the theorem is an identity in `ℚ(A)`; the engine's
per-point evaluation mod primes computes the same function faster. What remains outside Lean is classical:
Kauffman–Lins skein invariant = Reshetikhin–Turaev invariant, its knot invariance, and completeness of the
relations. The q-holonomic solver is a separate stage, not part of this formalisation.
Standard axioms only; no `sorry` anywhere in the library; `lake build` gated.

---

## v1.17.0 — layer 3(b): the tetrahedron; the recoupling theory is closed — 2026-09-29

`lean/JonesRec/TL/TetMain.lean` with `TetNet`, `TetPlanar`, `TetLemma2`, `TetLemma2s`, `TetAssembly`, `TetEngine`,
`TetCert`, `TetEngineRec` (about 4,500 lines): **`tetNet_eq`** — for every `T : TLCat K`, the closed network of four
vertices is the engine's Kauffman–Lins tetrahedron, `T.tetNet a b e c d f = Engine.tet A a b e c d f`, for
admissible labels, `T.δ = -(A² + A⁻²)`, `A ≠ 0`, `A⁴ ≠ 1` and nonzero loop values up to the largest strand count.
It follows Masbaum–Vogel (Pacific J. Math. 164, 1994), who use only Wenzl's recursion, but replaces their appeal to
the tetrahedral symmetry by three recursions on a single face, each an identity of maps `e → b ⊗ c`; the Engine side
satisfies the same recursions by a telescoping certificate closed by `field_simp; ring`.

`lean/JonesRec/TL/SixJTensor.lean`: **`recouple_tensor`** — in the tensor model, for `A ≠ 0`, `-(A² + A⁻²) ≠ 0` and
`[k] ≠ 0` for `1 ≤ k ≤ 3n + 1`, every y-tree of the four-punctured disk is `∑_k Engine.sixjDirect A n j i k •
(e-tree k)`. With this the layered plan is complete: layer 5 (`Tridiag`) from layer 4, layer 4 (recoupling theorem
and explicit 6j formula) on both routes, layer 3 (θ and Tet evaluated in the category), layer 2 (vertices, bubble
move, fusion, trees, spanning), layer 1 (the category, in the tensor and the non-crossing-matchings models). No
statement of the recoupling theory is an assumption any more; the only hypotheses are genericity of `A`.

Process: the derivation was mapped from the paper onto the positional interface and every statement checked in
exact arithmetic (tensor model) and symbolically (KL sum) before a line of Lean; implemented in five waves with
compile gates; reviewed (duplicated certificate and Lemma-2 copies removed by tightening the originals'
hypotheses; a redundant hypothesis dropped from the tensor headline). Standard axioms only; no `sorry` anywhere in
the library; `lake build` gated.

---

## v1.16.0 — layer 1, model 2: the non-crossing matchings model — 2026-09-29

`lean/JonesRec/TL/Match.lean` and `TL/Match/{Setoid,Part,Gens,Relations,DiagCat,NC}.lean` (about 2,900 lines):
`matchCat δ : TLCat K` for every field `K` and every `δ : K`, including `0`. `Hom n m` is the free module on
non-crossing perfect matchings, composition is stacking with a factor `δ` per closed loop, the closure counts the
loops of the closed diagram. A diagram is a setoid on the boundary points; composition is the pull-back of the
glued equivalence relation (no path-following, so no termination argument), and associativity with additive loop
counts goes through a single four-layer partition. The category of any family of diagrams closed under the
generators is built once (`diagCat`); the non-crossing family is shown admissible (reachable ⇔ non-crossing,
peeling an innermost arc), and `partCat` (all partitions) is a by-product. API: the diagram basis, stacking and
closure on basis elements, every diagram the image of a positional word (`word_single`, `gen_eq_top`).

Built from a compiled harness whose 38 leaf lemmas were proved in parallel units, merged, split into modules with
compile gates. Standard axioms only; `lake build` gated. Completeness of the relations is not claimed.

---

## v1.15.0 — layer 2 closed: the engine's table is the recoupling matrix of any dagger TL calculus — 2026-09-29

Twelve new modules under `lean/JonesRec/TL/` (`Words`, `Schur`, `OneDim`, `Fusion`, `ShiftL`, `Interchange`,
`Dagger`, `TensorGen`, `TensorDagger`, `Trees`, `EngineFacts`, `Moves`). For any `T : TLCat K` with a dagger:

* the normal form of generated morphisms (cup-words after cap-words), Schur's lemma for Jones–Wenzl idempotents,
  one-dimensionality of the vertex spaces, and the fusion identity `f_a ⊗ f_b = ∑_c (Δ_c/θ) V_c ∘ Vs_c`;
* the two families of fusion trees at the engine's labels, the pairing `tr(†w ∘ v)`, the bubble and theta
  pairings, spanning of both families, and the tetrahedral pairing reduced to the network `tetNet` with no
  isotopy step;
* `moves`: a complete `KL.Moves` instance, and **`recouple_of_TL`**: every y-tree is the combination of e-trees
  with coefficients `Engine.sixjDirect A n j`.

The one input still open is `hTet`, the value of the tetrahedral network (layer 3(b), in progress, following
Masbaum–Vogel). The tensor model has a dagger (`tensorDagger`) and all its morphisms are generated, so the
theorem applies to it. The development was first compiled end to end in one file by a design workflow, then split
into modules with compile gates and reviewed; the review strengthened the headline (the first draft's theorem
only restated scalar fields) and bounded the dagger axiom `dag_cup` to the positions `Cat.lean` constrains.
Standard axioms only; `lake build` gated.

---

## v1.14.0 — layer 2 begins: the bubble move, in the category — 2026-09-28

`lean/JonesRec/TL/Bubble.lean`: for every `T : TLCat K`, `Vs m n p ∘ V m n p = (theta m n p / Δ c) • f_c`
(`bubble`; `bubble_comp` for any continuation; `bubble_engine` with the engine's `Engine.theta / Engine.loop`).
This is the local move `KauffmanLins.lean` and `SixJFormula.lean` take as input, now a theorem: the scalar action
of the `c`-strand algebra on its Jones–Wenzl idempotent (`JonesWenzl.lean`, `A_mul_f`), applied to
`capsN ∘ (f_a ⊗ f_b) ∘ cupsN`, with the scalar read off by the closure and `tr_f`.

`lean/JonesRec/TL/Closure.lean` supplies the fact that makes it apply: partial closure by a cap and a cup stays
inside the Temperley–Lieb algebra. A cap slides through any word in the cap–cups — past a far letter, absorbing a
loop, or through a zigzag while drifting one position — so `cap ∘ word ∘ cup` is a scalar times a word on two
fewer strands (`cap_word`, `cap_A_cup_mem`), iterated over the nested cups (`capsN_A_cupsN_mem`).

Standard axioms only; `lake build` gated; reviewed; checked against the tensor model in exact arithmetic.

---

## v1.13.0 — layer 3(a): the theta net evaluated in the category — 2026-09-28

`lean/JonesRec/TL/Theta.lean` (with `JWExt`, `Planar`, `Kappa`, `Idempotents`, `FirstStrand`, `Key`, `Vertex`,
`ThetaTensor`): for every Temperley–Lieb category `T : TLCat K`, the trivalent vertex `V m n p` is defined
(Jones–Wenzl idempotents on the legs over `m` nested cups), and the theta net `theta m n p = tr (Vs ∘ V)` equals
the engine's explicit `Engine.theta A (m+p) (m+n) (n+p)` when `T.δ = -(A² + A⁻²)` and the loop values involved
are nonzero (`theta_eq`; `theta_tensor` on the tensor model).

The proof is a cap recursion: capping the innermost arc of `V (m+1)` is `κ (m+1) • V m`, where `κ` comes from
expanding the two leg idempotents by Wenzl's recursion — on the last strand for one leg and on the **first**
strand for the other, which needs the reflected Temperley–Lieb structure and the uniqueness theorem of
`JonesWenzl.lean` — and from four planar facts about a cap–cup sandwich; the closed form is a Chebyshev product
identity. Before formalisation the derivation was audited, run symbolically over `ℚ(v)` (125 label triples) and
against the tensor model in exact arithmetic (126 rows): that caught an off-by-one in the first draft of `κ`.
Standard axioms only; `lake build` gated; the landed modules were reviewed adversarially (no confirmed defects).

---

## v1.12.0 — the Temperley–Lieb category: the interface, and the m-strands-to-n-strands model — 2026-09-28

Layer 1 begins. `lean/JonesRec/TL/Cat.lean` is the **interface** `TLC.TLCat K`: a Temperley–Lieb category
presented by positional generators — `cup n i : Hom n (n+2)`, `cap n i : Hom (n+2) n`, `wr` (a strand added on the
right), a loop value, a closure `tr` — with the planar relations (loop, two zigzags, four far-commutation families)
and the trace axioms (cyclic; an added closed strand is a loop; an added strand closed through the last cap–cup
closes the last strand). Written positionally so that no re-association of strand counts is ever needed. From it:
`End n` as a `K`-algebra with the cap–cups `e n i` satisfying the Temperley–Lieb relations (so `JonesWenzl.lean`
applies inside the category, on any block of strands), the closure as a Markov trace, and `tr_f`.

`lean/JonesRec/TL/Tensor.lean` (+ `TL/Tensor/{Basic,Planar,Hom,Trace}.lean`) is **the first model**: strands are
tensor factors of `K²`, a morphism from `n` to `m` strands is a matrix between bit-string bases restricted to the
span of the diagram maps, `wr = ⊗ 1`, cup and cap the Kauffman-bracket tensors, loop value `-(A² + A⁻²)` (the
engine's), closure the quantum trace — cyclic because diagram maps intertwine the pivotal weights, so no basis
theorem or normal form is used. `tensorCat A hA : TLCat K` for every `A ≠ 0`; standard axioms only.

The design was chosen by a panel of independent proposals and critiques (tensor, syntactic, corner-of-TL-algebras);
the critiques also caught a defect in the first draft of the interface (`wr_cup`/`wr_cap` were stated for all
positions and are false at the last one), now fixed. `TL/NOTES.md` records the conventions, the model, and the plan
for the theta-net evaluation (layer 3).

---

## v1.11.0 — layer 4b: the recoupling theorem and the explicit 6j formula, from the moves — 2026-09-28

`lean/JonesRec/SixJFormula.lean`. Until now the recoupling theorem was an input (`Recoupling.expand`,
`Pairing.expand`) with the 6j matrix `F` as data. `KL.Moves` replaces it by what the lower layers will supply: the
bubble move, the theta net, the tetrahedral net (a `y`-tree glued to an `e`-tree evaluates to `Tet`), and that each
family of trees spans the skein module. From these:

* `sixj`: the 6j symbol is **defined** by the Kauffman–Lins formula `Tet · Δ_e / (θ(n,n,e) θ(x,e,z))`;
* `expand`: the recoupling theorem — the `y`-trees expand in the `e`-trees with exactly these coefficients;
  `sixj_unique`: with no others; `expand'`, `sixj_mul_sixj'`: the reverse expansion, and the two matrices are inverse;
* `basisY`, `basisE`: both families are bases (independence from the bubble move, spanning assumed);
* `toPairing`, `sixj_inverse`: the inputs of `KauffmanLins.lean` / `SixJ.lean` are constructed, so the engine's
  inverse relation and the `σ₂` collapse of `Bridge.lean` hold for the symbols of the formula;
* `sixjDirect_eq`: when the network values are the engine's explicit `theta`, `loop`, `tet`, the recoupling matrix
  of the calculus **is** `Engine.sixjDirect A n j`.

Layer 4 is therefore closed on both routes. Left, as the fields of `KL.Moves`: layer 3 (the explicit theta and
tetrahedral nets as evaluations of closed networks), layer 2 (vertices, moves, spanning), layer 1 (the
Temperley–Lieb category, two models). Standard axioms only.

---

## v1.10.0 — layer 4a closed: `SixJFacts` proved, the row recurrence exact at every generic point — 2026-09-28

Layer 4a — the two facts (O) and (P) about the engine's **explicit** 6j formulas, by q-series algebra alone — is now
a theorem. `lean/JonesRec/Engine/SixJFacts.lean`:

* `sixjFacts_of_generic`: `SixJFacts A n j` for every `A` with `[k] ≠ 0`, `1 ≤ k ≤ 6(2n + j) + 8`.
* `sixjRec_eq_generic`: at such `A` the recurrence-built table equals the direct one. Nothing is assumed.
* `sixj_inverse_generic`: `Uᵀ D U G = 1` for `U = sixjRec`, `D = normD`, `G = normG` — the input of
  `SigmaPower.sigma_pow`, which `Bridge.lean` had derived from the recoupling axioms, now from the formulas.

The proof, over `lean/JonesRec/QSeries/` and `Engine/SixJTable, SixJPoly, SixJOrth, SixJWeights, SixJFacts`:

* the engine's table is `fA(a) gB(b) S(a,b)` with `S` Racah's single sum (`entry_eq`);
* `S` satisfies a three-term recurrence in the row index, by a creative-telescoping certificate found in Sage and
  checked in Lean by `ring` (`racah_rec`, and `racah_rec0` for the `a = 0` row);
* (P): `S(amin + r, b) = S(amin, b) R_r(x(b))`, `deg R_r = r` (`racS_poly`, `sixj_poly`);
* (O): with the weights `W(b)` the recurrence symmetrises (`symW`), so `V = M D_W` has `V² = λ 1`
  (`VV_scalar`); the last diagonal entry is a terminating very-well-poised `₆φ₅` sum, proved by a WZ certificate
  (`vwp_sum`), giving `λ = ([n]!³ [j]!)²` (`VV_last`), which is exactly the inverse relation (`sixj_orth`).

Standard axioms only; `lake build` stays proofs only. `lean/certificates/README.md` records the mathematics and the
Sage scripts that produced the two certificates.

Next: layer 4b (the explicit formulas are the recoupling coefficients of the diagram calculus), then 3, 2, 1.

---

## v1.9.0 — `Tridiag` proved, from the layer-4 facts — 2026-09-28

The recoupling theory is being formalised backwards, from the top layer down. Each layer is proved from the
statements of the layers under it, and those statements are then proved in turn. The layers:
5 `Tridiag`; 4 the recoupling theorem and the explicit 6j formula; 3 the explicit θ; 2 trivalent vertices and the
local moves; 1 the Temperley–Lieb category, eventually in two models (maps from n to m strands inside the TL
algebras, and non-crossing matchings).

Layer 5 is now a theorem. `lean/JonesRec/Engine/Tridiagonal.lean` has two results:

* `OrthPoly.three_term`: orthogonal rows that are `φ · P_r(x)` with `deg P_r = r` satisfy a three-term recurrence.
  The argument is the one for orthogonal polynomials, over the finite set of columns.
* `tridiag_of_facts`, `sixjRec_eq_of_facts`: for the engine's 6j table, `Tridiag` follows from `SixJFacts` alone.
  So the recurrence-built table equals the direct one without assuming `Tridiag`.

`SixJFacts` bundles the two layer-4 statements:

* (O) the inverse relation for `sixjDirect` with the weights `normG` and `normD`. `KauffmanLins.lean` derives this
  from the local moves and the recoupling theorem.
* (P) each row is `φ · P_r(casimir)` with `deg P_r = r`, the q-Racah structure of the explicit formula.

Before building on them, both were checked exactly over `ℚ` at `A = 3/2`, for `n ≤ 5` and every total label: 61
rows, no failures. Standard axioms only.

---

## v1.8.0 — the Jones–Wenzl idempotents, formalised — 2026-09-28

`lean/JonesRec/JonesWenzl.lean` proves the Jones–Wenzl theory from the Temperley–Lieb relations alone. It works in
any algebra over a field where `e 1, …, e (N-1)` satisfy them, so it covers every model at once: the Temperley–Lieb
algebra, the Kauffman bracket skein algebra of the disk, any representation. `f` is Wenzl's recursion. For every
`n` whose loop values are nonzero:

* `key`: `e n f n e n = (Δ n / Δ (n-1)) • f (n-1) e n`.
* `main`: `f n` is idempotent, and every cap–cup on its strands kills it from either side.
* `f_comm`, `absorb`: `f n` commutes with the generators it does not touch and swallows every smaller `f m`.
* `unique`: `f n` is the only element `1 + (ideal)` that the cap–cups kill from the right.
* `A_mul_f`: the `n`-strand algebra acts on `f n` by scalars.
* `trace_f`: under any Markov trace, the closure of `f n` is `Δ n`.
* `Δ_eq_loop`: with `δ = -(A² + A⁻²)`, `Δ n` is the engine's `loop A n = (-1)^n [n+1]`.

All of it rests on Lean's three standard axioms only, and `lake build` stays proofs only (9 s).

What this does not yet close: `KauffmanLins.lean` still assumes the bubble move, the theta net and the recoupling
theorem. They follow from the properties above once trivalent vertices exist, and trivalent vertices need morphisms
between different strand counts, which means a model of the Temperley–Lieb category. `lean/README.md` records the
state.

---

## v1.7.4 — `--stop-on-fail`: a fix is confirmed on its knot before the queue moves on — 2026-09-27

The 2026-09-26 queue moved past 8_14, 9_3, 9_6 and 9_7 as each failed. The fixes (v1.7.2, v1.7.3) were tested, but
the reruns were scheduled after the queue, so no knot had yet confirmed them. That is the wrong order. A fix counts
only once the knot that exposed it gets past its failure point.

`aj/pipeline.py --stop-on-fail` ends the queue at the first knot whose stage fails and names the knots not run.
`test_pipeline.py` checks it with a stub stage: the queue stops with the flag and moves on without it. The queue now
runs smallest failure first (8_14, 9_3, 9_6, 9_7), then 9_8 to 9_10, with the flag on.

Confirmed so far: 9_3 rerun on v1.7.3 went past colour 1220, where it had crashed, and on to 1525. Its recurrence
needs more colours.

---

## v1.7.3 — workers capped by memory at high colours — 2026-09-27

`plan_chunk` sized batches from the memory model but could go no lower than one point per worker. At colour 1220
one point is about 1.07 GB, so sixteen workers are 17 GB against a 9.6 GB budget. Since v1.7.1's colour slices,
every worker sits near the top colour at the same time. 9_6's detection grew two points to colour 1220 on sixteen
such workers; it was brief, and the watchdog did not trip, but a rerun at 2000 colours (2.4 GB a point) would have
swapped.

`J_at_points` now also caps the number of workers at `budget / (MEM_BASE + MEM_PER·n²)`, where n is the top colour.
That allows 15 workers at colour 781, 12 at 976, 8 at 1220 and 3 at 2000; below about colour 780 nothing changes.
`test_pipeline.py`'s slice check now also runs under a small budget, and the values are identical.

9_6's rec_C was not found within `--max-colours 1200`. Orders up to 20 are proved empty to their data horizons, and
the next untested box needs 1221 terms. It needs a higher colour cap, which this fix makes safe to try.

---

## 9_5 closed — 2026-09-27

9_5 = b(23, 17), two-bridge.

* **`rec_C`:** order 6, qk-degree 25, 2,666 q-monomials, the smallest `rec_C` in the store. Two primes agree, and it
  certifies against all 24 honest C windows in 8 s.
* **`Â`:** order 12, qN-degree 65, 113,750 q-monomials in 760 cells, 393 s. It annihilates all 18 honest J windows
  exactly over ℤ.
* **AJ holds in the squarefree form:** `ε(Â) = (L − 1)·A_K·[M only]`.

---

## 9_4 closed — 2026-09-27

9_4 = b(21, 5), two-bridge.

* **`rec_C`:** order 16, qk-degree 34, 36,434 q-monomials, 778 s. It annihilates all 14 honest C windows.
* **`Â`:** order 11, qN-degree 102, 131,568 q-monomials in 918 cells, 482 s. It annihilates all 19 honest J windows
  exactly over ℤ.
* **AJ holds in the squarefree form:** `ε(Â) = (L − 1)·A_K·[M only]`.

---

## v1.7.2 — two failures in the queue, fixed — 2026-09-27

**9_3: `RecursionError` at colour 1220.** `ModPoints.qfact` was recursive, with one Python frame per factor. A cold
cache above about colour 1000 went past the interpreter's limit of 1000, because theta needs `[n+1]!` at colour n.
Before v1.7.1 an extension that started that high would have failed the same way. v1.7.1's colour slices made it
likely, since a slice can start at colour 1100. `qfact` now works upwards from the nearest cached factorial,
multiplying the same products in the same order. Checked against the recursive definition from a cold and a partly
filled cache. 8_9's colours 1201..1203 now compute from a cold start at the default limit.

**8_14: `band exceeds 8000 points with every reference cell`, after 9.5 h.** rec_C was found (order 18, degree 29,
433 cells), but its extraction failed. After 3 failed interpolations the solver switched reference cell, even when
that cell's denominator had already been reconstructed and verified on held-out points. Such a failure can only mean
the numerators are wider than the band, and no other reference changes that. So 8_14 cycled through all 433 cells,
never going past 5,798 points, and a larger `--max-points` would not have helped.

* A reference whose denominator has been cleared and verified now keeps widening, up to `max_points`.
* If two cleared references both overflow the cap, the solver stops at once with an error that says to raise
  `--max-points`.
* Switching still happens as before for references whose denominator could not be cleared.
* `aj/pipeline.py --max-points N` passes the cap to rec_C.

Both fixes only change failure paths. `test_qhsolve.py` and `test_pipeline.py` pass, and so do the engine's exact
identity, plat and braid tests.

---

## 8_13 closed — 2026-09-27

8_13 = b(29, 8), two-bridge with p prime, so no epimorphism onto a smaller knot.

* **`rec_C`:** order 14, qk-degree 23, **676,039 q-monomials** in 291 cells, the largest `rec_C` in the store. It
  took **37 primes** (1,137 bits), the most so far. Reconstruction failures fell slowly (261,193 at 6 primes,
  179,100 at 27) and then collapsed: 98,385 at 34, 36,698 at 36, none at 37. The common denominator has degree
  2,290. It annihilates all 16 honest C windows exactly. The run took 38,406 s, resumed from the kernel store after
  the queue stopped at 4 primes.
* **`Â`:** order 15, qN-degree 164, 850,306 q-monomials in 2,418 cells, 7 primes, 14,294 s. It annihilates all 15
  honest J windows exactly over ℤ. On the first prime, 2,087 of 3,124 points came from the kernel store.
* **AJ holds in the squarefree form** (after M → 1/M): `ε(Â) = (L − 1)·A_K·[M only]`.
* **Minimality:** not yet run. `aj/certify_minimal.py 8_13` waits for a gap in the queue (one job at a time).

---

## v1.7.1 — rec_C's detection uses every worker — 2026-09-26

rec_C's detection grows only two points to more colours. `J_at_points` split its work into point chunks only, so
that was two tasks: two busy workers out of sixteen, for hours per growth step. On 8₁₀, growing from colour 400 to
500 ran at 200% CPU with 81% of the machine idle.

`J_at_points` now also cuts the colour range whenever the point chunks are fewer than the workers. This is valid
because every colour is its own closure evaluation. `colour_slices` makes ranges of about equal cost, a colour
costing about N⁴. The two-point extension of 8₁₀ from 450 to 562 runs at 1582% CPU.

* Values are identical to the serial run. `test_pipeline.py` checks fresh points and grown cached points in
  temporary stores, on the 3-braid route (8₁₀) and the plat route (8₉), and the check was run by hand on 8₅ too.
* A slice's own checkpoints are kept only once the slices below it are stored, because the store ignores a block
  above a gap. The parent stores the whole range when the batch returns, so an interrupted two-point growth loses
  more than before, but never more than one batch.
* Patch release: nothing changes in what is computed or stored.

---

## 8_12 closed — 2026-09-25

8_12 = b(29, 12), two-bridge with p prime, so no epimorphism onto a smaller knot.

* **`rec_C`:** order 11, qk-degree 58, 55,174 q-monomials, 4 primes; recorded under v1.6.0.
* **`Â`:** order 15, qN-degree 172, **927,668 q-monomials** in 2,552 cells (margin 136, squarefree shape), 8 primes,
  20,069 s. It annihilates all 15 honest J windows exactly over ℤ. It is the largest operator in the store, and the
  first `Â` run end to end on the kernel store: the earlier run, stopped at 7 primes, had lost everything.
* **AJ holds in the squarefree form:** `ε(Â) = (L − 1)·A_K·[M only]`.
* **Minimality** (`aj/certify_minimal.py`): one order-1 left factor, of type ε(X) = `L − 1`. Its cofactor `R` (order
  14, degree 355 to 360) does not kill J at `q = 2, 3`, and the order-14 rectangle up to span 344 is empty. This is
  the same structure as the other 27.

---

## v1.7.0 — is Â minimal? `aj/certify_minimal.py` — 2026-09-25

A certified Â annihilates J and is the smallest box the solver found; that is not a proof of minimal order.
`aj/certify_minimal.py KNOT...` (all certified knots by default, smallest first) tests the two gaps and writes
`out/certify_minimal/<knot>.json`:

* **Order r − 1 at any degree.** At `q = g`, the tool computes all of Â's order-1 left factors, which are its
  adjoint's q-hypergeometric solutions, with `ore_algebra`. It checks `Â = X·R` exactly, applies `R` to the honest J,
  and types ε(X) by the `q → 1` limit of X's ratio.
* **Orders below r at bounded degree.** An order-(r − 1) rectangle nullspace probe at two primes.

Run on all 27 certified operators at `q = 2, 3`, with span 2·deg. Every Â has exactly one order-1 left factor, its
type is ε(X) = `L − 1`, its cofactor `R` never kills J (`R·J` is a nonzero q-hypergeometric term), and every
rectangle is empty. So Â is `(L − 1)-type factor × inhomogeneous recurrence of order r − 1`, as Garoufalidis and
Koutschan observed for other knots, and no knot has an annihilator of order r − 1.

For 8₁₁ the inhomogeneous operator `R` (order 12, degree 279 to 284) carries the trefoil factor squared,
ε(R) = `(M⁶L + 1)²·f₂·B(M)`, where every other knot has `A_K·B(M)`. Orders ≤ r − 2 at unbounded degree stay open; they
reduce to the irreducibility of `R`. `NOTES.md` §11 has the argument and the caveats.

---

## 8_11 closed, and the first operator whose AJ needs a multiplicity — v1.6.1 — 2026-09-25

Correction (2026-10-08): the former inference of an 8_11-to-trefoil epimorphism
from 3 | 27 is withdrawn; see `PLAN.md`. This historical entry records finite
operator computations, not an all-index minimality or multiplicity-AJ theorem.

* **`rec_C(8_11)`:** order 16, qk-degree 22, 548,943 q-monomials, 34 primes; recorded under v1.6.0.
* **`Â(8_11)`:** order 13, qN-degree 144, 457,100 q-monomials in 1,802 cells (margin 108 of the shape with the trefoil
  factor squared, found by v1.6.0's escalation), 6 primes, 5,074 s. It annihilates all 17 honest J windows exactly
  over ℤ. It is the first `Â` solved against the permanent kernel store.
* **AJ holds up to multiplicity:** `ε(Â) = (L − 1)·A_K·(M⁶L + 1)·B(M)` (with M → 1/M), with `A_K` squarefree as CCGLS
  define it and equal to Culler's table. The trefoil factor occurs **twice** in `ε(Â)`. The other factor, of bidegree
  (60, 10), occurs once.

The multiplicity matches neither standard convention:

| where | multiplicity of `M⁶L + 1` |
|---|---|
| `A_K`, CCGLS's defining polynomial (squarefree) | 1 |
| `ε(Â(8_11))` | 2 |
| SkeinA's generic fibre, the product over components with their map degrees (Cooper–Long's convention) | 3 |

So Garoufalidis' form `ε(Â) = B(M)·(L − 1)·A_K` fails for 8_11 with either convention for `A_K`, while the zero sets
agree. Lê and Tran prove AJ for two-bridge knots under conditions that include the universal character ring being
reduced; a repeated factor is what a non-reduced component would produce. That reading is offered, not checked.

`aj/check_aj.py` gets one `describe()` that the pipeline's AJ stage now shares: it names a repeated factor of `A_K`
and classifies the form as squarefree, up to multiplicity, or other. Its summary no longer claims the squarefree form
for every operator. Over the store: 26 of 27 certified operators satisfy the squarefree form, and 8_11 satisfies it up
to multiplicity. An L-dependent factor that is not `A_K`'s would fail the check.

---

## v1.6.0 — no solved point is lost; boxes with a repeated factor — 2026-09-25

### The kernel store: an interrupted reconstruction resumes

A point's nullspace is the expensive unit of every extraction. For `Â`, whose terms come cheaply from `rec_C`, it is
nearly the whole cost: 38 minutes a prime for 8_12. It lived only in memory, so an interrupted extraction lost every
point it had solved. Stopping 8_12's `Â` one prime from the end threw away seven primes, about 4.5 hours. The engine's
points were always persisted (`jblocks`); the solver's were not.

`qhsolve` now looks every point up in a store before solving it and writes each task's points as the task completes.
A kill loses only the tasks in flight.

* **The caller chooses the store.** The solver knows nothing about knots and picks no location. A store is anything
  with `get_many` and `put_many`. `MemoryKernelStore` is the default and lasts one run, which still saves re-solving
  across the band widenings of that run. `SQLiteKernelStore(path)` is permanent, for any sequence. `qholo` passes the
  permanent one for both `rec_C` and `Â`.
* **It lives in the rec_C store.** The permanent store is a `kernels` table in `out/jonesrec.sqlite`, beside `jblocks`,
  append-only by trigger and WAL like the rest. `jdb` adds the solver's own DDL (`qhsolve.KERNEL_SCHEMA`) to its
  schema, and `JDB().kernel_store()` hands it out.
* **Keys are content addresses.** The key is a hash of everything a point's matrix reads: the prime, the point, the
  cells, the number of windows and the sequence's terms there. One store can therefore serve every sequence and can
  never serve a stale kernel. Raw kernel vectors are stored, because every point is normalised by the reference cell
  before use.

`aj/test_qhsolve.py` gains the check: an extraction interrupted after its first prime stores exactly the points it
solved; the rerun reads them back and gives the operator a temporary store gives; a third run solves nothing; and the
table refuses UPDATE and DELETE. At full size, `Â(6_1)` run twice against the JDB-backed store solves 494 points the
first time and none the second, with an identical operator.

### The `Â` box may need a factor of `A_K` twice

The box is the Newton polygon of `(L − 1)·A_K`, with `A_K` squarefree as CCGLS define it. That is the order
`deg_L A_K + 1` the AJ conjecture predicts. 8_11 = b(27, 10) is the first knot it fails for. Its A-polynomial (equal
to Culler's) has the factor `M⁶L + 1`. Its former attribution to an epimorphism
onto 3_1 from 3 | 27 is withdrawn (2026-10-08; see `PLAN.md`). No tested margin of the squarefree
polygon, up to 433, holds an operator. With that factor squared the kernel has dimension 0 at margin 107 and exactly
1 at 108: `Â(8_11)` has order 13, not 12.

`cmd_ahat` now treats the shape as a bound like the margin. When a shape holds nothing, it raises multiplicities one
factor at a time, least added L-degree first, and scans the margin in the first shape that holds an operator.

Each shape is judged by one probe at its cap. The boxes of one shape are nested in the margin, so an empty kernel
there means an empty kernel below it. The cap probe also names the minimal margin, as `cap − dim + 1`, which is then
verified. 8_11 goes from a 55-probe dead end to 4 probes; 3_1 and 8_8 still choose their recorded margins, 3 and 94.

`aj/check_aj.py` names an L-dependent cofactor instead of reporting "L-degree left over". When the cofactor is made
of `A_K`'s own factors it says so: that is the AJ conjecture up to multiplicity. The result for 8_11 waits on its
extraction.

### The queue of 2026-09-24

The queue ran at 16 workers and 40% of RAM, with a watchdog ready to stop it if free memory fell below 15%; it never
fired.

* **8_11 `rec_C`:** order 16, qk-degree 22, 548,943 q-monomials. The failed reconstructions drifted slowly and then
  collapsed, as 8_6's and 8_9's did, and it took 34 primes (about 1040 bits) and 18,399 s. It annihilates all 14
  honest C windows. It is the tallest recurrence in the store.
* **9_2 closed.** `rec_C` has order 4 and qk-degree 7, 69 monomials, in 2 s. `Â` has order 8 and qN-degree 29,
  6,496 monomials in 216 cells, in 5 s. AJ holds (M → 1/M).
* **8_12 `rec_C`:** order 11, qk-degree 58, 55,174 q-monomials, 4 primes, 9,801 s. It needed colours to 683, past
  the 400 precomputed, so every point went through the engine. Its `Â` (order 15, margin 136, 2,552 cells) reached 7
  primes, with 3,688 reconstructions still failing, and was stopped on request before the kernel store existed. Its
  `rec_C` is kept; its `Â` restarts.

---

## SkeinA v0.2.0 in the loop — 2026-09-22

`aj/knotcells.apoly` now runs SkeinA v0.2.0 (`~/Projects/SkeinA`, its own repository and changelog since today) and
hands it `SKEINA_STORE=~/Projects/SkeinA/store`, so a knot SkeinA has already closed is answered from its store and a
scratch-directory run for a knot outside its tables persists its points and result. The `A(M,L) =` line is unchanged;
`aj/check_aj.py` and `aj/test_pipeline.py` pass against the new engine.

---

## 8_9 closed — 2026-09-22

Two-bridge b(25, 7), composite p, alone on the machine with 12 workers and the 30% budget; no swap-outs at any check.

* **rec_C(8_9):** order 11, qk-degree 22, 245,684 q-monomials in 210 cells; common denominator of degree 1147
  (1207–1208 with the other references); band [−1930, 1930], 3869 points per prime; 24 primes (734 bits) — the failed
  reconstructions drifted 93,632 → 49,152 over the first 18 primes and collapsed to 1,476 at 23, 8_6's pattern;
  certified on 49 honest C windows; 5620 s.
* **Â(8_9):** order 13 = deg_L A + 1, qN-degree 130, 400,258 q-monomials in 1678 cells; band [−993, 993], 1995
  points per prime, 5 primes; annihilates all 47 honest J windows exactly over ℤ; 3001 s.
* **AJ:** holds, (L − 1) · A_K · ℚ[M]. Twenty-five knots closed.

---

## v1.5.2 — rec_C's point cap — 2026-09-22

8_9's rec_C failed after 6641 s with "band exceeds 2400 points with every reference cell". Its common denominator has
degree 1208 whichever reference cell is chosen (three were measured: 1207, 1208, and a third that ran out of band), so
the extraction needs about 2600 points per prime, and the 2400 cap, set when points cost Markov-route engine time,
made the solver cycle three references through the same measurement and give up. `recC --max-points` (default 8000,
as `ahat` already had) is threaded through `solve`; the points at the extraction's depth (colour 239 here) are cheap
next to the corner search's growth, and the first prime's 2544 points are in the store for the rerun.

---

## v1.5.1 — one memory share for every pool — 2026-09-22

The engine's colour batches were still sized to 55% of RAM (13.2 GB here) while the solver's pools had moved to 30%.
With the user's own applications holding ten gigabytes, the 8_9 rec_C run (16 workers at 0.8 GB) swapped the machine
hard enough that the pipeline's parent process was killed and the user could not run anything else. `MEM_FRAC`
(qhsolve, `JR_MEM_FRAC`, default 0.30) is now the one share every pool is sized to, `mem_budget_gb` takes it, the
pipeline's default is 12 workers (each holds a 0.3 GB baseline before any work) and `--mem-frac` passes a different
share to every stage. 8_7 closed before the swap: rec_C order 12 / qk-degree 38 / 28,791 monomials (936 s), Â order
12 / qN-degree 119 / 242,144 monomials in 1328 cells (1297 s), AJ holds. Twenty-four knots closed.

---

## 10_1 closed, by the pipeline end to end — 2026-09-22

`sage -python aj/pipeline.py 10_1 --procs 16` on a knot with nothing in the store: honest values 31 s, 180 points ×
400 colours × 3 primes 115 s, rec_C order 4 / qk-degree 6 / 69 monomials 3 s, Â 21 s (order 9, qN-degree 32, 10808 q-monomials in 274 cells), AJ holds as
(L − 1) · A_K · ℚ[M]. Under three minutes, no hand-written script. Twenty-three knots closed.

---

## v1.5.0 — the pipeline is a module — 2026-09-22

`aj/pipeline.py` replaces the per-knot shell scripts (`out/run_8_6.sh`, `out/run_8_8.sh`, deleted). One command,
one knot in any notation SnapPy accepts:

* **Notations.** KnotInfo's names (`8_8`, `K8_8`, `11a_1`, `K11a_1`), Hoste–Thistlethwaite (`K8a4`, `K13n1`), SnapPy
  census knot exteriors (`m004`, `o9_37770`, via `exterior_to_link`), torus knots (`T(3,4)`), two-bridge fractions
  (`b(25,9)`, `25/9`), DT codes (`DT:hahCFHBGAED`, `DT:[6,12,...]`), PD codes (`PD:[[...]]` or the bare list, 0- or
  1-based), braid words (`braid:[...]`). Links, composites, multi-cusp manifolds and unreadable strings are refused
  with a reason.
* **Identity.** The diagram is identified against KnotInfo (prime knots through 13 crossings, `Link.get_knotinfo`),
  which fixes the canonical store name (`8_8`, `11a_1`) and reports whether the diagram is the mirror of KnotInfo's;
  spherogram's own `8_8` is. Beyond KnotInfo the knot keeps its given name (`K14n1`) or takes one from its DT code.
* **Presentation.** The store's recorded one wins (so honest values and points stay consistent); else the two-bridge
  4-plat, else a 3-strand braid's Markov closure, else spherogram's bridge position of the given diagram
  (`bridgepres.bridge_presentation(name, link=...)`, 120 variants: proper bridge positions get rarer with size, K14n1
  needed more than 24).
* **Stages** honest → points → recC → ahat → aj, each a subprocess logging to `out/pipeline/<name>_<stage>.log`,
  each skipped when done (a certified rec_C counts the points stage as done: the extraction's own points lower the
  store's common depth without loss). Flags: `--procs --honest --points --colours --max-colours --max-order --primes
  --stages --name --identify --dry-run`.
* **SkeinA on a supplied diagram.** `knotcells.apoly(knot, pd=None)` and `jones_orientation` take the PD the store
  records for pipeline knots and run `skeina group` in a scratch directory holding that one diagram, so knots outside
  SkeinA's tables get an A-polynomial and the orientation test compares against the same diagram as the J values.
* **Test layer** `pipeline` (`aj/test_pipeline.py`): eleven notations of 8_8 resolve to one name with the two-bridge
  fraction; census, torus, HTW and KnotInfo 11+ names; refusals; SkeinA's table entry equals SkeinA on the supplied
  diagram; a dry run on a closed knot.

---

## 8_8 closed — 2026-09-22

Two-bridge b(25, 9), the first 8-crossing knot with composite p (the class where the two-bridge AJ theorems need the
non-abelian character variety checked separately). From 180 stored points at 400 colours, 16 workers, then Ahat at 12:

* **rec_C(8_8):** order 9, qk-degree 41, 16,193 q-monomials in 368 cells; denominator of degree 233 cleared; band
  [−376, 286], 671 points per prime, 3 primes; certified (21 honest C windows over ℤ, Laurent extension); 453 s.
* **Â(8_8):** order 13 = deg_L A + 1, qN-degree 124 (SkeinA estimate 30 + margin 94), 366,168 q-monomials in 1590 cells,
  coefficients to 2⁷³; reference (4, 124) with a denominator of degree 858 cleared; band [−1572, 1552], 3133 points per
  prime, 5 primes (155 bits); annihilates all 17 honest J windows exactly over ℤ; 4655 s.
* **AJ:** `8_8   AJ holds (M->1/M): eps(Ahat) = (L-1) * A_K * [M only]` — the 22nd operator in the (L − 1) · A_K · ℚ[M] form.

The run hit two solver limits on the way, fixed in v1.4.5 below (margin scan cap, pool task memory). Twenty-two
knots closed: 3_1 … 7_7, 8_1 – 8_6, 8_8, 9_1.

---

## v1.4.5 — 2026-09-22

Two limits met on Ahat(8_8), both in the solver's fixed constants.

* **Margin scan cap.** `ahat --margin-auto` scanned the content margin from 0 to the estimate + 60 one unit at a
  time and raised when no box had a one-dimensional kernel. 8_8 needs margin 94 over an estimate of 30 (qN-degree
  124, order 13). The scan now steps by 8 up to the estimate + 400: at margin m the kernel holds (q^N)^i · Â for
  i ≤ m − m0, so the first non-empty probe names the minimal margin m0 = m − dim + 1, which is verified (dimension
  1 at m0, none at m0 − 1) or, failing that, found by walking the margins under the probe. 8_8: dimension 3 at 96,
  0 at 93, 1 at 94.
* **Points per pool task.** `extract` handed every worker a flat 16 points. At 1590 cells and 1606 windows a point's
  matrix is 20 MB and a task keeps about five of them per point: sixteen workers at 2 GB each on a 24 GB machine,
  swap full, every worker at a tenth of a core. `points_per_task` now sizes the batch so the workers fit in 30% of
  RAM after a 0.3 GB per-worker baseline (half of RAM was tried and still paged: the rest of the machine is not
  empty). 8_8 at 12 workers: 3 points per task, 0.6 GB each, no swap-ins.

---

## The AJ conjecture, checked — 2026-09-22

`aj/check_aj.py`: for every certified Â, specialise at q = 1 and divide by SkeinA's A-polynomial. All 21 satisfy
Garoufalidis' conjecture in its precise form, `eps(Â) = (L − 1) · A_K(L, M) · (polynomial in M only)` — the abelian
factor and an M-only cofactor, nothing L-dependent left over — 8_5 and 8_6 included. This is a computational
verification, not a proof: the certified Â annihilates the honest values exactly and is the minimal operator in its
box, and its specialisation is what the conjecture predicts. `out/aj_check.txt` holds the table.

---

## v1.4.4 and 8_6 closed — 2026-09-22

The twenty-first knot, and the one that broke the assumptions behind three parts of the solver in one morning.

* **rec_C(8_6)**: order 14, qk-degree 18, 179 980 q-monomials; all 16 honest C windows annihilated over ℤ; Laurent
  extension holds. The box is *smaller* than 8_5's, the operator is three times larger, and its coefficients reach
  **2²⁸¹** — nineteen primes, 579 bits, where no earlier knot had needed more than three. The extraction tried seven
  reference cells before one whose degree-888 common denominator it could clear, and the envelope, extrapolating
  from 30 honest values, predicted 463 exponents for a true span of 1084 (0.43×, its first genuine shortfall). None
  of it cost engine time — 8_6 is a two-bridge knot and colour 233 on the plat route is 9 s per 288 points — but
  the run was killed twice: once at 38 GB (v1.4.3), once because the solver had ten primes and was about to run
  out and widen instead.
* **Â(8_6)**: order 12, qN-degree 113, 236 510 q-monomials in 1302 cells (margin 82 against the A-polynomial's
  estimate of 31, a ratio of 2.6, the largest yet); all 18 honest J windows annihilated over ℤ. Four primes,
  7448 s, every second of it nullspaces of 1318×1302 at 1899 points — no engine. The first reference cell carried a
  degree-688 denominator, which put the band past the 2400-point cap and cost a round; the second was a
  near-monomial (degree 2).

### Solver changes this forced

* **Sixty primes** (1850 bits), the first ten unchanged so stored residues and point sets keep theirs; the
  `2²⁴ | p−1` condition was only ever for the unused NTT interpolation. Prime exhaustion now raises instead of
  widening the band, which cannot help a reconstruction that fails for size and re-solves every prime.
* **The band cap is a parameter.** `MAX_POINTS = 2400` was sized for rec_C, where points cost engine colours; for
  Â they cost only nullspaces, so `cmd_ahat` passes 8000 and one wide round beats a round per reference candidate.
* **A ratio-gauge fallback in `reconstruct_operator`.** After clearing, every coefficient is `aᵢ / lc` with `lc` the
  reference polynomial's leading coefficient, and when `lc` is large its bits are paid twice in every height.
  Ratios `xᵢ / x₀ = aᵢ / a₀` do not see it: relative to a small base coefficient the primitive integer vector
  reconstructs with the bits of the `aᵢ` alone. The base is found by screening 400 candidates on a sample for the
  fewest failures. Synthetic check: a 2¹⁰⁰ common denominator over 2⁴⁰ integers, exact at three primes where the
  plain gauge fails at six. It does not engage on 8_6 — measured at 3 to 9 primes — whose coefficients are large in
  their own right; it engages only when it helps, and the exact certificate decides afterwards either way.
* **Calibration tells the truth.** The envelope's docstring records 8_6's shortfall and its cause (30 honest values);
  `test_calibration` allows exactly that one and fails on any other, so a new shortfall on a well-supplied knot is
  a regression while 8_6's is documentation.

### What the morning measured, for whoever sizes the next knot

Coefficient heights do not scale with the box. 8_5 (order 18, degree 36, 392 cells) has 2³⁴; 8_6 (order 14,
degree 18, 201 cells) has 2²⁸¹. The reconstruction-failure count per added prime is the diagnostic: it fell by
~1% per prime through 300 bits and then collapsed between 400 and 580 — the signature of a broad height
distribution, not of an inconsistency, which the ratio test confirmed (a per-prime scalar mismatch leaves ratios
consistent, and they were not). The lcm of the "successful" denominators of a failing reconstruction is what
turns an insufficient modulus into a memory bomb, and it is gone.

---

## v1.4.3 — 2026-09-22

A memory bomb in `reconstruct_operator`, found by 8_6 forty minutes into its run: the main solver process reached
38 GB and the machine's swap was 97% full when it was killed.

When the CRT modulus is too small — two primes against 8_6's coefficients after clearing a degree-888 denominator —
about 61% of the coefficients still "reconstruct", to wrong small rationals with random denominators.  The code
took the lcm of every denominator it saw, an integer of millions of bits when 450 000 of them are random 30-bit
numbers, and then scaled every numerator by it.  Every earlier knot had escaped this because every reconstruction
that succeeded was correct, with denominator 1.  The lcm and the scaling now happen only when no reconstruction
failed; otherwise the callers get the numerators, which is all they use in that case (the exponent support, to tell
"band fine, add a prime" from "widen").  Reproduced on 448 000 random-residue coefficients: 1.0 s, 0.20 GB.

Also a `merge` note for the record: 8_6's extraction tried seven reference cells before one whose denominator it
could clear, and the rounds cost minutes, not hours — colour 233 on the plat route is 9 s per 288 points.

---

## 8_5 closed — 2026-09-22

The twentieth knot, and the first whose extraction needed everything the last five releases built.

* **rec_C(8_5)**: order 18, qk-degree 36, 55 329 q-monomials; annihilates all 52 honest C windows over ℤ; Laurent
  extension holds. Three primes — the largest coefficient is 1.9×10¹⁰, beyond the two-prime ceiling of about
  1.5×10⁹, which is what the 2047 reconstruction failures at 62 bits were saying. 7.5 hours wall on the relaunch of
  v1.4.2, all of it the third prime's engine phase at 16 workers on 5-point batches (0.56 GB peak per worker); the
  first two primes were in the store. The certified operator's exponent span is 644 wide against the envelope's
  769, so the envelope never fell short on 8_5 — the 993-point band was the degree-108 denominator of the reference
  cell, exactly as the measurement said; `test_calibration` passes on 17 operators with 8_5 included.
* **Â(8_5)**: order 10, qN-degree 103, 97 522 q-monomials in 828 cells (the margin scan settled at margin 61
  where the A-polynomial's estimate was 42, a ratio of 1.45, in the range the hard knots had shown); annihilates all
  60 honest J windows exactly over ℤ. **415 seconds**, no engine at all: with rec_C certified, J is extended at
  every point in scalar arithmetic, which is the reason the pipeline goes through rec_C. The reference cell (1, 103)
  carried a degree-435 denominator, which the measurement reported as unknown (its witnesses were out of reach) and
  `clear_denominator` then found at the first failure, before any widening — v1.4.2's path, working as written.

---

## v1.4.2 — 2026-09-21

One of v1.4.1's fixes was wrong and the relaunched 8_5 showed it within ten minutes.  The seven knots whose extractions go through denominators and reference switches (6_3, 7_3, 7_5, 7_7, 8_2, 8_3, 8_4) reproduce their certified operators, 2 of them up to a unit — a different reference cell chosen by the stricter measurement, which is a gauge, not a change; the timings of that run are not comparable, since it shared the machine with the relaunched 8_5.

### The reference measurement could be fooled, and v1.4.1 made it easier

`best_reference` scores a candidate reference cell by rationally reconstructing a few witness ratios `u_w / u_ref`
and reading off their denominators; a witness whose reconstruction failed was simply skipped, and the score was the
maximum over the survivors.  So a candidate whose informative witnesses were out of reach — numerator beyond what
the points can show, which is exactly what a non-monomial reference produces — was scored on whatever small witness
was left, and reported as a monomial.  v1.4.1 replaced the 15% point oversample with a flat 32, which is what put
those witnesses out of reach: the same cell that had measured degree 114 on 901 points measured degree 0 on 809.
The extraction believed it, took the 45% widening reserved for a reference known to be a monomial, and would have
computed 158 surplus points on prime 1 before `clear_denominator` pulled it back.  It was stopped and relaunched.

Now: a candidate is measured only when EVERY witness reconstructs and verifies on the held-out points, otherwise it
is unknown and the extraction does not act on it; the oversample is proportional again (15%, at least 32), because
the witnesses' numerators span up to the band and reconstruction reaches about half the point count — the
"consumer needs far fewer points" of `report.md` M2 was wrong; and `clear_denominator` is tried on the points in
hand at the FIRST interpolation failure, before any widening, since it costs seconds and a widening costs engine
points.  On the relaunch the measurement reported (18, 2) at degree 121 and (18, 6) at degree 108, the extraction
began at `[-148, 836]` with no failed round, and both stored primes interpolated in under a minute.

---

## v1.4.1 — 2026-09-21

Every finding of `report.md` closed, the Lean gaps it named closed, and the 8_5 extraction relaunched on the result.
All nineteen certified operators reproduce, every one byte-identical (8_4's `rec_C` had matched only up to a unit before); the full regression is 1947 s of work against v1.3.1's 2305 s, so the agreement rule's second prime on the small knots is invisible and the expensive knots gained from the rest.

### The solver (`aj/qhsolve.py`)

* **The measured denominator degree is used.** `best_reference` had already measured that 8_5's reference cell
  carries a degree-108 denominator; the extraction then solved at the plan's band anyway, failed, widened blindly by
  25%, and only on the second failure cleared the denominator and reset to `band0 ± 108` — computing 194 surplus
  points, two hours of engine time, in the round between. It now clears from the start and begins at `band0 ± sc`,
  widened if necessary so that a denominator of that degree can be reconstructed at all.
* **A single prime can no longer end the extraction.** The early stop required every coefficient to reconstruct and
  `2·max|a|b < M`; the second condition is a tautology (Wang's EEA never returns more than `√(M/2)`), and the first
  is weaker than it looks: a coefficient LARGER than the modulus's ceiling reconstructs to some wrong small rational
  61% of the time (measured on 200 000 random residues, at one prime and at two). A run that stopped on that ended
  with a failed certificate and, being deterministic, no way to retry. The extraction now stops only when the
  reconstruction from k primes is identical to the one from k−1, with k ≥ `--min-primes` (default 2). Small knots
  pay one more prime — seconds.
* A flat `OVERSAMPLE = 32` points beyond the band's need, where a 15% multiple had cost 148 points at full engine
  depth for eight that were used; the residue cache keyed by (prime, band, reference, cleared), not prime alone —
  safe before only because every strike widened the band; no second reconstruction at the last prime; the
  Vandermonde matrix by a running product; dead points excluded from the pivot-profile vote in `batched_nullspace`.

### The engine's batches (`aj/qholo.py`)

`J_at_points` now sizes its chunk from the memory model before anything runs, at the top colour, and caps it by the
work per worker. The fixed 48-point chunk had left 3, 10 and 8 of 16 workers busy on 8_5's three top-ups, and
sixteen 48-point workers at colour 220 are 24 GB — the swap storm that stopped the third-prime phase. `recC` takes
`--chunk`; both `recC` and `ahat` take `--min-primes`. The memory model was re-measured at chunks of 8 to 48 points
(one colour per fresh process, peak RSS): `0.284 + 5.32e-7·n²·K` GB, linear in K after all. `report.md`'s guess that
it was sublinear came from reading the workers' resident sizes, which are not their peaks; the old fit had merely
over-predicted by about 30%.

### The cloud runner (`aws/`)

`user_data_precompute.sh` (was `user_data_8_5.sh`) carries no numbers of its own: knot, colours, points, primes, the
worker count (16, the measured saturation — it said `$(nproc)`, reproducing the failure the same release had
diagnosed) and the budget cap are placeholders that `aws/launch.sh` fills from `plan`'s output, and the batch size
is left to `plan_chunk`. Each shard syncs to its own key `state_TAG.sqlite`: a shared key was overwritten by
whichever shard synced last, every ten minutes. `aws/launch.sh` checkpoints the store's WAL, packages code and
store, resolves the current Ubuntu AMI from the public SSM parameter, and launches one tagged spot instance per
shard (`--dry-run` prints the commands). `python3 aj/qholo.py merge PATH` folds a shard's store back in — blocks
are immutable and keyed, so it is `INSERT OR IGNORE`, tested on a scratch pair. The agent policy lets
`RunInstances` create only an instance tagged `jonesrec-*` at launch and only of five listed compute types, with
`CreateTags` allowed only as part of a launch; `grant_agent.sh` still has to be run by an administrator. The
npz-era `launch.sh`, `user_data_qholo.sh` and the PM-Basis `user_data.sh` are deleted.

### Lean (`lean/JonesRec/BlockedElimination.lean`)

The review had two gaps: the elementary lemmas were stated with a rank-one selector and nothing lifted them to the
panel's, and nothing connected the theorem to the code's `Z`. `ofForm_lift` closes the first. For the second, the
code's own data structure is now the object: the record `Z` with the meaning *true trailing block = stored block +
Z·S* is preserved by exactly the three rules `rref_mod` applies — `meaning_scale` (`Z[r] *= s; Z[r, kk] += s − 1`),
`meaning_add` (`Z[i] −= m·Z[r]; Z[i, kk] −= m`), `meaning_swap` (a row permutation of the stored block and `Z`
together) — and read off by `meaning_flush` (`A += Z·S`); `meaning_iff_form` identifies this with `blocked_update`.
The Python test compares the blocked code against an independent textbook Gauss–Jordan rather than against itself
at `panel = 1`, and checks exact annihilation.

### Corrections to earlier entries

v1.0.0 said the cost of a colour grows like N³; it is N⁴ for the 3-braid route, as `modjones.py` says and as the
8_5 top-ups measured. v1.3.1's "the extraction stops adding primes once twice the height bound is under the modulus"
described a test that could not fail; see above.

---

## v1.4.0 — 2026-09-21

The engine's algorithm is formalised: what `skein/modjones.py` does to produce one colour is now a set of Lean
definitions with the optimisations it makes proved as theorems, and a differential test shows the Python computes the
same numbers as those definitions, number for number. Nothing about a knot is changed by this release; it is the
correctness argument for the code that was already there.

### What is proved (`lean/JonesRec/Engine/`, 14 theorems, standard axioms only, no `sorry`)

* **The 6j tables by the row recurrence** (`RowRecurrence.lean`) — `sixj_rows_fast`, row for row. Given the one
  published fact the construction rests on — the Casimir of strands (2, 3) is tridiagonal in the fusion basis, so the
  three-term coefficients are column-independent — `rowsRec_eq` says the table the construction produces (sample
  columns, Cramer solve, propagation, verification column, fallbacks) equals the directly computed one, every row
  and every column, whichever branch each row took. Along the way: with a nonsingular sample system Cramer's rule
  returns the true coefficients (`cramerCoeff_eq`, uniqueness); the engine's `Da == 0` guard is exactly the
  vanishing of the leading coefficient (`Da_eq`); and the column scaling the fast path applies afterwards leaves
  the recurrence unchanged (`rec_colscale`). Consequence worth stating: the verification column can only fail if
  the assumption or the arithmetic fails. It guards those, not the algebra.
* **σ₂ to any power in one product** (`SigmaPower.lean`, `Bridge.lean`) — `σ₂ʳ = U diag(tʳ·g) Uᵀ diag(D)` for
  every `r ≥ 1`, and the hypothesis it needs is the 6j inverse relation of `SixJ.lean` in matrix form, so the
  collapse holds for the generator built from any square recoupling.
* **`trace_word`** (`TraceWord.lean`) — runs of equal letters as powers, diagonal generators carried as vectors that
  scale rows or columns, the trace read off the last factor without forming it: equal to the trace of the plain
  product, for every word and every basis size. The test suite had checked this on twelve words; it is now a
  theorem.
* **The specification runs** (`Algorithm.lean`, `Check.lean`) — quantum integers, factorials, loop values, θ, Tet,
  the recoupling coefficients, twists, the tables (direct and by recurrence), the generators, the Markov closure and
  the normalisation to `J(N)/[N]`, as computable definitions over any field with a chosen `A`; `sixjRec_eq` (the
  recurrence table is the direct table); and an evaluation layer proved equal to the definitions it evaluates.

### What is assumed, and what this does not show

Assumed, as published Kauffman–Lins theory: tridiagonality of the Casimir (stated as `Tridiag`), and — as in
`SixJ.lean` — the recoupling theorem and the bubble and theta moves. The Markov closure, the framing correction and
the division by `[N]` are the definition of the algorithm's output; that this is the coloured Jones polynomial is the
Reshetikhin–Turaev theory the Python suite checks against Sage and the exact `ℚ(A)` engine, and is not rebuilt.

No theorem reaches the Python: there is no Lean semantics of numpy. The bridge from "the algorithm is verified" to
"this code implements it" is `skein/test_lean_engine.py` (the `lean` layer of `tests/run.py`): the definitions are
written to mirror the Python line for line so the correspondence can be audited by reading, and the test checks the
audit — the same numbers at `p = 65537`, `A = 2376`, for every layer from `[n]` to `J(N)/[N]` on three braid words,
16 comparisons, 17 s. That is evidence, not proof, and it is as strong as "implements" gets without a verified
compiler. What it does not cover is where this project's bugs have actually lived: the 16-bit-limb matmul (a 21-bit
prime takes the single-matmul route, so the production limb path is not even exercised), the batched nullspace, the
store, the solver's control flow. Those need targeted tests against slow exact references, not Lean.

### Two facts about Lean's compiler, measured because they cost an afternoon

A definition whose body is `let t := …; fun i k => …` is eta-expanded and re-evaluates the `let` on **every call**,
through a shared partial application too (20 calls: 2.63 s; the value passed explicitly: 0.16 s). And a definition
returning a function type is expanded likewise. A `Matrix` is a function, so a lazily evaluated product of eight
generators cost `B^8` entry evaluations per trace entry, each re-deriving the 6j table: the first run of the check
did not finish in 40 minutes. The evaluation layer therefore carries every matrix as a value (`Tbl`), computed in
definitions that return values, and reads it back through `ofTbl`; `ofTbl ∘ toTbl` is the identity, which is all the
theorems need. Same check: 16.8 s.

### Also

* `lean/.lake/packages` is JonesRec's own APFS clone of the pinned Mathlib checkout, not a symlink into another
  project's. The symlink shared one `lake` lock between two projects, so a build in either could hang the other's
  `lake` without ever spawning `lean` — four hung invocations in one afternoon before the cause was found.
* `lake build` is proofs only, 24 s from a warm cache; the `#eval`s live in `Check.lean`, outside the root import,
  run by the test.
* Every theorem file, `BlockedElimination.lean` included, now ends with its own `#print axioms` lines, so the
  "standard axioms only" claim is checked inside the repo rather than asserted in this file.
* `report.md`: an independent review of v1.3.1 — five high and six medium findings with file:line references,
  evidence and fixes. Its first three (a discarded denominator degree, a fixed 48-point chunk, a one-prime early
  stop with no retry path) are the next correctness work; none is changed in this release.

---

## v1.3.1 — 2026-09-20

All nineteen operators reproduce; the full regression goes from 6449 s of work to 2305 s, **2.80x**, and this time
the speed-up lands exactly where the mechanism predicts.

| knot | before | now | |  | knot | before | now | |
|---|---|---|---|---|---|---|---|---|
| 7_6 | 2847 s | 879 s | 3.24x | | 8_2 | 459 s | 177 s | 2.59x |
| 7_5 | 1328 s | 428 s | 3.10x | | 7_7 | 435 s | 172 s | 2.53x |
| 8_4 | 838 s | 313 s | 2.68x | | 8_3 | 346 s | 154 s | 2.25x |

The six expensive knots gain 2.25–3.24x and the small ones are flat, which is precisely the profile of the change
below: 2.6–3.6x measured on the shapes those six build, and no blocking at all below the threshold.

### Correcting v1.3.0's headline

**v1.3.0's "3.14x, 40x on 7_6" was inflated by store state, not earned by the code.** Cross-run regression timings
are not a valid version comparison: the extraction path depends on the stored point set, and every run mutates it.
Controlled test on one store, 7_7's Ahat: v1.3.0's code **exceeded 1500 s and did not finish**, where the code here
takes 172 s. Version comparisons need a frozen store snapshot; the v1.3.0 table should be read with that caveat.

### The blocked elimination was only half done

`batched_nullspace` is a separate implementation from `rref_mod`, and it is where the large Ahat knots spend their
time — which is why 8_2, 8_3 and 8_4 gained only 1.1x in v1.3.0 while that work was described as finished. It is
now blocked by the same argument and the same proof in `lean/JonesRec/BlockedElimination.lean`: the panel's
transformation is `I + U E`, `U` is accumulated rather than read off the reduced columns, and the per-point row
swaps are applied immediately because a permutation is not of that shape. Bit-identical on real solver matrices.

### Two control-flow bugs of my own making

`fails` counts CONSECUTIVE rounds in which interpolation failed and drives two escalations. The old code reset it
by accident, via `reconstruct_operator`'s unrelated return value landing in the same name. Removing that clobber
left it accumulating across *successful* rounds, so the escalations fired on noise — 10–39x slower on 7_5, 7_6 and
7_7. Scoping it per band instead removed the escalation entirely and made 7_7 widen without limit. It resets when
a round succeeds, which is what "consecutive" meant.

`points_for` took stored points in whatever order the store returned, choosing an arbitrary subset rather than the
best-computed one: for 7_7 at 300 colours, 149 under-computed points selected while 351 deep enough ones sat
unused. Engine time paid to avoid reading data already on disk, and worse every run, since each run adds points
only as deep as it needed. Deepest first now.

### Reconstruction: stop when the height bound says more primes cannot help

A rational `a/b` with `2|a|b < M` is the unique rational of that height with its residue mod `M`, and Wang's EEA
finds it, **sign included** — the sign comes from whether the residue sits near 0 or near `M`. `reconstruct_operator`
returns the largest `|numerator| * denominator` it produced, and the extraction stops adding primes once twice that
is under the modulus. Seven knots finish on ONE 31-bit prime instead of three, because their coefficients (9 to
4441) sit far below that prime's ceiling of 32639; 7_7's operator has 545 negative coefficients out of 1079 and
reconstructs exactly. 7_5 and 7_6 take two, as they must, at 11175285 and 602428.

Precisely what the bound shows: the answer is the only *small* rational consistent with the residues. It does not
prove the true coefficient is small — a larger one could share the residue. The exact certificate downstream is
what rules that out. The bound decides when to stop paying for primes; the certificate decides correctness.

Relatedly, a rational-reconstruction failure now **adds a prime** instead of widening the interpolation band. Those
are different failures with opposite cures, and the old response could not fix the one it was given.

### Also

The exact certificate is 4–10x faster, by factoring the sum by shift before multiplying: one product per shift
rather than one per cell, since `q^{jk}` is an exponent shift. Same sum, reassociated. It was never the bottleneck,
contrary to what v1.3.0's notes implied.

`best_reference` looked at sixteen candidates; it now looks at sixty-four when none of those is a monomial, since a
degree-0 reference avoids the denominator clearing that is most of 7_7's cost. `knottable.presentation` returned
`None` for an unknown knot; `fastinterp` returned silent garbage on repeated points; `_vandermonde_fast`'s
consecutive-exponent requirement was unchecked; `test_calibration` swallowed exceptions and could turn the suite's
strongest check off silently; a row-degree scan was a Python double loop 58x slower than one vectorised operation;
and the `--shard` note claimed the point stream depends on `(prime, seed)` when it also depends on `nmax`, so
shards disagreeing on that would compute different points and merge into a union covering neither.

---

## v1.3.0 — 2026-09-20

Re-deriving all nineteen certified operators went from 7280 s of work to 2322 s, **3.14x**, with every one of the
nineteen coming back byte-identical to the record — not merely equal up to a unit.

| knot | v1.2.0 | v1.3.0 | | knot | v1.2.0 | v1.3.0 |
|---|---|---|---|---|---|---|
| 7_6 | 2936 s | 73 s | **40x** | 8_2 | 635 s | 536 s | 1.2x |
| 7_5 | 1371 s | 90 s | **15x** | 8_3 | 435 s | 385 s | 1.1x |
| 7_7 | 543 s | 43 s | **13x** | 8_4 | 1071 s | 948 s | 1.1x |

The very large wins are the knots whose extraction was dominated by window count; the modest ones are dominated by
the exact certificate over the integers, which nothing here touches.

### The blocked elimination, and why it is proved rather than tested

`rref_mod` now eliminates a panel of columns and brings the whole trailing block up to date with one matrix product
instead of one rank-one pass per pivot. The first attempt at this was wrong on four of eighteen shapes and was
reverted, because it read the panel's transformation off its reduced pivot columns. That is not what it is.

Gauss-Jordan only ever adds multiples of a **pivot** row to other rows and scales pivot rows, and a pivot row is
itself only modified by other pivot rows. So the transformation a panel performs stays inside the span of that
panel's original pivot rows: it has the form `I + U E` with `E` selecting them. Such matrices are closed under
multiplication for a fixed `E`, so the panel's composite has the same shape, and `(I + U E) X = X + U (E X)` is what
makes the deferred update exact and a single GEMM. `U` must be **accumulated** as the operations happen, which is
what the implementation's `Z` array is. Row swaps are permutations, outside that shape, so they are applied
immediately to the whole row and never deferred.

`lean/JonesRec/BlockedElimination.lean` proves this: `blocked_update`, `mulOfForm` (closure), `ofForm_one/mul/prod`
(any finite composite), `prod_blocked_update`, and `scale_row_form` / `add_multiple_form` showing both elementary
operations have the shape with the same selector. Six theorems, no `sorry`, only Mathlib's three standard axioms.

Measured at 1.54x (452×392), 2.34x (660×600), 1.62x (770×400) — **below the 4–9x the review projected**, because
maintaining `Z` costs about what it defers, where that estimate assumed a right-looking LU with a triangular solve.
Below 100k elements the simple loop is faster and is used instead; blocking was 0.46x on small matrices before that
threshold. Verified bit-identical on 1344 random matrices across shapes, degeneracies, three primes and four panel
sizes, and on the real solver matrices for four knots at two primes including the batched path. Ninety of those
comparisons are a permanent test, because this is the one place a quiet error becomes a wrong operator.

### The other half of the speed-up was a constant

`NUSE_EXTRA` 60 → 16. It decides how many colours **every point** must reach, and colours are the engine's whole
cost. It was 60 for no recorded reason. Verified on four knots with certified operators: the identical operator at
60, 16 and even 8, with colour depth down 26–46 % (7_7 170→126, 6_3 96→52). 16 rather than 8 to keep margin. Too
few windows fails loudly — a spurious kernel raises, a spurious annihilator fails the certificate.

### Fixed

* **int64 overflow** in `minimal_vector` (`Y @ B % p`, two products of residues below 2³¹). Deleted with `pick_ref`;
  both unused here, and the only live caller was a stale package, now gone. `qholo` re-exported 28 names to use 5,
  which is how a dead overflowing helper kept looking alive.
* **A counter clobbered by another counter**: `reconstruct_operator`'s rational-reconstruction failures were
  assigned to the interpolation strike count and read back as it, so a run could switch reference cells early and
  discard its band. Answers were never wrong; the control flow was.
* **`pmbasis.NTT` returned silently wrong values** when the transform length did not divide `p−1`; five of the
  fifteen primes only carry 2²¹. Now raises.
* **`inv_vec`'s batch branch** poisons every entry after a zero where the scalar branch returns zero for that entry
  alone; the guarantee lived three modules away and now the check lives where the assumption is made. Its threshold
  also keyed on `T` alone and is now on `T·K`, the measured crossover.
* `info['band_predicted']` was false on every stored `rec_C`; `close_knots`' diagnostic regex never matched;
  the only guard against a store gap was an `assert`, which `-O` removes; honest values were evaluated twice per
  batch; `dim_at` built a whole nullspace basis to read its shape; the 15 % point oversample was discarded rather
  than used as extra held-out checks.

### Removed

`skein/modjones_v1.py`, `aj/orig/*.py`, a 12 MB tracked tarball, and the stale `pkg_qholo/`.

### Tests

The `trace_word` vs `act_word` cross-check added in v1.2.1 was itself hard-capped at colour 6, so it never ran where
the matrices are large — uncapped. New: the blocked-elimination bit-identity harness, a degenerate-point test for
`batched_nullspace`'s pivot-profile branch, and a store-contract test for gap reporting, gap repair and shape
validation. `tests/run.py` graded a layer on the substring `False` appearing anywhere in its output.

---

## v1.2.1 — 2026-09-19

What an independent review of v1.2.0 found. Two of these were introduced by v1.2.0 itself.

**The store computed a point's top from `MAX(nhi)` rather than the contiguous top.** `points` fills gaps with the −1
sentinel and readers stop at the first one, so a point holding `[0,10)` and `[20,30)` holds ten colours, not thirty.
After a single lost checkpoint the parent's own write was sized against the wrong number: it either wrote nothing or
wrote another block *above* the gap, stranding the colours it had just computed, while `points_status` went on
reporting the higher figure and inflating the colour count the solver believed it had. It self-healed on a later
run, after discarding that run's work. `put_points` and `points_status` now both walk the contiguous chain.

**`qint_table` was keyed per colour**, so the per-colour cache purge — which v1.2.0 had just taught to keep it —
retained one whole `(2n+2, K)` table for every colour. About 114 MB of dead cache per worker at the 8_5 shape: a
quadratic leak introduced in the release whose motivating failure was resource exhaustion. Now one extensible table,
as `qfact_tables` already is.

**The single-matmul route test could overflow.** `(p−1)²` evaluated in a numpy integer wraps int64 negative, the
test passes, and the inexact route is taken silently — every entry wrong. Latent, since the shipped primes are
Python ints, but one removed `int()` away from live.

Also: `theta_batch` indexed the factorial tables from the wrong end on non-admissible triples instead of raising;
two branches of `trace_word` returned a device array where every other branch returns host (mlx tolerates this,
cupy would not); the BLAS cap missed two in-process drivers that import numpy before `qholo` and two launch
scripts; `import_cache` created a directory at import while its comment claimed nothing ran on import.

### Closed, from the review's improvement list

* Failed checkpoints are logged rather than silently swallowed — the `pass` made the bug above undiagnosable.
* `put_blocks` validates its shape instead of truncating silently.
* `test_identities` now checks `trace_word` against `act_word` over twelve words covering every branch. `act_word`
  is the reference and is called from nowhere else, so the production path and its reference could have drifted
  apart unnoticed. This is the test that would have caught a sidedness slip, and it did not exist.

### The known limitation is closed

`plan_chunk` sizes the batch **before** anything runs, from the measured working set:

    peak GB per worker = 0.096 + 7.19e-7 * colour^2 * points_in_chunk     (residuals under 0.06 GB, colours 100..400)

The reactive guard could only shrink a batch after one had finished, which is no help when the first batch is the
one that does not fit — and on a deep colour range the first batch is hours. It stays as the backstop.

---

## v1.2.0 — 2026-09-19

A run on rented hardware burned $11.50 over 6.6 hours and stored nothing. This version is the diagnosis and
everything the diagnosis turned up.

### Why that run produced nothing

Not slowness, and not the cloud. **The checkpoint interval was longer than the run.** Results were persisted only
when a whole group of `chunk × workers` points had finished the whole colour range, because `run` wrapped
`imap_unordered` in `list(...)` and discarded the incremental yields it exists to provide. With 8 points per worker
that first checkpoint was due at about 6.7 hours against a 7 hour cap. It could never have saved anything, and about
180 point-primes were computed and thrown away at termination.

Two measured multipliers put it there, neither of which I had measured before choosing the parameters:

* **30 concurrent workers cost 3.20x per worker.** Aggregate throughput saturates near 9.4x and is *worse* at 30
  workers than at 16. This work does not scale with cores.
* **No BLAS thread cap.** Debian's numpy links pthread OpenBLAS, so thirty workers on thirty-two cores were each free
  to open a pool of thirty-two spinning threads with a GEMM buffer apiece. Accelerate ignores those variables, which
  is why no measurement on the development machine could ever have shown it.

The small `--chunk` I had blamed first cost 6.5% integrated over the colour range, not the 48% a measurement at low
colours suggested. Generalising from the wrong end of a range is how that error was made.

### Faster

Measured over a full colour range at 8 points, same script, against v1.1.0:

    colours 1..150   57.58s -> 34.04s   (1.69x)
    colours 1..220  231.04s -> 124.57s  (1.85x)

The margin grows with colour because the saving scales with matrix size. Re-deriving all 19 certified operators is
1.18x faster end to end.

**One matmul per j in the 3-braid closure, was five.** σ₂ is diagonalised by the 6j matrix and the middle of a
product collapses, so `σ₂^r = U diag(tw^r g) U^T diag(D2)` — one matmul for any r, where the code had been
multiplying σ₂ by itself r−1 times. The trace needs no final product either, since `tr(RM) = Σ R_ab M_ba`, and a
diagonal factor is not a matmul at all. Matmul count at colour 400: 3005 → 599. This is general for any 3-braid word.

**Batched θ and Δ**, gathered from the factorial tables rather than a Python call per label; one colour was asking
for θ four hundred thousand times. **The factorial table extends instead of rebuilding**, removing a
quadratic-in-colour cost. **`qint` caches the inverse of its constant denominator**, previously a full exponentiation
per index. **The plat closure's linear index scan** inside three nested loops became a dictionary. **`crt_lift`
hoists its cofactors** out of the exponent loop.

### Fixed

* **Checkpointing inside the colour range.** The engine reports every `JR_CHECKPOINT_COLOURS` colours (default 25)
  and the worker writes those blocks itself. The store was always built for this — concurrent writers, immutable
  (point, colour range) blocks, idempotent insertion — only the engine had no way to hand over a partial range.
* **BLAS threads capped to one per process**, before numpy loads, in both entry points and the launch script.
* **Every `Pool` on a hot path is now a `ProcessPoolExecutor`.** A Pool whose worker is killed never yields that
  result and never raises, so the parent waits for ever. That is indistinguishable from slow, and it is what made the
  failure above so hard to read.
* **`put_points` reads and writes in one `IMMEDIATE` transaction.** Two writers could both see the same top, and the
  second block — possibly the longer one — was dropped by `INSERT OR IGNORE`, silently losing colours. Reachable now
  that runs can shard.
* **`jones_at_points` fills with −1, not `np.empty`**, so rows below `nmin` are the store's sentinel rather than
  uninitialised memory that a future refactor could write into an append-only table.
* **A dead determinant helper deleted**: its first minor was unreduced before multiplication, which overflows int64.
* `--shard i/k` splits one deterministic point set across machines with no coordinator.

### Measured and declined

Both were expected to win and neither does. They ship as options with tests, so the conclusions can be rechecked.

* **von zur Gathen & Gerhard interpolation** (`aj/fastinterp.py`, Alg. 10.3/10.5/10.9/10.11, with a real NTT) is
  exact and **5.5x slower** at 760 points and 400 cells. This caller has one point set and many right-hand sides; a
  single elimination shares its whole cost across them as vectorised numpy, while tree interpolation shares only the
  tree and pays a Python recursion per column.
* **21-bit primes and a single exact matmul** are 3.70x faster per matmul and **12% worse per bit**. The σ₂ change
  removed four fifths of the matmuls, so 3.7x on what remains buys 1.32x overall, less than the 1.48x more primes a
  21-bit modulus costs. The two optimisations were estimated independently and the first ate the second's payoff.
  `matmul_mod` still picks the single-matmul route per call whenever `C(p−1)² < 2⁵³`, since that is free and correct.

Mixing prime sizes is safe and verified: CRT needs only distinct moduli, so residues already in the store stay usable
whatever is added later.

### Decisions worth knowing about

**A re-derived operator is accepted when it matches up to a unit.** The minimal annihilator generates a left ideal
and is unique only up to a nonzero element of the base field, so over `Z[q, 1/q]` primitive that is `±q^n`. Which
representative comes out depends on which reference cell the extraction measures, so a gauge change is not a
regression. `aj/regress_all.py` checks for it explicitly. In the v1.2.0 regression run, of the 19 knots re-derived, 17 matched
the stored operator byte for byte and 2 (7_6, 8_4) matched up to a unit. That count is over that run's own
comparisons; comparing the `out/qholo/*.json` artefacts against their previously committed state gives a different
and larger number of unit-shifts, because those files had already been rewritten by an earlier regression.

**The checkpoint interval is 25 colours by default** (`JR_CHECKPOINT_COLOURS`). It is a granularity choice, not a
tuning parameter: small enough that an interrupted run loses minutes rather than hours, large enough that the
per-block SQLite write is lost in the noise. The per-colour caches live across the whole call regardless, so
checkpointing costs nothing but the callback.

**Workers write their own blocks.** The parent cannot see inside a running task, so a checkpoint in the colour
direction has to come from the worker. The store was already built for concurrent writers with idempotent insertion,
so the parent writing the same blocks again at the end is harmless.

**Settings that the measurements imply, for whoever runs this next.** Aggregate throughput saturates near 16 workers
and is *worse* at 30, so `--procs` should not simply track the core count on a large machine. `--chunk` should be
large — 64 is fine, 8 costs 6.5% — because the fixed per-chunk cost is amortised over the points in it. These are
the two parameters that produced the failure above, and neither is guessable from the hardware.

### Known limitation

**The memory guard still cannot act within the first batch.** `shrink()` is consulted only after a batch completes,
so a run whose very first batch exceeds the budget has no mechanism to notice. The guard was written to react, and
reacting needs something to have finished. Sizing the batch up front from the measured working set
(`~160 MB + 5.1e-3·n²·(K/8)`) would fix it properly; that is not done here. In the meantime the budget is
conservative and `--chunk` can be set explicitly, and it is worth saying plainly that this is the one item from the
review that is documented rather than solved.

### Prior art considered and not adopted

Sage's `ore_algebra` solves the same guessing problem. `guess_raw` builds one large matrix over the coefficient
field and calls a nullspace routine; its ansatz expands the polynomial coefficients into unknowns rather than
evaluating at points, so there is nothing in `guessing.py` to reuse. One module over, `nullspace.lagrange` *is* the
evaluation-and-interpolation scheme this solver implements by hand, down to requiring the subsolver return a normal
form so images share a preimage — which is why `batched_nullspace` pins one pivot profile. Its fast interpolation is
the genuinely borrowable part, and it is the part measured above as slower here. Two places this code is better than
the library and should stay: it predicts the band from the sequence's own degrees instead of doubling the point
count blindly, and it measures which reference cell gives Laurent ratios instead of relying on a generic normal form.

---

## v1.1.0 — 2026-09-18

The solver becomes a general q-holonomic solver, and the last bound it was guessing is now measured.

### The solver no longer knows what a knot is

`aj/qholo.py` had grown into one file where the mathematics of finding a recurrence sat inside the command that
computes coloured Jones values. The two are now separate:

* **`aj/qhsolve.py`** — the solver. It takes a `Sequence`: something it can evaluate at specialisations `q -> g` in
  `GF(p)`, that can say how many terms it can reach, grow when asked, and hand over its exact Laurent polynomials when
  it has them. It returns the minimal annihilating operator. Nothing in it mentions knots, Jones values or Habiro
  coefficients, and its four stages — detect the corner, restrict to the support, plan the band, extract — are
  callable separately for callers that already know part of the answer.
* **`aj/qholo.py`** — everything that *is* about knots: the skein engine at points, the store, the Habiro transform,
  the two sequences worth solving (`HabiroSequence` for `rec_C`, `JonesSequence` for `Ahat`), and the certificates
  that only make sense for them. It re-exports the solver's names, so existing imports keep working.

The point of the split is that every bound the solver uses is now measured from the data it was handed rather than
assumed from the shape of the problem it was written for. `Ahat` used to start from a hand-rolled band formula in
terms of its own `qN`-degree; that formula is gone, and both sequences go through the same predictor.

### The band is predicted instead of discovered

The support of an operator was already measured, and the number of terms each point needs was already derived from it.
The remaining guess was the interpolation band, and therefore the number of points: extraction began at a fixed `±64`
and widened 25 to 45 percent whenever the fit failed, each widening recomputing colours at more points — the expensive
part of the whole pipeline.

`envelope` predicts it instead. A term `u_{bj} q^e (q^k)^j s(k+b)` contributes `q`-powers in a window that the
annihilation identity must cancel, so no term may stick out beyond every other term's reach; taking the best such
constraint over the windows bounds each cell's exponents by a tropical envelope of the sequence's own degree arrays.
Those arrays are eventually quadratic, so their second differences settle to a constant and continuing them past the
terms actually held is exact arithmetic rather than a fit — `extend_degrees` refuses to extrapolate when they have not
settled, and the solver falls back rather than invent a shape the data does not show.

Two things about this are worth keeping in mind.

**It is an estimate, not a bound.** Measured against the 16 certified `rec_C` operators in the store, the predicted
width runs from 1.00x to 4.60x of the truth, median 2.36x. It did not fall short on any of them — but 7_6 and 7_7 come
within a unit of the truth, so nothing here guarantees it never will, and the raw envelope without the guard slack
*does* fall short on three of them. The reactive widening therefore still decides correctness; the prediction only
decides where the search starts. For 8_5 that is the difference between starting at 129 points and starting near the
760 the operator actually needs, with every intermediate widening recomputing colours at more points.

**Only the width is predictable in advance.** An operator's overall power of `q` is a gauge that normalisation fixes,
so the envelope's absolute position means nothing until a reference cell is chosen. The extraction therefore predicts
once without a reference, and sharpens the band the moment the reference cell is measured, jumping to the new band in
one step instead of crawling outward.

### Fixed

* **`precompute` no longer forks a GPU backend.** Each forked child opened its own Metal context for a device that is
  already the bottleneck, and on Metal they lost the shader compiler outright and aborted. Worse, a `Pool` whose
  worker aborts in C++ never returns, so the parent waited on dead children indefinitely — an 8_5 run sat that way
  with two corpses and no output. GPU backends now run their primes in one process, only the CPU backend forks (where
  three parallel `numpy` primes beat serial MLX by about 2.5x on an 18-core machine), and `ProcessPoolExecutor`
  reports worker death instead of hanging.
* **`--chunk`** caps how many points are held in memory at once, so several primes can run side by side without
  exhausting the machine.

### Known

`extend_degrees` assumes the degree arrays are eventually quadratic, which is what every sequence here does and what
the second-difference check verifies before extrapolating. A sequence whose degrees grow otherwise gets no prediction
and the old fixed starting band, which is correct but slow.

---

## v1.0.0 — 2026-09-18

The first version whose operators are certified **minimal** rather than merely valid, and whose stores no process can
damage. 19 of the 84 knots to 9 crossings are closed, meaning both a Habiro-coefficient recurrence `rec_C` and a
quantum A-polynomial `Ahat` that annihilate every honest window exactly over the integers: 3_1, 4_1, 5_1, 5_2, 6_1,
6_2, 6_3, 7_1, 7_2, 7_3, 7_4, 7_5, 7_6, 7_7, 8_1, 8_2, 8_3, 8_4, 9_1.

### Why the code is shaped the way it is

Each of these was learned the hard way; none of them is arbitrary.

**1. Colours are produced, not guessed.** The coloured Jones values are the raw material, and the pointwise solver
needs far more of them than any table holds. `skein/modjones.py` evaluates `J_K(N)` directly at points of a finite
field with no interpolation, and `rec_C` extends that to any colour by scalar arithmetic. The cost of a colour grows
like `N^3`, which is why almost every wall in this project is a colour wall.

**2. A kernel of dimension greater than one is never extracted from.** The Ore algebra over the rational function
field is a left principal ideal domain, so two independent annihilators of the same order force the minimal operator
to have *lower order and higher degree* — outside the box being searched. Picking any element out of such a box
returns a non-minimal operator: 6_3's `(8, 31)` box yields a 35394-monomial generator where the answer is the
8988-monomial operator at `(7, 38)`. The cure is to widen the bounds, not to reduce inside a wrong box.

**3. The bounds adapt, in both directions.** The corner search scans each order to the widest degree the data allows,
with no fixed degree cap, and accepts only a one-dimensional kernel. The `Ahat` content margin is scanned *from
below* for the smallest box whose kernel is a line, because too small a box has no kernel while too large a box holds
a module — 9_1 is already at dimension 7 with the margin that `deg_{M^2} A` predicts, and only grows from there.
A degree cap of 30 had previously hidden 8_2's corner at `(15, 22)` entirely.

**4. Extraction is restricted to the operator's real support.** A cell whose coefficient is a nonzero Laurent
polynomial cannot vanish at several independent points, so the cells that vanish everywhere are zero in the operator.
Dropping them shrinks the system and, more importantly, makes the reference cell a corner of the true Newton polygon
instead of a corner of an arbitrary rectangle. This turned 7_5 from a seven-hour runaway into a 22-minute extraction.

**5. The reference cell is measured, not guessed.** Normalising the kernel vector by cell `c` makes every other cell
the ratio `u_x / u_c`, which is a Laurent polynomial exactly when `u_c` is a monomial — and that cannot be read off
the box. `--ref-mode measured` rationally reconstructs a few witness ratios for each candidate and verifies them on
held-out points; a monomial reference scores denominator degree 0. On 8_2 this found a reference needing a degree-136
denominator and finished in 146 s, where taking the first positional candidate had not converged at 681 points per
prime. When a reference measures clean it is kept rather than cycled, because every switch throws the band away.

**6. Colours grow where they are cheap.** Detection needs two evaluation points, extraction needs hundreds. So when
the corner search runs out of colours it computes the next block *for those two points only*, and the full point set
is extended later, once there is a corner worth extracting. Stored points are re-validated against the larger colour
count rather than regenerated, so a kept point computes only the colours it is missing.

**7. The stores are append-only, and any process may write at any time.** Operators live in `out/jonesrec_ops.sqlite`
(`aj/opstore.py`) where `UPDATE` and `DELETE` raise from a trigger: every extraction is an immutable revision and the
current answer is chosen at read time — certified first, then minimal order, then fewest monomials — so a worse later
result is recorded in full but cannot hide a better earlier one. This exists because an extraction once overwrote a
better operator. Engine values live in `out/jonesrec.sqlite` (`aj/jdb.py`) as immutable blocks, one row per
(knot, prime, point, colour range): a writer commits in milliseconds, where the single HDF5 file it replaces handed
one writer the whole store and left a solver waiting 20 minutes behind two precomputes.

**8. The engine is audited against the identities that define the calculus, not only against other programs.**
`skein/test_identities_exact.py` verifies, symbolically over `Q(A)` so that each check is a theorem rather than a
probability: the quantum-integer recursion and loop values, theta's symmetry and special values, the 6j inverse
relation that the braid generator is built on, the braid relations on every fusion tree, twists as units, invariance
of the closure under conjugation, and stabilisation multiplying the closure by exactly the framing factor that the
writhe normalisation divides out.  The last two are the Markov moves, so together with the unknot normalising to 1
they are what make the answer a link invariant.  All hold for colours 1 to 10 (35 s).  `skein/test_identities.py` runs
the same checks at points of a finite field, which is fast enough to cover the fast engine's own code paths, and
`skein/test_external.py` compares stored colours against Sage's `colored_jones_polynomial` and against the exact
`Q(A)` engine.

**9. Every knot to 9 crossings has a route.** Two-bridge knots use the 4-plat closure, braid index 3 uses the Markov
closure, and the remaining 25 use a general `2b`-plat closure in the left-comb fusion basis with arbitrary
non-crossing cup and cap pairings, from spherogram bridge positions. Verified three ways: `b = 2` reproduces the old
closure exactly, all 25 bridge-3 knots reproduce their Jones polynomial at `N = 2`, and 8_5 agrees between its plat
and Markov routes at every colour to 6.

### Removed in this version

A Popov/GCRD reduction and an adjugate-slice extraction for higher-dimensional kernels were implemented and verified
against 6_3's historical generator pair, then **deleted**. They answer the wrong question: a dimension above one means
the search bounds are wrong, and the same operator falls out of a correctly bounded search with no reduction at all.
The git history holds them if they are ever wanted.

### Planned

* **Formalise the Kauffman–Lins local moves.** `lean/JonesRec/KauffmanLins.lean` derives the fusion-basis norms, and
  hence the 6j inverse relation, from the bubble move and the theta net, which are assumed as published.  Deriving
  *those* from the Jones–Wenzl idempotents needs Temperley–Lieb diagrams, the idempotents and their closure values
  formalised in Lean — a project in its own right, deliberately deferred.
* **The braid relations for all colours**, the other identity the test suite checks numerically.
* **A CUDA run.** `pkg_qholo/` and `aws/` are staged for it; the P-instance quota is approved at 8 vCPUs, which no P
  type fits, and the appeal for 16 is in `aws/quota_appeal.md`.

---

## v0.x — before 2026-09-18

* Brown-Jordan ideal export and torus elimination; abandoned when the 5_2 export proved classically wrong.
* The skein coloured Jones engines: exact recoupling, then the modular one with batched `GF(p)` matrix products.
* `aj/pmbasis.py`, a PM-Basis (Hermite-Pade) AJ solver over NTT primes, reviewed and made several times faster. It
  needs only honest values and no `rec_C`, and it reproduced 5_1, 5_2, 6_1 and 6_2 — one to two orders of magnitude
  slower than the pointwise solver, and kept for that independence.
* `aj/qholo.py`, the pointwise q-holonomic solver, ported from the user's Jones Recurrence project: specialise `q` in
  `GF(p)`, take a per-point nullspace, interpolate, CRT, reconstruct rationally, certify exactly.
* The HDF5 store and the JSON outputs that the SQLite stores replaced.

The prose record of all of it is in `NOTES.md`, sections 1 to 10.2.

### Known convention trap

`skein/recoupling.py`'s `coloured_jones_le` applies the *braid* writhe even when asked for a plat closure, where the
plat writhe is the orientation-dependent one.  Callers must supply the diagram's own writhe for plat words; the fast
engine does.  This is what made the exact engine appear to disagree with the fast one on 4_1, 5_2 and 6_1 until it was
called correctly.

# Active formalization plan: the exact Sage U/V algorithm

Date: 2026-10-20. Status: plan, not a claim of completed formalization.

This is the authoritative plan for the symbolic skein U/V and stored-annihilator
pipeline. It supersedes prior planning for that pipeline in `PLAN.md`,
`lean/JonesRec/TL/NOTES.md`, and earlier discussions proposing a separate large
certificate checker. Existing proved results, convention documentation, and
independent character-variety/minimality projects remain valid within their
stated scope; their historical plans are retained, not erased.

## 1. Agreed objective and assurance levels

Keep Sage as the efficient implementation. Formalize its actual mathematical
algorithm, data representations and transformations in Lean, rather than
introducing a different evaluator/checker and proving only that alternative.
Reuse the existing TL/6j development. Match Sage at named function boundaries
and prove each matched operation implements the intended diagram/module action.

The deliverables have three distinct assurance levels:

1. General correctness theorems for the matched algorithm, with all geometric,
   coefficient-domain and basis hypotheses visible.
2. A source-pinned correspondence between that formal algorithm and the actual
   Sage implementation, supported by exact differential tests. This is an
   implementation audit, not a proof of Python/Sage/compiler correctness.
3. Complete kernel-checked computations for small knots, compared exactly with
   Sage. Large cases such as 8_11 use the same proved algorithm and audited Sage
   execution, with that execution assumption explicitly retained.

Do not require Lean to replay the full 8_11 computation. Do not describe small
examples as kernel verification of large outputs. A source hash proves identity,
not implementation correctness; a test proves its tested instance, not a
universal refinement theorem about arbitrary Python executions.

## 2. Exact target and existing foundations

Before implementing proofs, create a versioned correspondence manifest recording
repository revision/dirty-source hashes, Lean/mathlib versions, Sage version,
function names, formal definitions, hypotheses, tests and known gaps. Distinguish
the repository evaluator from source snapshots actually executing on AWS. The
latter may contain recovery changes and frozen producer bindings. This plan
must not change the active cloud run, its producer files, deadline or resources.

Initial code-to-proof inventory:

| Sage/Python source | Formalization obligation |
|---|---|
| `twobridge/symbolic_fusion_runtime/generic.py` | Affine labels, quantum integers, factorial cancellation, theta/delta, recoupling, twists, exchange and serial event semantics |
| `twobridge/symbolic_fusion_runtime/kernels.py` | Event transitions, color updates, batched and denominator-cleared sums, recoupling-group evaluation |
| `twobridge/symbolic_fusion_runtime/resident.py` | Sparse frontier semantics; map/reduce partitioning; `fuse_local`; exact left/right weight pairing |
| `twobridge/symbolic_fusion_runtime/run.py` | Channel moments, descent, coefficient transport, framing factors and matrix assembly |
| `twobridge/quantum_longitude.py` | Separate slide rows, coefficient extension, oriented extraction and semilinear coefficient shifts |
| `twobridge/certify_knot.sage` | Handedness calibration, normalized forward action, inverse checks and stored-operator residual |
| `twobridge/le_geometry.py`, `slide_geometry.py`, `punctured_fusion.py`, `fusion_certification.py` | Peripheral/slide geometry, Morse compilation and presentation/basis bindings |
| Cloud package `fusion_capsule.py`, `code/reduction_recovery.py`, `spare_reduce.py` | Recovery/parallel execution preserves the mathematical result; unchanged native-producer identity remains an execution condition |

Existing Lean modules to audit and reuse, not re-prove from scratch:
`JonesRec/TL/{Cat,Match,Complete,Tensor,Faithful,Fusion,SixJTensor}.lean`,
`JonesRec/{JonesWenzl,SixJ,SixJFormula,KauffmanLins}.lean`, the relevant
`JonesRec/Engine/` and `Recon/Plat/` results, and `JonesRec/Ore/{PolyAction,Ann}.lean`.
The README reports substantial TL model, JW and recoupling results; verify the
actual theorem statements and printed axioms before relying on them. Results
for closed colored braid evaluation do not automatically cover this relative,
generic-boundary, handle-slide U/V computation.

Proposed new files below are working names under `lean/JonesRec/SkeinUV/`;
resolve existing reusable interfaces before committing to a duplicate hierarchy.

## 3. Notation and semantics contract

Use E only for the sequence forward shift, Q for multiplication by q^n, and
EQ=qQE. Use mathcal L for the intermediate oriented longitude action and x for
the skein meridian variable. Document each internal A/t/q/M conversion explicitly;
do not identify all conventions by a silent variable rename. The runtime's
q=t^-4 convention, x=sign*(m+m^-1), boundary sign, mirror substitution, framing
powers and reduced-Jones normalization must each have a separate transport lemma.

Specify finite sparse frontiers as finitely supported maps from admissible
fusion-tree states to an exact coefficient field. Integer/affine labels must
carry admissibility, parity, channel-range and specialization conditions.
Absent entries mean zero, repeated contributions add, and cancellation may
remove an entry without changing the denotation. Fractions denote field
expressions, independent of Sage's chosen gcd/normal form.

For coordinate vectors define the final action by
E(v(Q))=D(Q)v(qQ), after proving the actual coefficient substitutions transport
to this convention. The empty skein has coordinates (1,0,...,0), not a fitted
initial vector. U/V are unoriented peripheral-slope insertion actions; neither
is itself the final sequence E matrix.

## 4. Milestones and acceptance gates

### M0 — Audit and freeze the correspondence

Deliver `SkeinUV/STATUS.md` and a machine-readable source/function manifest.
Classify every reused theorem as proved, conditional, external topological
input, or tested implementation correspondence. Inventory active Sage guards,
including restricted Racah sum bounds and missing-row rejection. A guard must
be proved from the supported input class or retained as a visible precondition;
never silently remove it to claim unrestricted correctness.

Gate: every production transformation has a destination in this plan, and the
first public end-to-end theorem is stated with its real hypotheses.

### M1 — Coefficients, labels and local TL/6j operations

Proposed `Coefficients.lean`, `Labels.lean`, `LocalMoves.lean`.
Prove that the generic symbolic label formulas specialize to the existing
integer-color TL/6j semantics wherever their denominators are nonzero. Match
Sage's factorial cancellation and finite summation ranges. Prove the exact
normalization of delta/theta/tet, weighted recoupling, positive/negative crossing,
cup, cap, and loop removal using existing foundations. Distinguish rational
function equality from evaluations at exceptional colors or roots of unity.

Gate: exact kernel-checked local instances and small-state tests match Sage;
universal local lemmas have no unexplained recoupling or normalization axiom.

### M2 — Relative diagrams and serial frontier evaluator

Proposed `Diagram.lean`, `Frontier.lean`, `Events.lean`, `Compile.lean`.
Define a well-formed framed relative diagram/Morse event language and its TL
interpretation. Match `serial_step`, `transitions` and `next_colors`; prove each
event preserves interpretation and induction proves full event evaluation.
Handle reverse traversal and left/right boundary compatibility explicitly.
Prove the compiler correct on its accepted nondegenerate input class, or expose
an explicit compiled-diagram correspondence witness until that proof exists.
Rational polygon perturbation must have a certified crossing-order/isotopy
condition; the current perturbation routine's comment is not such a proof.

Gate: a closed-case theorem and a relative-boundary theorem; correct compiled
small diagrams, plus rejection of malformed colors, positions and boundaries.

### M3 — Exact production fusion, distribution and joining

Proposed `Fusion.lean`, `Partition.lean`, `Weights.lean`.
Formalize `fuse_local` in the same grouping and recoupling order as Sage.
Prove finite-sum regrouping, owner partitioning, destination completeness and
that serial, batched and worker-owned executions have the same denotation.
Prove every recoupling group is processed exactly once and every left/right
matching state contributes exactly once with `fused_norm`.

Separate mathematical scheduling independence from OS, IPC and checkpoint trust.
State recovery correctness under validated complete source/capsule/rank results;
never accept mixed generations or RAM-only partial work as a complete barrier.
Prove reuse of a saved rank result leaves the exact answer unchanged. Native
pickle, cryptographic collision assumptions and filesystem durability are not
made Lean theorems by proving the finite-sum identities.

Gate: exact small-knot U/V outputs agree across serial/partitioned execution,
saved-rank reuse and different completion orders. Parallelism never changes the
mathematical target; no new full-size benchmark is needed for this proof work.

### M4 — Handle slides, basis and coordinate reduction

Proposed `SlidePresentation.lean`, `SlideReduce.lean`, `Basis.lean`.
Model a skein module and its handle-slide submodule. Prove Sage's degree-wise
`SlideReducer.reduce` terminates, changes its input only by supplied valid
relations, and produces degree less than rank. Prove uniqueness from a basis
hypothesis/triangular complete slide presentation. Require all rows needed for
the finite column degrees actually evaluated. A single relation multiplied by
y is NOT a replacement: the quotient is a module, not automatically a quotient
algebra under that multiplication.

Use Lê's two-bridge freeness/basis theorem as an explicitly named external
geometric theorem at the first milestone. Formalize its triangular algebraic
consequence. Separately specify the future topology proof of the handlebody
presentation, slide-kernel completeness and basis theorem; importing those
hypotheses is not a completed formalization of Lê's topology.

Gate: one insertion per basis vector, correct column orientation, explicit
leading-unit/regularity conditions, and tests rejecting missing, wrong-degree
or nonunit rows. No basis statement inferred solely from a numerical rank test.

### M5 — U/V correctness and the semilinear longitude action

Proposed `PeripheralAction.lean`, `ConventionTransport.lean`.
Combine M1–M4 into a theorem: given geometrically identified peripheral diagrams,
a correct slide presentation and the identified basis, returned U/V columns are
the coordinates of those insertions. Prove channel-moment reconstruction,
polynomial descent and all framing factors from the production formulas.
Recover mathcal L from the two slopes in the selected meridian eigenvalue
extension; prove the outward-boundary signs and semilinear inverse identities.
Then prove the normalization/transport to E, including EQ=qQE.

Treat calibration against independent honest J(2) as a conditional selection
procedure: prove what exact matching establishes and specify ambiguity/failure.
It is not a proof of peripheral orientation or a substitute for geometry.

Gate: explicit theorem from relative diagrams to U/V to the E-action; audit all
remaining assumptions. Matrix inverse tests alone cannot certify slope identity.

### M6 — Stored Ahat applied to the empty skein

Proposed `EmptySkein.lean`, `Residual.lean`.
Reuse the Ore action infrastructure. Match stored coefficient encoding and its
index offset exactly: stored x=q^(n-1) must be transported to Q=q^n, including
the coefficient exponent adjustment. Prove that the implemented residual loop
computes Ahat(E,Q) applied to the empty vector, not ordinary commutative matrix
substitution. Prove the pairing/intertwining implication to the normalized
colored Jones sequence under explicit geometric/convention hypotheses.
Track denominator regularity and exceptional integer indices rather than
claiming a generic rational-function equality automatically covers all colors.

Gate: exact zero residual plus all required regularity/initial-index obligations
implies the stated all-color annihilation result. Neither minimality nor Ore
factorization is claimed, and no P_Jhat construction is required by this route.

### M7 — Kernel-checked small-knot executions and geometric bindings

Start with the unknot for framing and reduced normalization, then 3_1 for a
complete nontrivial rank-two execution, then 4_1 and 5_2 as feasible. Use exact
symbolic coefficients, not only finite-field samples. For each selected example,
retain pinned input diagrams, independently justified peripheral slopes, basis
and slide data, U/V outputs, transported E-action and residual result.

Use proof-producing computation accepted by the Lean kernel; `#eval` output or
a successful external Sage test is not a kernel proof. Document and audit any
compiled/native evaluation mechanism separately rather than silently assigning
it the same assurance. Start with small fixtures and measured resource limits;
if a full example is too costly, report the smaller proven scope explicitly.

Gate: end-to-end public theorem for each completed example, printed axioms,
source-pinned Sage equality checks, and negative fixtures for mirror, framing,
slide-row, rank and coefficient-offset mistakes. Small-knot comparisons test
implementation correspondence; they do not prove arbitrary Python refinement.

### M8 — Knot-specific 8_11 geometry and large-run assurance record

Certify the chosen rational diagram represents 8_11, its peripheral curves are
our chosen lambda and lambda+mu, and its basis/slide system is the one covered
by Lê's presentation. Follow the user's diagram-first PLink/SnapPy proposal:
construct the software manifold from our diagram and retain our own marking.
Literal equality to a census presentation's longitude word is unnecessary.
An auxiliary drawn longitude component creates an extra cusp unless carried as
framing data or explicitly filled; record the handling and orientation.
Disabling group-presentation simplification does not itself certify this map.

Deliver a report distinguishing general Lean correctness, per-knot geometry,
small kernel computations and the trusted Sage execution of the actual 8_11
source snapshot. Reuse existing durable output; no default expensive replay or
new cloud work is authorized by this plan. Checksums support provenance only.

## 5. Completion and reporting policy

### Initial M0 audit — 2026-10-20

Started the inventory in `lean/JonesRec/SkeinUV/correspondence.json`: eight
current source files, their named function boundaries and hashes, existing Lean
ingredients, and explicit missing correspondence obligations. These are current
working-tree sources, not a claim of identity with the historical AWS package.
Function names and referenced file paths were checked. No new Lean theorem has
been proved or compiled in this initial audit; M0 remains in progress.

The first proof task is to audit the coefficient/affine-label interfaces against
`QuantumInteger`, `SixJFormula` and the relative TL fusion semantics, then choose
the smallest missing specialization or event lemma. Keep the M1–M6 dependency
order above. In particular, formalizing only the final residual argument would
leave the U/V geometry and production-evaluator correspondence unresolved.

The local H verification supplies a companion algebraic target that can be
specified while its computation continues. Existing
`Ore.StateSequence.row_represents` and `Ore.StateSequence.recurrence` handle
evaluated transition rows and their linear dependence.
`Ore.zero_tail_of_window` supplies forward zero propagation when its leading
coefficient is nowhere zero on the required indices. Missing bridges include
the inverse-Newton transition and zero extension, rational-function evaluation
at Q=q^k, primitive row/scale transport, and independently computed initial
residuals. For D=Hhat C, prove R D=0 and its initial zeros, then propagate;
do not cancel the left multiplier R. This is an additional matched algorithm
proof obligation, not a replacement U/V evaluator or a large replay checker.

The saved 8_11 U/V, Ahat and localized cyclic P_J results remain execution
artifacts until these obligations and their hypotheses are discharged. Existing
generated `Ore.Check.K811.Ahat` data must be compared with the pinned stored
operator, including coefficient ordering, q powers and index normalization,
before being identified with the new result. Cyclic minimality in the localized
skein action does not by itself prove scalar Jones minimality or pairing
nondegeneracy. Hhat remains pending while its local verification runs.

Work in dependency order: M0, M1–M3, M4, M5, M6, M7; M8 geometric work can proceed
independently where appropriate. First implementation task is M0 plus the
smallest missing local/relative bridge, not a new giant certificate format.

Each milestone records theorem names, assumptions, Sage function correspondence,
exact tests, source versions and measured kernel-check cost. New public claims
must be compiled and audited for axioms and sorry/admit dependencies. Existing
conditional theorems remain labeled conditional. Do not use documentation or
small test agreement as evidence that a missing universal theorem is proved.

Success means: the existing efficient Sage algorithm has a precise proved
mathematical counterpart; small supported knots have complete kernel-checked
executions; large results have explicit geometry and execution assumptions.
It does not mean a verified Python compiler, a full topology library, or a
kernel replay of the large 8_11 run has been completed.

## 6. Companion workstream: Sage Casoratian minimality

Added 2026-10-20 following the user's request to apply the same implementation-
matching strategy to our extension of the Garoufalidis–Koutschan approach.
This workstream follows, rather than replaces, certified annihilation: an
operator fitting finite Jones windows is not an assumed all-color annihilator.

Keep the existing Sage exact-arithmetic algorithm and identify its actual
backend/certificate format per run. Do not conflate `minimality/` generic
qHyper/adjoint discovery, its specialized ore_algebra route, and the independent
`aj/mincert_check.py` system/d-curvature certificates. Different completeness
arguments and remaining trust assumptions apply. Reuse existing Lean Ore,
Casoratian, exterior-power, Plücker, specialization and order-exclusion results
where their hypotheses match; audit them against the present source first.

### Dependency chain to formalize against Sage

1. Given an independently established all-color Ahat annihilator, a smaller
   annihilator yields an annihilating right factor in the localized Ore ring.
   Preserve the distinction between excluding all right factors and excluding
   only factors annihilating the particular sequence.
2. Match q=1 order filters, admissible-order enumeration and q=g specialization
   exactly, proving leading/trailing nonvanishing and all required valuation,
   denominator, sequence-germ and order-preservation hypotheses.
3. Match the universal Casoratian/minor-vector identities of Sage's companion
   system. Prove a rank-k right factor gives a nonzero decomposable exterior
   vector and its first-order scalar ratio. A scalar hypergeometric candidate
   alone need not lift to a genuine rank-k right factor; include the rational
   lift, Plücker/decomposability and exact Ore checks used by that backend.
4. Formalize complete class enumeration, equivalence/gauge normalization,
   singular-orbit and degree bounds when provided by our own certificates.
   For external qHyper/ore_algebra negative searches, retain their completeness
   as an explicit assumption until the relevant algorithm/proof is matched.
   A timeout, unsupported output, finite sample agreement or empty bounded
   search never proves absence. Treat whole parameter families, not just a
   returned basis of solutions.
5. Match modular discovery, interpolation, CRT and reconstruction only to the
   extent required by the acceptance theorem. Discovery may be untrusted when
   the final universal rational identities and exclusion witnesses are checked
   exactly. Positive identities do not establish negative-search completeness.
6. Match sequence-specific residual/cofactor and finite-window propagation
   arguments, including nonsingular starting indices and independently pinned
   sequence values. Reuse the corrected structural cofactor shortcut; preserve
   its regression distinguishing structural factor absence from absence of
   sequence-annihilating factors.
7. Conclude the precise minimality statement over the declared coefficient
   field/germ convention, with the annihilation and completeness inputs visible.
   Distinguish minimal order, primitive normalization, and generation of the
   localized annihilator ideal; do not assert integral-ideal generation merely
   from a localized result.

### Small examples and assurance

Start with synthetic positive/negative factor and cofactor regression examples,
then the trefoil and 5_1, followed by 4_1 and 5_2 where feasible. Kernel-check
complete small certificates and compare exactly to Sage, including corrupted
witness rejection and all specialization guards. Existing Lean system-search
and 8_11 partial certificates are useful ingredients, not evidence that every
current Sage backend or every remaining order has been fully formalized.

For large certificates use the same stated assurance levels as U/V: general
Lean correctness for the matched algorithm, audited/tested Sage implementation,
and explicit large-execution and external-search trust. Do not introduce an
unrelated replacement checker as the objective. No large proof replay or new
cloud computation is authorized by this planning addition.

Deliverable: a second function-to-theorem manifest for `minimality/`, selected
`aj/mincert_check.py` routes and `lean/JonesRec/Ore/`, showing which exact Sage
minimality claims are fully kernel checked on small cases, conditional on
annihilation, conditional on external completeness, or still open.

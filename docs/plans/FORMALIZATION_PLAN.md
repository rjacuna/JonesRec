# Active formalization plan: the exact Sage U/V algorithm

Date: 2026-10-21. Status: the checked affine-to-native U/V producer
correspondence is complete; the broader enhancement, representation-binding,
and stored-annihilator objectives retain their separately stated obligations.
See “Complete affine-to-native producer correspondence” below for the latest
item 2 result and its validation. Historical progress sections are retained.

Peripheral slope and framing are proved for the geometrically certified
collar construction under explicit marked-neighborhood, relative-extension,
and spatial self-linking literature inputs. See “Peripheral slope and framing
composition” below. Slide-band identification and geometric-to-matrix
composition remain open. The earlier fixed-shrink counterexample is retained
as a historical regression; the production route now uses adaptive collars.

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

### Clarified end-to-end target — 2026-10-20

The target is the production chain **input marked diagram → enhanced marked
diagram → TL evaluation and Lê slide presentation → constructed U/V → normalized
semilinear E-action → stored Â annihilation**. Ĥ verification is a separate
computation, not a prerequisite, hypothesis or replacement for this theorem.

Enhancement must be certified, not treated as harmless by definition. The
actual `enhanced_certification.select_plan` calls `structural_envelope.minimize`
and replays `structural_burden.replay_moves`. The recorded topological steps are
admissible marked R3 moves followed by deterministic R1/R2 reductions. The
runtime also changes the crossing evaluation order; prove that separately by
finite-sum/scheduling invariance. Preserve boundary endpoints, winding/marking,
peripheral slopes and the carried framing factor. In particular, R1 preserves
the unframed knot type but changes the bracket unless its recorded scalar
correction is included. A successful Python replay is execution evidence;
formalization still owes correctness of the local marked graph rewrites.

Use the existing `TL/Faithful.tensorIso` and recoupling development to establish
that the evaluated coefficients are the same skein elements, then prove that
column assembly in the Lê basis gives the specified peripheral insertions U/V.
The TL isomorphism alone neither identifies the peripheral slopes nor proves
Lê's slide-kernel/basis theorem. Under the agreed trust boundary, the named
geometric identification and Lê presentation/basis input remain explicit;
the algorithmic realization and the transformations from those inputs must be
proved. Do not substitute numerical rank checks or assumed U/V correctness for
these obligations. The final claim is stored Â annihilation, with E the forward
shift, Q multiplication by q^n and EQ=qQE, not Ĥ or minimality.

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

### U/V construction from valid marked diagrams — 2026-10-20

The user requested the construction proof assuming valid input diagrams. The
stepwise argument and exact remaining boundary are recorded in
`lean/UV_CONSTRUCTION_VALIDITY.md`. New `SkeinUV/Gluing.lean` formalizes the
runtime's channel weights and power moments: the grouped moment is the bilinear
closure of the two fused halves with the loop operator applied j times, under
the explicit diagonal fusion-tree pairing and eigenvalue identities. It also
proves that the framing scalar on every channel applies once to the whole
closure. The corresponding local TL identities must still be instantiated.

`SkeinUV/FramedColumns.lean` proves that the scalar correction after reduction
produces the coordinates of the corrected insertion, using linearity of the
Lê basis map rather than an assumed algebra structure on the slide quotient.
`GluingExamples.lean` checks channel collisions and loop moments, including a
negative example ruling out overwriting a channel's previous contribution.
Remaining construction work includes local recoupling/indexed tree norms,
loop eigenvalues, Weyl character descent and exact framing bindings. Valid
geometry does not discharge those algorithmic obligations.

### Descent, 6j scalars and framing progress — 2026-10-20

`CharacterDescent.lean` now proves the signed Chebyshev evaluation, the singleton
zero orbit, independent two-variable products, finite orbit sums and exact
exponent-lattice transport. `IntegerRecoupling.lean` matches integer-arm theta,
the regular delta factorial ratio, the normalized per-summand 6j expression and
the specialized loop scalar to the Engine definitions. `Framing.lean` proves
combination/cancellation of the carried and final scalar powers, and their
inversion under A -> A^-1. These do not yet discharge the production generic
factorial grouping, arbitrary dictionary-to-Weyl-orbit partition, arbitrary
fusion-tree TL identities or geometric writhe/sign binding.

The existing TL recoupling endpoint theorems use the equal-external-color table;
the runtime needs the general external-label version. Record that distinction
rather than treating a scalar formula match as a geometric recoupling proof.
Twenty-eight exact Sage differential checks pass, with receipts in
`lean/validation/skeinuv-sage-descent-recoupling-2026-10-20.json`.

### General-colour TL fusion proof — 2026-10-20

Added `TL/GeneralTrees.lean`: left- and right-associated trees for arbitrary
external colours x,b,c, their mixed tetrahedron pairing, diagonal norms derived
from the TL bubble identity, and spanning of the right-associated tree family
in the projected generated space. No equality b=c is required.
`TL/GeneralRecoupling.lean` derives the local expansion from that spanning and
pairing, extends it through arbitrary linear tangle contexts, and proves the
weighted sum formula used by a fusion stage. Its coefficients are the native
TL tetrahedron pairing divided by the target norm. Loop-value nonvanishing and
regularity of nonzero target trees are explicit coefficient-domain conditions;
the change-of-basis identity is not an assumed field of a structure.

`TL/FusionDerivation.lean` supplies a finite proof object generated only by
these local moves, addition, scalar multiplication and composition. Its
soundness theorem proves preservation of the actual TL denotation for every
such finite weighted sequence. It is not yet a parser/refinement theorem for
the production's tuple slicing and serialized tree indices, nor a proof that
all affine scalar specializations match the native coefficients.

All 27 modules in this dedicated dependency graph compile with 2048 MiB and
one thread. Printed dependencies contain only standard Lean axioms; the record
is `lean/validation/general-trees-2026-10-20.json`. Narrowed the JonesWenzl
umbrella import and made Kappa's linear-combination tactic import explicit to
compile the existing foundations within that memory limit; their mathematical
statements and proofs are unchanged. The general native-tree proof now exists;
remaining work is its production coefficient/index binding, long-tree norm
bookkeeping and other end-to-end obligations already listed.

### Completed general finite-tree TL layer — 2026-10-20

The tree result now goes beyond the local three-strand change of basis.
`TL/BinaryFusionTree.lean` defines finite labelled binary trees, their actual
TL evaluation, and recursive vertex factors. A composition lemma derives the
parent Gram operator from its two child Gram operators. Structural induction
therefore computes the norm of every admissible finite binary tree.

`TL/FusionTreeFamily.lean` separates fixed shape from internal labelling. It
proves, by shape induction, that distinct admissible labellings have zero mixed
Gram operator, including unequal root labels. At a fixed root this yields the
full diagonal pairing, and the self norm is exactly the product of one
native theta/Delta factor per vertex, multiplied by the root Delta on closing.
No full-tree norm or orthogonality field is assumed.

`SkeinUV/TreeGluing.lean` derives coefficient extraction, uniqueness under
nonzero computed norms, and weighted gluing from those identities. Its
`fusion_and_gluing` theorem composes the previously proved finite native TL
recoupling derivations with the computed tree pairing. This completes the
native finite-tree norm/orthogonality/recoupling-soundness layer under the stated
admissibility and regularity conditions. It does not assert that every binary
tree family spans an arbitrary unspecified skein module, or that production
serialization is already formally refined to this tree datatype.

The dedicated graph has 32 passing modules, with source hashes and only
standard Lean axioms recorded in `lean/validation/general-trees-2026-10-20.json`.
Three-leaf and balanced four-leaf fixtures check admissibility, distinct left
and right subtree channels, and their norm factors. The next U/V work is the
production indexing/affine-scalar binding, followed by the remaining descent,
framing and peripheral-action connections; the tree induction itself is no
longer an open obligation.

### Certificate interface and scope — 2026-10-20

The user confirmed that the algorithm should emit a certificate Lean can check,
with complete small executions as the next target and arbitrary supported finite
instances admitted by the theorem. This accompanies the function-by-function
formalization; it does not replace the production algorithm with an unrelated
evaluator. A complete certificate must connect the marked input and enhancement
moves, local TL evaluations, independent slide rows and basis, U/V columns,
coefficient/framing/index transport, exact orbit residual and specialization
regularity. A saved JSON success flag or source hash is never an accepted proof.

Implemented `SkeinUV/AnnihilationCertificate.lean` for the last finite algebraic
portion of `certify_knot.sage:check`: data consists of the initial vector, exact
matrix and coefficient homomorphism, operator coefficients, and r+1 orbit
vectors. The Boolean checker verifies the initial vector, all r semilinear
steps, a nonzero leading coefficient and exact zero residual. `check_sound`
proves accepted data annihilates the supplied vector; `check_complete` proves
any such finite exact annihilation admits a witness. `check_sound_pairing`
transports that zero through an arbitrary linear pairing. `advance_Q` proves
EQ=qQE when sigma(Q)=qQ. None of these assumes the stored operator annihilates.
They are uniform in rank and order; no knot-specific constants occur.

This does not assert that every knot currently has a supported Lê presentation,
that every requested operator annihilates, or that every certificate can be
checked within practical memory/time. Current U/V producer geometry is the
specified two-bridge/Lê setting. The remaining end-to-end obligations above
must still be discharged to turn residual acceptance into the claimed colored
Jones annihilation result.

`CertificateExamples.lean` provides two accepting and six rejecting exact
rational fixtures (including matrix orientation and order zero). They use
kernel-checked arithmetic proofs, not native evaluation axioms. They are not
yet an end-to-end certificate for a named small knot. The exact rational-function
export/normalization bridge from production data remains to be implemented.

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

### First M1 implementation — 2026-10-20

Implemented `SkeinUV/Labels.lean` and `SkeinUV/Coefficients.lean`, with small
kernel-checked boundary fixtures in `SkeinUV/Examples.lean`. Affine label
addition/negation commute with integer-color evaluation; generic label powers
multiply correctly and specialize under u=A^a, v=A^b to the intended monomial.
The production `qi` quotient specializes to the existing balanced Laurent
quantum integer for every nonnegative evaluated label, with an explicit
nonzero-denominator hypothesis. The implementation correspondence is to the
displayed formula in `generic.py`; this does not verify the Python interpreter.

Run `python3 lean/gen/check_skeinuv.py`. All four targeted modules, including
the existing `QuantumInteger` dependency, compiled successfully with one thread
and a 4096 MiB cap. Printed dependencies of the new public bridge theorems use
only `propext`, `Classical.choice`, and `Quot.sound`. Source hashes and results
are recorded in `lean/validation/skeinuv-bridge-2026-10-20.json`. The dependency's
umbrella Mathlib import was narrowed to the libraries actually required; its
existing proofs were recompiled. The full aggregate library was not rebuilt.

The next implementation step added `SkeinUV/Parity.lean` and
`SkeinUV/Halving.lean`. These prove that the accepted even affine coefficients
justify the runtime's constant-coefficient sign, and that exact coefficientwise
division by two commutes with color evaluation. Positive and rejection fixtures
include negative even coefficients and rejected odd coefficients. All six
targeted modules now compile under a 2048 MiB cap with one thread; the printed
new theorem dependencies contain only standard Lean axioms. The validation
record above has been updated to these sources and limits.

Further implemented `Channels.lean`, `Chamber.lean`, and
`FactorialCancellation.lean`. The integer channel set is sound and complete
under nonnegative-small and big-at-least-small hypotheses; its parametrization
is injective. Lexicographic nonnegativity is proved in a nested integer chamber,
including a common chamber for any finite set of accepted inequalities. A
negative fixture demonstrates why arbitrary small-color specialization is not
covered. Balanced integer exponents cancel a shared factorial prefix when all
factors are units. The necessary unit and finite-tail factorization hypotheses
are explicit. All nine targeted modules compile and pass the axiom audit with
the same 2048 MiB, one-thread limit.

Added `QuantumFactorial.lean` and `RuntimeFactorials.lean`: quantum-factorial
recursion and prefix/tail decomposition, nonvanishing from individual factors
or sufficient non-root-of-unity conditions, exact regular factorial ratios,
and the specialization theorem for an entire balanced generic factorial group.
The latter connects the actual generic-qi tail products to the original
factorial ratio; it is no longer just an abstract common-prefix identity.
The eleven-module targeted build and axiom audit pass at 2048 MiB. Nine exact
Sage tests cover constant factorials, affine groups with negative offsets, and
rejection of an unbalanced group. Their source-pinned results are in
`lean/validation/skeinuv-sage-factorials-2026-10-20.json`; these tests support
implementation correspondence and are not universal Python correctness proofs.

### Algebraic assembly progress — 2026-10-20

Implemented sparse contribution accumulation and collision/zero handling in
`Frontier.lean`; owner partition and finite event scheduling/recovery identities
in `Scheduling.lean`; degree-decreasing monic slide reduction and relation
preservation in `SlideReduction.lean`; and column orientation/reconstruction
and semantic preservation in `Columns.lean`. `RowNormalization.lean` justifies
normalizing a valid nonzero relation. `Semantics.lean` composes locally proved
transition semantics; its local proofs must still be supplied for production
moves. `PeripheralColumns.lean` connects the computed reduced columns to the
coordinates of each U/V insertion under the specified Lê basis equivalence.
These conditional assembly theorems do not supply the missing local graph
rewrite, TL recoupling, geometric marking or insertion-diagram proofs.

Additional coefficient bridges cover twist exponents and the existing Engine
quantum-integer/factorial definitions. Thirteen source-pinned finite Sage checks
cover emitted transitions versus serial accumulation and slide-row validation;
see `lean/validation/skeinuv-sage-transitions-2026-10-20.json`. As before,
differential tests are not universal implementation proofs. The ancillary
`HVerification.lean` result is not part of the U/V→Â completion criterion.
All 27 modules in the targeted dependency graph compile with a 2048 MiB
limit and one thread; printed dependencies contain no nonstandard axioms.
This is not a full aggregate-library build. Results are retained in
`lean/validation/skeinuv-bridge-2026-10-20.json`.

M1 remains partial: connect the runtime's generic admissibility filter to these
chamber and integer-color theorems, prove its dictionary/group partition matches
the finite-product model, and then prove the local theta/recoupling bridges.
M0's complete production/geometry audit also remains open.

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

Latest targeted validation: 29 modules pass with no unexpected axioms; see
`lean/validation/skeinuv-bridge-2026-10-20.json`. This does not complete M0–M8.

U/V assembly validation: all 32 targeted modules pass with only standard
Lean axioms; gluing fixtures include shared-channel addition and zero/two-loop
moments. Full construction correctness is still conditional as recorded above.

Descent/scalar-link validation: 36 targeted modules pass after source-hash
checks; no nonstandard axioms. The 28 additional Sage tests are finite exact
checks, not replacements for the remaining general TL and grouping proofs.

### Mathlib construction reuse — 2026-10-20

The character-descent polynomial now uses Mathlib's rescaled Chebyshev `C`
composed with `-X`, with proved zero/successor equations preserving the signed
runtime recurrence. The singleton zero-orbit convention remains an explicit
wrapper returning 1, rather than the Chebyshev value 2.

Sparse frontier collection is a list sum of `Finsupp.single` contributions;
append and permutation invariance use the standard list-sum lemmas. Finite
event execution is `List.foldl`, and checkpoint composition uses
`List.foldl_append`. The existing runtime-facing names and mathematical
statements are retained.

The coefficient shift and matrix action are packaged as a Mathlib
sigma-semilinear map `advanceMap`; the existing `advance` interface applies that
map. Scalar transport follows from `LinearMap.map_smulₛₗ`, retaining the
convention E Q = q Q E when sigma(Q) = q Q. These refactors change the supporting
constructions, not the remaining geometric or production-refinement obligations.

Validation after the refactor: all 36 modules in the SkeinUV example dependency
graph compile at 2048 MiB with one thread; the axiom audit reports only standard
Lean axioms. The refreshed source hashes and compilation logs are in
`lean/validation/skeinuv-bridge-2026-10-20.json`. Existing positive/negative
coefficient, descent, frontier and annihilation-certificate fixtures are included.
The Sage implementation is unchanged; its historical differential checks were
not rerun for this Lean-only refactor.

### Production indexed-tree norm bridge — 2026-10-20

Added `SkeinUV/ProductionTree.lean`. `FusedState` records the exact prefix,
marked-block, terminal and suffix layout used by `run.fused_norm`. `decode`
uses the production slice boundaries on natural-colour inputs and checks that
re-encoding reproduces every boundary colour and channel as well as p and n.
`decode_tree_binding` proves that accepted data are exactly the tree's ordered
leaves and postorder internal channels. Missing/extra channels and truncated
zip inputs cannot pass. This is an acceptance/soundness theorem; a universal
completeness theorem for every well-shaped input has not yet been supplied.

`norm_eq_engine_product` specializes the recursively proved native binary-tree
norm to the product of Engine theta/Delta factors. The proof includes right
subtrees in shifted TL categories; it does not assume a full-tree norm formula.
`fused_norm_eq_native` identifies the four production loops with that scalar.
`runtime_normalized_norm` further identifies the external
Delta(2b)/theta(a,a,2b) normalization with the normalized TL closure, assuming
the root-channel binding to 2b. The algebraic identity uses field division;
application to a successful runtime evaluation must also retain its nonzero
normalization-denominator and regular-specialization conditions.

`ProductionTreeExamples.lean` checks first/interior/last/singleton blocks,
rejects missing/extra channels and invalid block bounds, checks the explicit
nested tree and admissibility, and expands the norm into distinct vertex
factors. `gen/test_skeinuv_production_tree.py` compares the actual `fused_norm`
function body against an independent recursive tree calculation on 57 small
exact cases. External labels are specialized before evaluation to a=2,b=1,
with A=2; importing the production orchestration and running a knot computation
are unnecessary. Source hashes and values are retained in
`validation/skeinuv-production-tree-sage-2026-10-20.json`.

This closes the indexed norm connection for accepted natural-colour layouts.
Still open are the full affine/Rat specialization and dictionary-group binding,
the production `fuse_local` sequence-to-native-recoupling derivation, local
Morse-event geometry, loop-eigenvalue instantiation, and the previously recorded
marked-diagram, descent, framing and peripheral-action obligations. No complete
knot-diagram-to-U/V theorem is claimed.

Validation of this addition and its combined dependency graph: all 62 targeted
modules pass at 2048 MiB with one thread, with only standard Lean axioms and
current source hashes in `lean/validation/skeinuv-bridge-2026-10-20.json`.
This includes the earlier Mathlib refactor and all existing SkeinUV fixtures.

### Affine Counter and normalized-norm specialization — 2026-10-20

`SkeinUV/AffineRat.lean` models the entire nonzero factorial Counter by a
`Finsupp`, computes its affine-coefficient fibers and each fiber's minimum
constant offset, and implements the constant/nonconstant branches of
`generic.py:Rat.value`. `value_specialize` proves that this grouped expression
specializes to the ungrouped signed quantum-factorial product. The proof uses
Mathlib's fiberwise product theorem, so no partition correctness or final
factorial equality is an input assumption. It includes zero-Counter removal,
negative offsets, balanced exponents, the global sign guard, and finite regularity
bounds. `orders_in_chamber` derives a common sufficiently large nested chamber
and a finite order bound from the accepted lexicographic factorial guards.

`SkeinUV/AffineNorm.lean` compiles theta/Delta products into that same Counter.
The exact coefficientwise half-arm formula is recovered by `theta_of_arms`;
`half_arm_decomposition` reconstructs the input triangle from its computed
half-arms under the production coefficientwise-even guard.
Its affine tree representation carries half-arms and requires the actual child
labels to equal their corresponding arm sums. Nonnegative specialized arms
imply admissibility (`supported_admissible`); scalar or norm equality is not
assumed. `generic_specialize` and `generic_native_norm` connect the full grouped
program to the integer Engine norm and native TL Gram scalar. The theorem
`normalized_generic_native` also includes the external Delta/theta normalization
and concludes equality to the normalized native TL closure. Sign and balance
conditions apply to the complete Counter, not separately to each vertex.

Current regularity hypotheses include a nonzero quantum-integer quotient
denominator and nonzero quantum factorials at all natural orders. This is a
conservative regular domain, appropriate to the generic parameter; the theorem
does not assert the maximal domain at exceptional roots of unity. A finite
support-order bound and the complete program's parity/balance guards remain
explicit. Connecting arbitrary serialized production inputs to the supported
half-arm tree representation, and verifying their complete admissibility and
geometric bindings, remain separate front-end obligations. Python execution is
still covered by source-pinned implementation correspondence, not a verified
interpreter theorem.

`AffineExamples.lean` checks negative minimum offsets, balanced and rejected
unbalanced groups, accepted/rejected signs, and a genuine affine boundary tree.
`gen/test_skeinuv_affine_norm.py` leaves aa and bb symbolic when executing the
actual `fused_norm` body, then compares its values, the ungrouped factorial
product, and independently evaluated tree norms at several integer colors.
There are 48 passing exact comparisons and four rejection checks; the receipt
is `validation/skeinuv-affine-norm-sage-2026-10-20.json`.

Validation after the affine specialization step: all 65 modules in the combined
SkeinUV graph pass at 2048 MiB and one thread, with no nonstandard axioms.
Current source hashes and compiler results are retained in
`lean/validation/skeinuv-bridge-2026-10-20.json`. No full knot computation or
new cloud run was performed.

### fuse_local grouping and indexed stages — 2026-10-20

`SkeinUV/FuseLocal.lean` follows `resident.py:fuse_local` at the tuple and
finite-frontier level. Splitting and rejoining are inverse on the supported
slice lengths, so distinct input tuples cannot overwrite each other during
initial dictionary grouping. `parameters_global_indices` proves the exact
u/previous/old/following/terminal callback arguments, including the use of an
updated previous channel and the final external terminal.

The local block is processed by the increasing `range(n-1)` schedule. Currying
models grouping by prefix/suffix; Mathlib linear maps prove that running each
group and then rejoining equals expanding each source through that schedule
and collecting all destinations. The argument permits arbitrary coefficient
callbacks, hence applies to the actual generic recoupling callback without
assuming it is topologically correct. Every stage preserves the local tuple
length; fixed slice lengths make final assignments collision-free across
separate groups. Zero contributions and cancellations are represented by
finite-support accumulation, matching the runtime's cleanup.

`native_stage_sound` instantiates the tuple replacement with the existing
arbitrary-colour TL recoupling theorem in a surrounding linear tangle.
`native_candidates_filter` proves that omitting channels outside the two
admissibility tests leaves the result unchanged. The candidate list is both
complete for these integer tests and duplicate-free.

`gen/test_skeinuv_fuse_local.py` extracts only the actual production function
body, without starting its actor orchestration. It compares grouped evaluation
with an independent full-tuple, global-index execution on genuine affine source
frontiers. The 29 exact symbolic cases cover first/interior blocks, multistage
fusion, reversed input order, empty frontiers, zero accumulation and unchanged
inputs. Both paths use the same production scalar callback for the algorithm test.
A further 160 comparisons check every encountered affine coefficient against
an independent factorial-sum formula at two integer specializations. These
finite tests support the coefficient match but do not prove arbitrary Python
execution or the full generic affine Racah-sum specialization.

### Integer recoupling coefficient and native-stage connection — 2026-10-20

`FuseLocalScalar.nativeCoefficient_eq_engine` uses the existing general
`TetMain.tetNet_eq` and theta theorems to identify the exact argument order
`recouple(u,previous,old,following,terminal,e)` with the native TL coefficient.
The proof includes the required tetrahedron rotation and theta symmetry and
has no equal-external-colour restriction. `nativeCoefficient_eq_runtime_all`
also covers invalid target channels, where both coefficients vanish.
`runtime_stage_eq_native` identifies the filtered integer runtime kernel with
the full native expansion. `runtime_stage_sound` derives target regularity
from the stated genericity hypotheses and proves that this actual indexed
stage preserves the surrounding linear tangle.

The old tetrahedral dependencies were not all cached. Their first validation
hit memory limits, and the Racah certificate needed more than the initial
three-minute allowance. They were subsequently checked with a one-thread,
12 GiB ceiling and a ten-minute per-module limit. The new structural layer
itself remains checked at 2 GiB. This was a bounded recheck of existing general
TL lemmas, not a replay of any knot computation.

The functional correspondence covers arbitrary callback coefficients and is
therefore applicable to the symbolic production path. The semantic scalar
bridge proved here is for the integer recoupling formula. A universal bridge
for every admitted affine Racah summation range, and the construction of the
whole stage-context sequence from serialized marked diagrams, remain open.
The earlier affine Counter/norm theorem does not by itself prove either of
those remaining statements.

Final validation of this addition: the 86-module combined graph is validated
with current source hashes, reusing unchanged previously checked modules and
compiling the new/dependent modules under the recorded bounds. All accepted
records have only standard Lean axioms. The 29 exact algorithm comparisons and
160 independent scalar checks pass. See
`lean/validation/skeinuv-bridge-2026-10-20.json` and
`lean/validation/skeinuv-fuse-local-sage-2026-10-20.json`.

### Full finite affine Racah-sum specialization — 2026-10-20

`SkeinUV/AffineRacah.lean` now compiles the complete `generic.recouple`
summand into one `AffineNorm.Program`: all twelve high-minus-low factorials,
six inverse color factorials, the signed Racah term, and the delta/two-theta
normalization. `summand_eval` proves its integer formula, and
`value_specialize` proves the whole finite sum equals `Engine.recouple`.
The exact lower/upper face permutation, specialization of halving, selected
max/min bounds, and resulting range length are all proved. Bounds carry
membership and affine comparison certificates, rather than a hypothesis
asserting equality of the desired sums. The comparisons hold eventually in
the nested chamber by `Bounds.eventually_chamber`.

The mathematical theorem accepts **every finite nonnegative constant span**.
There is no assumption `count <= 8` in `Bounds` or `value_specialize`.
The former runtime cutoff has now also been removed from Python and
`AffineRacahGuards.lean`. The checked runtime wrapper selects bounds lexicographically
and distinguishes inadmissible-zero, unsupported-interval, and unsupported-
factorial outcomes. `checked_specialize` connects accepted output to the
integer coefficient. `triangle_eventually` derives the specialized half-arm
conditions from coefficientwise parity and the affine triangle inequalities.

`AffineRacahNative.value_eq_native` then proves equality with the native TL
recoupling coefficient for arbitrary external colors, using the existing
integer tetrahedral bridge. The regularity assumptions remain explicit:
nonzero quantum factorials at all natural orders, the quantum-integer
denominator nonzero, accepted completed-Counter parity/balance, nonnegative
factorial orders at the chosen specialization, and admissible triangles in
that chamber. No claim is made at singular roots of unity or at small colors
outside the chamber. An affine parity rejection need not imply that every
integer specialization is inadmissible; the zero branch is not promoted to
such a universal claim.

`AffineRacahExamples.lean` constructs a ten-term interval (`count = 9`) to
check that longer intervals are admitted without an artificial upper bound.
`gen/test_skeinuv_affine_racah.py` compares the actual source's complete
Counters against an independent compiler and checks 48 exact full sums,
246 individual summands, three guard cases, and two explicit ten-term sums.
The receipt is `validation/skeinuv-affine-racah-sage-2026-10-20.json`.

This closes the accepted finite affine Racah scalar gap noted above. The
remaining production gap is construction of the complete sequence of native
stage contexts from serialized marked diagrams, together with the other
geometric/framing/descent connections. Python execution itself remains an
audited boundary, not a Lean theorem about the interpreter.

Validation of this step: 90-module SkeinUV dependency graph validated against
current source hashes, with five modules freshly compiled and 85 unchanged
validated records reused. All checked declarations use only standard Lean
axioms. The exact affine Racah source tests above pass. The graph receipt is
`lean/validation/skeinuv-bridge-2026-10-20.json`.

### Remove the Python Racah cutoff — 2026-10-20

`generic.recouple` now requires only a nonnegative constant span. The call to
`(hi-lo).constant()` still rejects nonconstant/unbounded ranges, and negative
spans still raise `ValueError`. There is no fixed upper bound on a finite sum.
The Lean checked wrapper has the same updated guard. Exact source tests now
include 10- and 11-term sums as successful runtime calls; nonconstant ranges,
unsupported affine parity, and inadmissible-zero behavior are still checked.
Validation after removing the runtime cap: all 44 runtime unit tests passed;
48 exact Racah sums and 246 summands passed, including 10- and 11-term
intervals. Existing factorial, transition, descent/recoupling, affine norm,
production tree, and fuse-local correspondence checks also passed against
the updated source. The 90-module Lean graph remains validated.

### Production fusion stages connected to native TL contexts — 2026-10-20

`FusionSequence.lean` constructs the context of every production fusion stage.
A typed `Spine` records the untouched following-color/terminal pairs;
`expandBlock` accumulates the already-fused block. `stageContext` combines
those pieces, and `stage_source` / `stage_target` prove compatibility with the
actual native `treeLeft` / `treeRight` morphisms. `output_sound` proves the
complete recursive expansion preserves the original TL morphism. No input
field assumes a local or whole-sequence tangle equality.

`FusionSchedule.lean` connects this recursive proof to the actual mutation
schedule. `cursor_parameters` proves all five arguments at each step, including
the newly replaced previous channel. `schedule_eq_rows` identifies the ordered
`range(n-1)` loop with the recursive expansion for arbitrary scalar callbacks.

`ProductionFusion.lean` constructs the typed spine directly from boundary
colors and the original channel tuple, with a length check preventing zip
truncation. The final target interpretation is proved independent of the
original channels that are overwritten. `tuple_sound` and `group_sound` prove
native correctness for one source and an entire sparse group, respectively.

`DiagramFusion.fuseLocal_diagram_sound` connects the literal
split/group/stages/join operation to these native interpretations. It proves
fixed-layout preservation, lossless reassembly, and correctness with arbitrary
source coefficients and collisions. `DiagramGroup.ofTrees` supplies the native
prefix from a binary fusion tree and the exterior from the untouched suffix
spine. The remaining input is the diagram's native prefix/exterior meaning;
this is the separate Morse-event/compiler and geometric identification task,
not a per-fusion-stage equality assumption.

`AffineFusion.affine_coefficients` supplies the scalar-table obligation from
the proved full affine Racah specialization. A finite table contains labels,
intervals, argument matches, and parity/order/regularity evidence. Its entries
do not contain asserted coefficient equalities. Unqueried keys can be extended
by the proved integer formula; `affineCoefficient_hit` ensures every recorded
production query uses its actual affine expression. Complete certificate
export from the Python producer remains part of the later certificate task.

The source-pinned test `gen/test_skeinuv_fusion_sequence.py` extracts the actual
`resident.fuse_local` function and compares it with the recursive schedule and
explicit tree grafts. It covers 55 configurations, 10,517 tree contexts, and
8,410 accumulated collisions, including genuine affine colors, singleton
blocks, longer blocks, and blocks ending at the final boundary. All exact
comparisons passed. The receipt is
`validation/skeinuv-fusion-sequence-sage-2026-10-20.json`.

This closes the fusion-stage/context construction obligation at the native
input-diagram boundary. It does not prove marked-diagram enhancement, Morse
compilation, crossing/cup/cap interpretation, encircling-loop geometry, full
Weyl dictionary descent, or the final framing/convention and certificate
assembly connections.

Validation of the production-context step: 96-module SkeinUV graph validated
with current source hashes; seven files freshly compiled, including the new
fixtures and umbrella, and 89 unchanged checked modules reused. All printed
axioms are standard Lean axioms. No large knot computation or cloud run was
started or modified.

### Native pieces from the emitted Morse word — 2026-10-20

`MorseWord.lean` interprets cups, caps, and crossings between arbitrarily
colored cables in the native TL category. `Code.eval_reverse` proves the
right-half traversal law from the native dagger identities: reverse the
order, exchange cups and caps, and retain crossing signs. In particular,
`dag_block_crossing` handles unequal cable widths rather than borrowing the
equal-color plat evaluator.

`MorseCompiler.lean` decodes the emitted event list using its ordered cable
boundary. Cups introduce two fundamental strands; caps check those strands;
crossings use the sum of preceding cable widths as their strand offset.
`compilePieces` locates `block_loop`, compiles the prefix and reversed suffix,
and accepts only matching boundary colors and a valid marked interval.
`checkedPieces` extracts native prefix/exterior maps from successful
acceptance, with no morphism or semantic equality supplied by the caller.
`common_boundary`, `exterior_eq_reverse`, and `closed_eq_compiled` prove the
boundary, reflection, and native composition statements for those maps.

`CompiledFrontier.frontierValue_initial` identifies the production initial
singleton with its native trivalent vertex, using projector absorption.
`FrontierWitness.check_sound` and `closed_sound` specify a sound finite
native-equality acceptance route for supplied sparse frontiers. This route
requires an exact decidable TL model and accepted native equalities; it has
not been run on production sparse frontiers. It is not a universal proof of
`generic.serial_step`.

All ten saved production event lists are exported by
`gen/gen_skeinuv_morse_fixtures.py` and accepted by Lean kernel reduction in
`MorseCompilerExamples.lean`, without `native_decide`. Source-side checks cover
30 color specializations, 5,724 event transitions, and seven malformed-event
rejections. The source receipt is
`validation/skeinuv-morse-compiler-sage-2026-10-20.json`.

This completes native piece construction for accepted emitted words. The
broader compiler-to-production-frontier obligation is still open: prove the
mixed-color sparse cup/cap/crossing coefficient updates denote these native
maps, or instantiate and execute the finite native-equality checker. The
rational spatial curve's identification with its emitted word, marked
Reidemeister/enhancement moves, and marked-loop geometry also remain separate
geometric obligations. This work does not assert that all of item 1 is closed.

Validation: the 102-module targeted SkeinUV graph passes with current source
hashes and only standard Lean axioms (seven fresh modules, 95 reused). The
main `JonesRec` umbrella remains outside this validated scope: its existing
`Character.olean` is missing and the transitive source
`JonesRec/Holonomic/ExternalPower.lean` is absent. The new compiler modules and
all catalog fixtures compile successfully.

### Native serial event coefficients — 2026-10-20

`SerialRecoupling` proves the missing inverse association for arbitrary
external colors. The left-tree span and the right-tree projector absorption
are derived from native fusion and one-dimensionality. The normalized native
pairing is identified with `recouple(b,c,e,z,x,y)` using a proved tetrahedral
symmetry. This supplies the second recoupling in the runtime exchange formula.

`SerialCrossing.crossing_treeLeft` proves the mixed-color crossing matrix is
exactly `sum_e recouple(x,a,i,b,y,e) * twist(a,b,e,sign) *
recouple(b,a,e,y,x,j)`. Both crossing signs and unequal cable widths are covered;
the swapped cable order and its width transport are explicit.

`SerialCupCap` proves the fundamental cup amplitudes
`recouple(1,1,0,x,x,i)`, the returning cap amplitudes
`recouple(x,1,i,1,x,0) * delta(1)`, and the vanishing of nonreturning cap
channels. `SerialBoundary` handles the first-position unit cup, the cap's
zero-channel selection, and the first crossing's twist coefficient.

`SerialSparse` proves arbitrary sparse crossing and returning-cap weights
aggregate to the native local maps, including collisions and cancellation.
Its filter theorems identify the finite full-range sums with the runtime's
admissible-channel filters; `loop_one` identifies native delta with the
runtime's delta(1). These results use the existing generic parameter and
nonvanishing hypotheses, with no asserted local semantic equality.

The independent test `gen/test_skeinuv_serial_native.py` compares the actual
`generic.serial_step` output with an exact planar matching model at A=2.
The oracle builds Jones–Wenzl projectors and native trivalent vertices and
composes cups, caps, and crossings; it never calls a recoupling formula.
All 191 full sparse-map comparisons pass: 90 crossings, 81 cups, 20 caps.
This includes mixed colors, both signs, first-position events, empty output,
multiple source states, and merged destinations.

Scope: this proves the local coefficient layer and its channel-wise sparse
aggregation. A single theorem for the literal whole-tuple `serial_step`
operation still needs to connect each tuple slice to its native prefix and
suffix context and compose the resulting indexed steps with `Morse.Program`.
The tests cover that execution correspondence finitely; they do not replace
that universal proof or the separate spatial-diagram identification.

Validation of the local serial coefficient step: 125-module targeted SkeinUV
graph, with 24 freshly compiled files and 101 unchanged checked dependencies.
All printed axioms are standard Lean axioms. The receipt remains
`lean/validation/skeinuv-bridge-2026-10-20.json`; the exact native source
comparisons are in `lean/validation/skeinuv-serial-native-sage-2026-10-20.json`.
The pre-existing main-umbrella missing-source limitation is unchanged.

### Whole-tuple serial contexts and compiler composition — 2026-10-20

The local-only scope above is superseded by `SerialContext` through
`SerialComposition`. The prefix tree and untouched suffix are constructed
from the tuple itself. Naturality moves the physical crossing, cup, or cap
through those contexts. `SerialTuple`, `SerialReadout`, and
`SerialInsertionReadout` identify their values with the original `Morse.basis`,
including width casts, changed crossing channels, inserted cup channels, and
deleted cap channels. The first-position and rejected-cap branches are covered
by `SerialHead`, `SerialHeadCup`, `SerialHeadCap`, and `SerialRejectedCap`.
The empty-boundary terminal cap is included. Crossing and insertion layouts
can be recovered from any length-correct in-range tuple; local admissibility
is extracted from the serial tree's admissibility.

`SerialAction` identifies the full sparse rows with the actual
`Morse.Action.code.eval` primitives. `SerialComposition.run_sound` then proves
that the literal sparse execution equals `Morse.native` over a checked
`Morse.Program`. `compiled_pieces_sound` applies this to both production halves,
starting at the producer's singleton, and closes them by native dagger
composition. The symbolic first-crossing fixture uses the actual decoder.

The composition input is `Serial.Trace`: every source state in each finite
frontier must have one of the proved structural `RowCase` layouts, with the
appropriate admissible channels. This contains no supplied native equality,
map, or coefficient formula. It is still an explicit hypothesis: automatic
construction/preservation of these structural traces for every accepted
production word remains to be proved. Consequently this is not yet an
unconditional correctness theorem for every Python diagram run. General
spatial/marked-diagram identification and affine certificate export remain
separate open gates.

The independent exact planar comparison still passes all 191 sparse event
cases. Current module hashes and kernel/axiom checks are recorded in
`lean/validation/skeinuv-bridge-2026-10-20.json`.

### Automatic admissible traces — 2026-10-20

The structural-trace hypothesis in the preceding section is now discharged.
`SerialInvariant` defines a fusion-path invariant, equivalent to `Morse.Supported`
on nonempty boundaries and extended by the empty tensor unit. `SerialAutomaticRows`
proves that every admissible source and compiler action has a `RowCase`.
`SerialSupport.kernel_preserves` proves that every nonzero emitted destination
satisfies the invariant; `SerialCorrectness.step_preserves` lifts this result
through finite sparse accumulation, including cancellation.

`trace_of_admissible` constructs `Trace` by induction over every checked
`Morse.Program`. `run_correct` and `run_correct_of_supported` require only the
initial admissibility and the existing generic-parameter/nonzero-dimension
hypotheses. `production_correct` applies the result to both compiled halves
from the admissible initial singleton. No intermediate certificate or semantic
equality is supplied. `output_invariants` explicitly records the preserved
state length, root label, and tree admissibility.

The proof exposed an actual runtime edge case: a cap may close to zero strands
and a subsequent cup may reopen them. Both the serial and emitted-transition
Python paths now create the canonical one-entry zero-channel state on this
empty-boundary cup. The Lean runtime model uses the same rule. A decoder-built
close/reopen program exercises automatic trace construction and preservation;
exact native and serial/emitted differential tests cover the runtime fix.

The automatic trace/support gap is closed. Spatial/marked-diagram identification,
affine certificate export, and the independent geometric/framing interfaces
remain outside this result.

Validation of the automatic-trace step: 149-module targeted Lean graph, with
18 affected modules freshly compiled and 131 unchanged hashes verified; only
standard Lean axioms. All 45 runtime tests and 197 independent exact native
comparisons pass, including closure/reopening of the empty boundary. Receipts:
`lean/validation/skeinuv-automatic-trace-2026-10-20.json` and
`lean/validation/skeinuv-bridge-2026-10-20.json`.

### Final U/V assembly — 2026-10-20

The algebraic assembly gap is closed by `ProductionAssembly.matrix_operator`
and the paired `ProductionAssembly.Checked.correct`. The input is the actual
finite list of left/right slide polynomials and U/V insertion columns, with
integer monomial fields `(a,b,bp,y,c)`. `ProductionPolynomial` interprets these
as `c*t^a*x^(b+bp)*y^y`; it proves coefficient reflection agrees with negating
`a`, while leaving the other fields and column index unchanged.

`ProductionSlides` constructs the normalized reducer from each independently
supplied right-minus-left slide row of degree `rank+j`. It derives that the
normalized rows vanish from equality of the two raw diagram meanings. Explicit
nonzero rational-times-t-power leading witnesses justify the production
normalization and are regular at t=-1. `Input.build` checks positive rank,
array coverage, leading witnesses, slide degrees, and prepared column bounds.
It does not manufacture higher slide rows by multiplying a single relation.
`ProductionReduction.reduce_eq_while` identifies the terminating formal
reducer with the source's leading-degree cancellation loop.

Diagram framing is applied before mirror reflection; surface writhe and slope
correction are applied after reduction. Their combined exponent is
`(mirror ? -diagramFraming : diagramFraming) - surfaceWrithe - slope`.
U defaults to slope 0 and V to slope 1; explicit overrides are retained.
The theorem derives mirror invariance of the power basis and identifies the
resulting matrices with the coordinate matrices of the transported peripheral
operators, on arbitrary vectors. `rowMajor_entry` proves output entry `(i,j)`
is coefficient i of input column j, with no transpose.

This completes the final algebraic assembly requested as item 5. Its remaining
inputs are independently stated geometric facts: meanings of raw peripheral
and slide diagrams, the Lê basis identification, and coefficient-reflection
transport. It does not establish spatial/marked-diagram identification,
general affine producer/export refinement, encircling-loop geometry, or the
full dictionary-to-Weyl-orbit descent. In particular, the checked algebraic
domain is not claimed to be an exact model of every Python parser check.

Validation: the targeted 156-module Lean graph has current source hashes;
eight new or affected modules were freshly compiled, with only standard Lean
axioms. Independent source-level tests passed 48 U/V pairs (96 matrices) over
ranks 1–4, both independent mirror flags, varied framing and slope overrides,
and five rejection cases. They exercise actual `run.execute`,
`SlideReducer.columns`, and row-major serialization using supplied polynomial
inputs, and compare with an independent dense basis solve. Geometric input
correctness is not inferred from these tests. Receipts:
`lean/validation/skeinuv-bridge-2026-10-20.json` and
`lean/validation/skeinuv-production-assembly-sage-2026-10-20.json`.

### Complete dictionary-to-character descent — 2026-10-20

Item 4 is now proved by `ProductionDescent.output_correct` and
`DescentSerialization.output_terms_correct`. The input is the canonical
numerator/denominator coefficient dictionary exposed by the rational-function
runtime. A checked run derives the result from four finite tests: a single
nonzero denominator monomial, the boundary exponent lattice, independent Weyl
reflections, and integral coefficients after accumulation. No pre-partitioned
orbit list, grouping certificate, or output equality is supplied.

`LaurentDictionary` proves the denominator shift, exact divisions by 2 and 4,
and the compensating A exponent. It constructs the inverse on accepted lattice
keys, proving that the runtime's dictionary assignments cannot overwrite
another supported term. `WeylDictionary.partition` partitions the actual
support by `(e,abs(i),abs(j))`, including absent entries as zero. Its finite
check is equivalent to independent reflection invariance. Zero exponents give
singleton sign sets, so the orbit size is exactly one, two, or four.

`CharacterDictionary` accumulates the signed Chebyshev coefficients into the
actual finite output dictionary, including cancellation before the integrality
check. The integer output has the same coefficients as the rational result.
The composed theorem proves equality with the original numerator divided by
the denominator, for arbitrary formal units over a field carrying the rational
coefficients. The denominator is proved nonzero. `DescentSerialization` binds
this output to the five-field `ProductionPolynomial.Term` list used by U/V
assembly: `(e,b,0,d,c)`, with integer c and nonnegative b,d.

Validation: 162-module targeted Lean graph; seven new or affected modules
freshly compiled, 155 unchanged hashes verified, and only standard Lean axioms.
Kernel examples cover successful checked descent, missing-reflection rejection,
zero-denominator rejection, zero orbits, signed lattice shifts and accumulation
before integrality. Source-pinned tests pass 227 exact rational-function
comparisons, 15 Chebyshev checks, five fixed/zero/cancellation checks, and nine
rejections. The oracle substitutes the returned characters directly into
QQ(A,u,v), independently of the grouping algorithm.

This closes dictionary-to-Weyl-orbit descent and connects it to the completed
assembly layer. The remaining end-to-end U/V obligations are spatial/marked-
diagram identification, general affine producer/export refinement, and
encircling-loop geometry, including the geometric input meanings required by
the assembly theorem. Python/Sage internals and serialization are not a
verified interpreter; the theorem begins with their canonical finite input
dictionaries. Receipts: `lean/validation/skeinuv-bridge-2026-10-20.json` and
`lean/validation/skeinuv-dictionary-descent-sage-2026-10-20.json`.

### Native encircling loops and production moments — 2026-10-20

Item 3 is complete. `EncirclingTrace` constructs the meridian as a positional
cup, two cabled Kauffman crossings, and a cap. Schur's lemma gives scalar
action on the color projector; the native fusion resolution computes the
trace. `EncirclingScalar` evaluates the two neighboring channels, and
`EncirclingEigen.encircle_eigen` derives the factor
`-(A^(2*n+2) + A^(-2*n-2))` for every natural color, including zero. Reversing
all crossing signs gives the same unoriented meridian. Only the existing
generic-parameter and nonzero quantum-dimension hypotheses remain.

`EncirclingNaturality` derives movement of this actual loop through every
generated planar morphism from cup/cap slides and the dagger. This is not an
assumed ribbon-naturality or loop-eigenvalue axiom. `EncirclingTrees` inserts
any number of these loops around any selected subtree, through its full cable
width, and proves the corresponding power of the selected root eigenvalue.
`native_block_moment` combines that identity with the proved tree Gram pairing
and norm, eliminating the loop-action premise from the grouped moment theorem.
`native_block_runtime_moment` supplies the exact specialized affine runtime
factor rather than an independently specified eigenvalue.

`EncirclingProduction` locates the marked middle block in the production
prefix/block/suffix tree. It proves the `p+n-3` channel lookup for nonsingleton
blocks. The proof exposed a runtime bug for a one-strand block: the channel is
its leaf color, not an internal-state slot. A shared `block_channel` helper now
handles this in serial, batched, and resident weight accumulation. The general
`runtimeChannel_eq_middle` theorem includes that singleton case. No upper
bound on block size or color was introduced.

Validation: 172-module targeted Lean graph, with 11 new or affected modules
freshly compiled and 161 unchanged hashes checked; standard Lean axioms only.
Independent exact planar-matching tests pass 180 cases, using three rational
parameters, both crossing signs, cup/cap naturality, color projectors and
repeated loops on vertices. All 33 selected runtime/batch/resident tests pass,
including the singleton regression. The 96-matrix assembly suite and its five
rejection cases were rerun against the updated runtime.

Remaining end-to-end obligations: spatial/marked-input identification and
general affine producer/export refinement, including the independent geometric
input meanings required by assembly. Native encircling geometry, dictionary
character descent, automatic serial traces/support, and final algebraic assembly
are now proved. Receipts: `lean/validation/skeinuv-bridge-2026-10-20.json`,
`lean/validation/skeinuv-encircling-sage-2026-10-20.json`, and
`lean/validation/skeinuv-encircling-runtime-2026-10-20.json`.

### Affine scalar export refinement — 2026-10-20

Added an exact, kernel-checkable boundary for the actual rational fractions
reported by `generic.py:Rat.value` and `recouple`. `recouple_programs` now
exposes the same complete finite Counter list consumed by `recouple`.
`gen/export_affine.py` exports that metadata and all intermediate rational
fractions; its generated Lean proofs check the Counter list against the
independent Racah compiler and verify the arithmetic with sparse polynomial
cross products. No numerical sampling or native-evaluation axiom is used.

The general soundness chain is `SparseLaurent` → `AffineCertificate` →
`AffineExport.checked_counter/checked_racah/checked_native`.
`Certificate.denominators` provides the exact finite pole obligations.
`AffineExportTable` returns `none` on missing data, with no integer fallback.

Item 2 is **partially complete**, not closed: the full affine channel/support
and serial dictionary accumulation still need to consume these checked
reports and connect their final dictionaries to production U/V serialization.
The scalar certificate theorem alone does not certify the entire Python
producer. See `lean/UV_CONSTRUCTION_VALIDITY.md` for the precise boundary.

`Certificate.checked_rational_function` interprets the accepted report in
Mathlib’s fraction field of the Laurent-polynomial algebra. In that formal
field, acceptance itself proves all denominator guards; no separate
nonvanishing premise is needed. Explicit pole guards enter only on
specialization. This is a universal local algebra theorem, not a claim that
a finite regression suite certifies knot production.

Validation for this increment: 180-module targeted graph, nine newly compiled
modules and 171 verified unchanged hashes; only standard Lean axioms. The
bounded exporter suite passes 15 checks (six accepted scalar exports and nine
rejections). Larger two-term multivariable verification remains a recorded
performance limitation. The source refactor also passes the existing 48-sum,
246-summand Racah suite and 16 transition/slide checks. These are local
regressions, not a proof of the remaining diagram-to-production connection.


### Whole-producer model and certificate composition — 2026-10-20

Added a coefficient-polymorphic model of both diagram halves, every local
fusion stage, duplicate-state accumulation, normalized tree weights,
encircling moments and diagram framing (`ProducerKernel`, `ProducerSyntax`).
`ProducerNative` and `ProducerDictionary` identify this model with the
accepted native serial programs, literal grouped `fuseLocal`, and sparse
intersection pairing. `ProducerNativeUV.produced_compiled` derives the
integer-colored whole-column correspondence from a compiled diagram and
checked scalars; no scalar-equality or Trace premise is supplied.

`ProducerReplay` checks every consumed scalar against its independently
reconstructed expression and every arithmetic normalization by polynomial
cross multiplication. It skips an unused product factor only after proving
the first factor is zero. `ProducerDescent`, `ProducerFormal`,
`ProducerAssembly`, and `ProducerUV` compose the checked model through
character descent, term serialization and the existing U/V assembly.
`ProducerUV.Result.correct` is a theorem for every result returned by this
model, with independent formal A/u/v variables and no separate pole premise.

**Item 2 remains open.** This is a checked producer model, not yet a proof
that every runtime-accepted affine Python execution is accepted by it.
The remaining boundary is an actual full-diagram export/reader binding and
the affine-to-native channel/support correspondence across the admitted
chamber. In particular, the source-level affine model and the integer-colored
native theorem must not be presented as an already proved universal affine
refinement. No new example suite is offered as a substitute for that proof.


### Affine specialization through the checked producer — 2026-10-20

Read `MISTAKES.md` before this increment. Item 2 is still open; the statements
below discharge specific correspondence obligations and do not certify the
live Python diagram-to-U/V producer.

* `AffineChannels` and `AffineChannelEnumeration.intersect_eventually` prove
  the actual affine intersection enumerates exactly the native candidate
  list, up to permutation, throughout a derived nested chamber. This covers
  every choice of constant leg, the fallback pair, duplicate exclusion, and
  constants larger than the other specialized color. Successful enumeration,
  nonnegative boundary labels, and compatible quartet parity are required;
  their propagation through the full diagram remains to be proved.
* `ProducerSpecialization.checked_recouple_eventually` connects a successful
  checked scalar lookup to the native Engine coefficient, retaining the full
  Racah sum. The source triangle tests and label nonnegativity remain explicit
  structural conditions. Parity, Counter acceptance, denominator regularity,
  and generic quantum-factorial nonvanishing are derived, not supplied as
  scalar-equality hypotheses.
* `AffineSeparation` proves finite affine labels stay distinct in a derived
  chamber. `ProducerSpecialization` uses this to preserve nonzero polynomial
  denominators, including every intermediate certificate division.
* `ProducerGerm` uses Mathlib germs and the localization universal property to
  transport any formal rational identity to that chamber, including total
  inverses of identically zero subexpressions. `ProducerSpecializedColumns`
  applies this to the actual accepted producer output. The public
  `Producer.Affine.Result.specialized` combines all four serialized column
  families in one chamber without a caller-supplied pole or Trace premise.

The last theorem still evaluates the affine control flow. It does **not**
identify that control flow with a native compiled knot diagram. Remaining:
propagate support/nonnegative/parity and finite candidate correspondence
through serial steps and all fusion stages; consume the resulting native
interpretation at the public result; bind a full live Python export/reader.
A concrete boundary mismatch also needs treatment: affine `boundary` allows
any pair of equal colors at a cap, while native `Morse.decode` accepts the
fundamental pair `[1,1]`. The proof must account for the wider source behavior
without silently narrowing runtime acceptance.

Validation: the 201-module targeted `SkeinUV.Examples` graph was audited with
bounded single-thread Lean compilation and source hashes; see
`lean/validation/skeinuv-affine-specialization-2026-10-20.json`. No new example
or knot benchmark is used as evidence for the universal correspondence.


### Equal-color cable caps — 2026-10-20

The previously recorded **cap acceptance mismatch is removed from the
production native compiler**. `Producer.Native.Input.compile` now uses
`Morse.Cable.compilePieces`, which accepts every adjacent equal-color pair,
including colors zero and greater than one, and rejects unequal colors.
`Morse.decode` is retained as the lower-level fundamental-cup/cap compiler;
it is no longer the production admission rule for general colored caps.
Python's runtime acceptance has not been narrowed.

`ColoredCap` constructs the native map as the dagger of the projected cable
cup. It proves agreement with the old cap at color one, the head-cap loop
factor `Engine.loop A a`, zero for nonreturning channels, and the returning
coefficient `Engine.recouple A x a i a x 0 * Engine.loop A a`. The last two
identities also hold in generated prefix and untouched suffix contexts.
These are proofs for arbitrary colors, not finite color tests.

`ColoredCapSupport` derives support preservation for all accepted cable
programs, including a cap at position zero and an empty output boundary.
`ProducerCable.columns_cable` and
`Producer.Native.produced_compiled_cable` connect the new compiled boundaries
and literal sparse updates through complete fusion and serialized columns.
`Input.compile_source` binds the result to the original instruction list.

This resolves the cap-specific admission/primitive gap. Item 2 remains open:
the universal affine-to-native control/support transport and full live Python
export binding are not established by this increment. In particular, the
new cable program's automatic support theorem is not itself a proof of the
entire program's equality to its composed TL morphism; the cap primitives and
their surrounding-context identities are the native facts now available for
that composition.

Validation: `lean/validation/skeinuv-colored-caps-2026-10-20.json` records the
206-module targeted graph audit, fresh compilation and standard-axiom checks.

### Part 1 scope and projection proofs — 2026-10-20

The user clarified the current task as **any valid input diagram → emitted
Morse word**. Diagram enhancement is deferred. Peripheral slope identification
is not being claimed by the following projection work.

Read `MISTAKES.md`. Part 1 is **not complete**. The new results discharge
specific geometric calculations used by the existing compiler:

* `Projection.intersection_iff` proves soundness and completeness of the exact
  rational open-segment intersection formula for transverse projected edges.
  `source_formulas` identifies its parameters with `skein2disk.seg_intersection`;
  `crossing_height_parameters` connects them to `compile_morse.coordinates`.
* `Projection.allCrossings_complete` proves exhaustive enumeration of eligible
  unordered segment pairs for arbitrary finite inputs. Sorting preserves this
  event collection. `crossing_order` and `reversed_order_forces_crossing` prove
  the local order facts, and `determinant_slope` includes downward-directed
  strands. `overFirst_iff` uses the actual y-depth comparison.
* `ProjectionShear` constructs the actual affine coordinate change and its
  inverse as homeomorphisms. Scaling the parameters gives a jointly continuous
  ambient isotopy; every time preserves the two puncture lines and their
  complement. This does **not** justify the separate per-vertex perturbation.

Still required for the public diagram-to-word theorem: prove the numerical
perturbation certificate implies an embedding isotopy (including adjacent
edges), then prove the complete sorted-event sweep maintains geometric active
strand order through cups, caps, vertices and crossings and returns the fixed
puncture endpoints. Connect that theorem to the literal production compiler
input/output. No such full-sweep theorem is asserted here. Existing successful
Python compilations and local proof results do not establish it.

Validation is recorded in
`lean/validation/skeinuv-projection-2026-10-20.json`. No knot benchmark, active
runtime change, enhancement proof, or U/V completion claim is part of this step.

### Polygon input, perturbation and loop straightening — 2026-10-21

The input boundary is now stated precisely: `compile_morse` takes closed 3D
polygonal curves. Construction of those polygons from a planar knot diagram,
peripheral identification, and enhancement are separate tasks. This increment
continues the geometric justification at that polygon boundary; it does not
claim the complete event-sweep/compiler theorem.

`PolygonPerturbation` proves the displacement bound on every point of a moving
edge and the adjacent-edge length/dot/cross guards, using the runtime constants.
`SegmentDistance` proves both branches of the nonadjacent separation test:
axis-aligned box lower bounds and exact closest-point optimality inequalities.
`PolygonMotion` assembles these finite numerical conditions into a jointly
continuous family of topological embeddings of the compact polygon domain.
Its `projectedMotion_isEmbedding` and `projectedMotion_continuous` compose the
physical perturbation with the actual coordinate shear. No isotopy premise is
supplied. The finite `Data.Checked` conditions still need their complete
polygon-list/reader binding to the live Python compiler.

Two actual geometric admission gaps were repaired in Python:

* The old perturbation check tested punctures only over heights `[0,1]`, although
  the compiler extends them over the entire sweep. The test now spans all
  original and physically perturbed vertex heights. `certified_d2` also checks
  the two box-constrained optimality conditions and recomputes the asserted
  distance from its witness. These are ordinary runtime checks, retained by
  Python `-O`.
* The old `block_loop` straightening test skipped strands exactly on the upper
  or lower horizontal loop edge. It could accept a collision there even with
  a contiguous selected block. `certify_block_straightening` rejects all swept
  horizontal-edge contacts. `BlockStraightening.rational_check_real_time`
  proves the per-point rational guards imply no contact with any of the four
  loop edges at every real time, with constant inside/outside membership.

`ProjectionSweep.frontier_constant_on_band` additionally proves that an exact
active frontier remains correct throughout a band without vertices or
crossings. Still open: derive those band hypotheses and all cup/cap/ordinary-
vertex/crossing transitions from the full generated event list, compose them
through `compile_morse`, and bind the finite geometric checks to its returned
word and metadata. The fixed deterministic perturbation must also have a fully
explicit generic-projection admission contract; the embedding-isotopy theorem
alone does not prove Morse genericity. Part 1 remains open at those boundaries.

See `lean/validation/skeinuv-polygon-2026-10-21.json` for the bounded Lean/axiom
checks, exact regression tests, and pinned source hashes. No knot benchmark or
cloud execution was started or modified.

### Sweep proof progress — 2026-10-21

The requested sorted-event invariant is still **not a completed compiler
correctness theorem**. This increment adds the following checked ingredients:

* `ProjectionSweep.consecutive_event_gap`: consecutive entries of a strictly
  height-sorted combined event list enclose no other event.
* `frontier_from_generated_band`: derives constant active membership/order
  from the enumerated intersection collection, vertex-height exclusion, and
  explicit projected-line genericity. Distinct parallel lines are allowed;
  skipped adjacent pairs are handled by their shared endpoint.
* `SweepLocal`: geometric order-preservation proofs for cup insertion, cap
  deletion, ordinary-vertex replacement, and crossing transposition; birth/death
  membership inequalities; the counted cup position equals the prefix length.
  The crossing reversal follows from the actual affine slopes and common
  crossing point. These proofs do not assume the updated list is ordered.
* `SweepBandIsotopy.relativePoint_isEmbedding`: a jointly continuous family
  of embeddings straightens an ordered band to chords between its actual
  endpoints. Both boundary slices and vertical punctures stay fixed.
* `SweepCrossingConvention.geometric_unit_crossing`: the actual y-depth test
  gives the native TL left-over/right-over convention. The opposite overpass
  gives the inverse crossing under the usual loop-parameter hypotheses.

Still required: derive the geometric conditions for **each** update from one
explicit generic polygon admission predicate; establish all active-set changes
and the initial/final states in that same model; induct through the concrete
compiler, including its emitted prefix; and identify the local event tangles
with the cup/cap/crossing generators and glue their isotopies to the band
isotopies. The Python polygon/event reader binding is also open. No theorem
about every accepted `compile_morse` output is claimed here. In particular,
projected-line genericity is an explicit hypothesis, not something proved by
the fixed rational perturbation. Enhancement remains deferred.

Validation: `lean/validation/skeinuv-sweep-2026-10-21.json` records the updated
216-module dependency audit. No knot example or benchmark substitutes for the
missing induction.

### Full sweep induction under geometric validity — 2026-10-21

The local-lemma-only status above is superseded for the explicitly valid,
sliced polygon model. `SweepDiagram.Valid` states only geometric conditions:
fixed punctures, moving endpoints within the outer cuts, consecutive isolating
windows, the cup/cap/vertex/crossing incidence inequalities, common projected
positions, appropriate equal/unequal depths, transversality, and exclusion of
other endpoints or projected intersections in each window. It contains no
execution trace, active list, word, or preservation premise.

The complete chain is now checked:

1. `SweepValidity` / `SweepGeometry` derive support through the windows and
   adjacency at caps/crossings from geometric isolation. `SweepStep` proves
   all four updates preserve the entire geometric frontier.
2. `SweepInduction.sweep_total` (in the `Projection` namespace) constructs the
   whole operational execution by induction, simultaneously proving the
   final frontier. `valid_diagram_compiles` establishes the initial and final
   puncture boundaries directly from their geometric conditions.
3. `SweepRealization` independently computes each symbol's position and sign
   from the actual live segments and coordinates. Every operational run emits
   exactly that complete geometric word.
4. `SweepReconstruction.gluedCarrier_eq` proves the original spatial segment
   image is exactly the union of the event slabs and their boundary, using
   real segment parameters. `valid_diagram_morse_realization` combines the
   execution, geometric word, and exact spatial reconstruction.
5. `SweepDiagram.compileMorse_correct` in `SweepNative` proves the executable
   geometric compiler agrees with the incremental sweep semantics, has this
   geometric Morse realization, and is accepted by the existing `Morse.compile`
   with fundamental boundary `[1,1]` on both ends.

Scope is precise: this is an exact geometric Morse presentation of valid
sliced polygonal diagrams, with the original spatial pieces retained. It is
not a new theorem identifying arbitrary realizations in a general ambient-
isotopy quotient or proving Reidemeister invariance. Nor does it prove that the
Python input reader, fixed perturbation, and event producer always construct
`SweepDiagram.Valid`. Those front-end bindings remain separate. Enhancement,
framing, and inserted `block_loop` decorations are outside this plain sweep
statement, as requested.

Validation: `lean/validation/skeinuv-full-sweep-2026-10-21.json`.

### Relative ambient sweep and runtime genericity — 2026-10-21

The earlier lack of an ambient comparison is now resolved **under an explicit
local literature assumption**. `Projection.diagram_to_morse_relative` supplies
an elementary realization of the entire compiled word and an ambient isotopy
from the original valid sliced polygon, fixing both boundary planes, the
exterior, and both complete puncture lines. The existing native Morse compiler
accepts the word. `RelativeAmbient` proves the gluing; `RelativeTopology`
performs the full sweep induction. Only isolated-slab normalization is supplied
by `RelativeTopologyLiterature`, a visible theorem parameter. It does not
assume whole-diagram correctness or successful compilation. See
[the exact assumption and references](../../lean/RELATIVE_TOPOLOGY_ASSUMPTIONS.md).

The Python runtime now checks the chosen rational projection for horizontal
edges, projected overlaps, nonincident endpoint contacts, equal crossing
depths, and coincident event heights. All edge pairs, including punctures and
adjacent edges, are examined; legitimate shared vertices and disjoint parallel
edges remain allowed. These guards run with `certify=False` as well. The
returned metadata records a separate projection-genericity certificate.

This completes the relative sweep theorem for `SweepDiagram.Valid` under the
stated topology assumption. It does not mechanize the Python reader and event
producer's binding to that predicate. Enhancement and `block_loop` remain
outside the plain-word theorem. Validation:
`lean/validation/skeinuv-relative-topology-2026-10-21.json`.

### Affine boundary compilation — incomplete item 2

`Producer.Affine.boundary_native` now constructs the full native cable
program for every accepted affine boundary traversal. It needs only that the
colour map sends literal one to one; it does not need global injectivity.
`RawDiagram.native_compile` derives successful compilation of both halves and
their common block boundary from the original accepted instruction list.
`AffineSupport.Chain.native_eventually` specializes all triangles in an
explicit affine chain in one common chamber.

**Item 2 remains incomplete.** These results do not derive affine chain
support through all serial and fusion updates, do not prove candidate-list
completeness for every visited call, and do not identify all scalar queries
and final columns with the native calculation. The public
`Result.specialized` theorem still evaluates affine control flow. A general
reindexing proof requiring global injectivity and scalar agreement was
attempted and discarded: those assumptions would reintroduce the missing
obligations and global specialization injectivity is false.

No example tests are offered as evidence of full correspondence. Compilation
and the current incomplete scope are recorded in
`lean/validation/skeinuv-affine-boundary-2026-10-21.json`.

### Complete affine-to-native producer correspondence — 2026-10-21

This section supersedes the preceding “incomplete item 2” status for the
**checked producer model**. `Producer.Affine.Result.native_output` now proves
that every accepted public result retains its published matrix assembly and
that all four serialized source-column families specialize to the complete
native producer in one derived chamber. Its only input is the accepted
`Result`; it requires no supplied Trace, frontier, scalar equality, global
specialization injectivity, channel-list equality, or support cutoff.

The proof connects the following obligations through the actual compiler:

* `AffineSerialSupport` propagates the affine tree invariant through every
  cup, equal-colour cap, and crossing, including empty-boundary transitions.
* `AffineBoundaryBudget` derives the invariant of at most two nonconstant
  boundary colours from the two puncture strands. This is a structural
  invariant, not a bound on the number of states or channels.
* `AffineFiniteChannels` derives successful finite intersection enumeration
  and exact native channel completeness at every recoupling. Prefix-tree
  compression preserves the colour invariant.
* `AffineSerialTransport`, `FusionPathSchedule`, `AffineFusionLayout`, and
  `AffineFullFusion` transport both entire serial traversals and every
  in-place fusion stage. Layouts and all tuple indices are derived from the
  original valid states and accepted position/count bounds.
* `AffineColumnTransport` includes all input contributions and final key
  matching. `ProducerSupportKeys` makes the finite support independent of
  coefficient values. Nonnegativity and separation of the generated labels
  derive the required finite injectivity; duplicate paths remain additive.
* `AffineNormTransport`, `AffineTwistTransport`, and
  `AffinePrimitiveTransport` prove all six actual checked scalar cases.
  This includes full Racah sums, both crossing signs, all three norm chains,
  their join, automatic native-tree decoding, and external normalization.
* `AffineSyntaxSupport` proves every scalar occurrence in the complete
  emitted circuit is supported. `AffineReplayNative` interprets successful
  replay with the native scalars, including arithmetic normalization and
  zero pruning. A skipped factor needs no missing scalar certificate.
* `AffineNativeColumns` composes checked replay, serialized character
  descent, both serial programs, complete fusion, and the diagonal pairing.
  `AffineNativeUV` applies that result to the four jobs extracted from the
  accepted public input and retains the matrix-output binding.

All event lists, stage lists, channel lists, and supports are finite and
exhaustive in these proofs. No running-time or memory bound is needed.
No example evaluations are used as evidence of this universal statement.

Validation: `lean/validation/skeinuv-affine-native-2026-10-21.json` records
255 transitive modules, including the fresh dependency-affected compilation
and the final theorem's actual axiom output.

The representation boundary remains explicit: these are the source-pinned
Lean compiler and checked scalar/row data. This does not verify the Python
interpreter or its reader implementation, construct an enhanced/peripheral
diagram from an arbitrary knot, or eliminate the separately documented
relative-topology and peripheral/basis literature inputs. Those are distinct
from the affine-to-native fusion gap closed here.


### Item 3 audit: peripheral and slide identification — 2026-10-21

Item 3 remains open; no geometric correctness assumption has been replaced
by a proved production identification in this update.

The exact source-side counterexample is `knot(1997, 1)`. Its vertex 19 is
`(997/999, 1, 1)`. With the default shrink `epsilon = 1/1000` about
`(3, 1, 1/2)`, that vertex becomes `(1, 1, 1999/2000)`. The original closing
edge runs from `(1, 1, 0)` to `(1, 1, 1)`, so the purported push-off meets the
original knot. Appending the meridional helix preserves that vertex.
This concerns the polygon before projection perturbation; perturbing a
singular input does not supply the missing peripheral isotopy. It does not
assert that this parameter pair passes the final producer admission checks.

`lean/validation/check_peripheral_obstruction.py` reproduces the actual
source enumeration without the linking projection or Sage. Its receipt is
`lean/validation/peripheral-obstruction-2026-10-21.json`.
`PeripheralObstruction.contains_collision` proves the exact rational
collision for every vertex list containing this vertex. The Python source
membership audit and the kernel-checked rational theorem are distinct.

`PeripheralTorus.straighten` proves an explicit ambient torus isotopy for
any genuine degree-one graph section, including the abstract integer
correction in `corrected_isotopy`. It does not identify the Python polygons
with sections, extend the isotopy into the knot complement, or certify
framing. These lemmas are not completion of item 3.

The concrete work still needed is a certified collar construction and
meridional correction for the runtime peripheral polygons, and a certified
embedded band plus compatible closing arcs/framing for `slide_geometry`.
Only then can the relative-isotopy and handle-attachment literature results
identify the constructed U/V and slide pairs and discharge `hu`, `hv`, and
`hslides` in `ProductionAssembly.Checked.correct`. Linking number alone
cannot discharge those hypotheses. The source geometry and active remote
computations have not been changed by this audit.


### Peripheral slope and framing composition — 2026-10-21

`PeripheralIdentification.certified_peripheral_identified` now derives the
whole generated peripheral curve's `(1,s)` slope and the evaluator framing
`-s` from a certified radial annulus and isolated closing patch. It handles
all integer slopes, positive and negative turns, and the zero-turn case.
The proof identifies every straight diamond-helix segment with its continuous
phase, assembles the unchanged exterior and local patch, removes the periodic
phase by an explicit torus shear, and applies relative isotopy extension.
The three runtime framing factors simplify to `(-t^3)^(-s)` for arbitrary
projected and reference writhes. Slopes 0 and 1 give the U/V cases.

The theorem has explicit marked regular-neighborhood, relative extension,
and surface-linking literature inputs. It does not assume a whole-output
slope equality or a correct evaluated column. The precise hypotheses and
references are in `lean/PERIPHERAL_SLOPE_ASSUMPTIONS.md`. Its geometric
`CertifiedCollar` input is distinct from a serialized Python receipt; there
is no new claim that a reader/interpreter constructs Lean proof terms.
Slide-band identification and geometric-to-matrix composition remain open.
The earlier item-3 audit is historical and its blanket statement that no
slope/framing composition exists is superseded for this certified model.

Validation: `lean/validation/skeinuv-peripheral-identification-2026-10-21.json`.

### Checked ribbon neighborhood recognition — 2026-10-21

`SlideNeighborhood.checked_polygon_regular` now derives a regular-neighborhood
chart for the actual checked core and planar boundary polygon. `SlideAdmission`
proves complete-segment separation, polygonal-chain connectedness, and
whole-core containment from finite checks. The PL literature interface supplies
Jordan recognition, thin neighborhoods, annular collapse, collapse recognition,
and neighborhood uniqueness; no input supplies the desired neighborhood or
motion. `checked_polygon_marked` additionally fixes checked exterior marked
points. `slide_certificate` emits the exact rational admission input through
`slide_admission.py`. This completes the planar corollary, not the periodic
projection transport or the framed handle-slide-to-production composition.
See `lean/SLIDE_NEIGHBORHOOD_ASSUMPTIONS.md` for the explicit assumptions.

### Whole-ribbon cylinder transport — 2026-10-21

Completed the transport stage of the slide-geometry argument:
`CylinderBoundary.crosssection` proves the runtime's exact rectangular
cross-section is a homeomorphism from the period-six circle.
`PeriodicRibbon.checked_boundary_transport` uses finite edge/translate
checks to prove embedding of the entire disk and transport of its actual
marked core. Positive, negative, and arbitrarily distant translates are
covered; compact extrema rule out nesting. The general Jordan nesting
consequence is an explicit literature parameter. Python now emits and
checks the matching `periodic_ribbon_input`.

The full framed slide relation remains open: the local theorem must live
in the attached manifold and concern bands, and the production closure
bands/writhe corrections must be identified with its initial/final bands.
No new assumption of that target relation or of a production motion was
introduced by this transport proof.

### Boundary-path and relative-skein composition — 2026-10-21

`SlideClosure` now proves the literal producer slice identities and complete
edge lists for complementary arcs closed with one reversed connector. Its
`Runtime.closePair_cuts` verifies the exact endpoint/height-checked pure
constructor. `SlideRowRealization` proves that the local relative framed
slide equality, under the linear exterior gluing maps and raw diagram
interpretations, gives `hslides` and zero normalized right-minus-left rows.
The projection/reference-framing factors cancel algebraically. No explicit
runtime band or numerical slide motion is needed. This completes that
composition layer, not the outstanding concrete instantiation of its local
topological and diagram-evaluation inputs; see `lean/SLIDE_COMPOSITION.md`.


### Explicit framed handle-slide literature input — 2026-10-21

Added `FramedHandleSlideLiterature.lean`, with
`FramedHandleSlide.Literature left right` citing Lê §§5.5–5.6.2 under the
specified compatible local framings in the attached manifold. Added
`hslides_from_literature` and `normalized_rows_from_literature` to consume
that input through the existing algebraic composition. It is an explicit
parameter, not a global axiom or a proof of the external topology inside
Lean. Concrete geometric/evaluation bindings are still required; see
`lean/SLIDE_COMPOSITION.md` for the precise trust boundary.

### Production exterior gluing maps — 2026-10-21

Completed item 2's constructors in `SlideExterior.lean` and `SkeinGluing.lean`:
shared connector, every indexed independent basis family, runtime-sized
perturbation bounds, whole-edge support clearance, generator-level gluing,
relation preservation and quotient descent. The values of `productionClose`
on both local arc classes are proved to be the literal closed polygons with
the same basis components. `hslides_from_production_exterior` now uses this
constructed family, retaining only the separate local-literature and
semantic-binding inputs. See `lean/SLIDE_EXTERIOR_GLUING.md`.


### Column-to-closed-skein binding audit — 2026-10-21

The requested concrete `leftEvaluation`/`rightEvaluation` binding remains
open. `produced_compiled_cable` ends at the native sparse calculation;
`hslides_from_production_exterior` starts from a chosen skein presentation
and interpretation. That interpretation has not been implemented. Thus
this binding depends on the concrete-model instantiation, contrary to the
previous suggestion that the numbered tasks were independent. Do not
count another conditional wrapper or a runtime-defined meaning as its
completion. Details are in `lean/SLIDE_COMPOSITION.md`.

### Source-column binding in the TL/6j target — 2026-10-21

The user clarified that this task's target is the existing TL/6j algebra.
The prior audit's demand for a separately constructed abstract skein
interpreter was too strong for this binding step. `NativeColumnBinding`
now proves original-source compilation, exact output lengths, and each
row's native TL/6j value, including the framing factor.
`AffineColumnBinding` proves actual per-index row bindings for all four
public affine source families in the existing common chamber. There is
no supplied per-row semantic equality or sample-based extrapolation.
These results do not by themselves instantiate the geometric local-slide
literature input or the final U/V theorem. See
`lean/NATIVE_COLUMN_BINDING.md` and the native-column-binding audit receipt.

### Source-bound final U/V actions — 2026-10-21

`ProductionSourceAction` now derives the accepted assembly from the retained
source arrays and proves both published matrix actions on every vector equal
the linear extension of the original unreduced, convention-corrected source
columns. Acceptance supplies the degree and coverage bounds; the output is
proved square at the requested rank. No independently supplied insertion
operator, basis equivalence, or coefficient-transport identity is needed for
this equality after decoding coordinates as meridian powers. No new skein
quotient is introduced.

`NativeUVAssembly.Result.native_UV_certificate` combines the full public
affine-to-native TL/6j correspondence with an unconditional certificate:
for every vector, each unreduced source insertion minus the decoded output
is a finite linear combination of the actual prepared source slide rows.
The coefficient families are proved to exist, not given as hypotheses.
`output_source_columns` additionally exposes
the original U/V rows, mirror flags, and surface/slope factors. Source diagram
framing is already included and is not applied again at assembly.

This finishes the algebraic composition of the final assembly modulo the
source slide relations, with no geometric or residual-equality premise.
The additional exact-action theorem uses `hslides` explicitly. Deriving that
relation from geometry remains the first two tasks from the latest status
list: source identification and application of the local framed-slide
literature input. The algebraic certificate must not be reported as a proof
that those geometric tasks are complete.
See `lean/NATIVE_COLUMN_BINDING.md` and
`lean/validation/skeinuv-native-assembly-2026-10-21.json`.

### Adopted topology and Lê inputs — 2026-10-21

The general local framed-slide theorem is adopted from Lê, not an open
internal proof task. `LiteratureInputs.FramedAttachment` retains that theorem
for its interpreted attachment pair. Its exterior and common-framing
consequences are proved uniformly for all indices. `NativeUVLiterature`
applies this accepted context directly to the final U/V theorem; no separate
production `hslides` proof is an argument.

The previously parameterized planar regular-neighborhood, Jordan nesting,
isolated-slab normalization, and relative isotopy-extension results are now
adopted as explicitly named external axioms in `LiteratureInputs`. Checked
polygon, marked-point, whole-ribbon, complete-sweep, and peripheral-extension
entry points consume those inputs directly. The literature audit lists the
four external axioms separately from standard Lean axioms. This changes the
declared trust boundary, not the runtime or the underlying algebraic proofs.

Concrete source-to-attachment identifications remain application hypotheses.
They must not be described as a need to reprove Lê, invent runtime bands, or
produce numerical slide motions. Earlier descriptions of the general
theorems as missing obligations are superseded by this adopted-input entry.

### Polygon-to-marked-source construction — partial integration, 2026-10-21

`PolygonSource` now derives the sweep segments from the actual closed polygon
lists plus the two fixed puncture strands and proves the exact full-edge
carrier identity. `GeometricSource` constructs the marked source word from
geometric event windows, proves exact recovery of the marker by `Morse.cut`,
and recovers the geometric word when the marker is removed. The adopted
whole-sweep theorem and the complete affine/native producer theorem are
composed for this same source in `MarkedSweep.produced_native`.

This is partial progress on the requested source-origin binding, not its
completion: these constructors are not yet instantiated with the actual
slide and peripheral constructions, and fusion-loop placement still needs
its geometric connection. `leftSource`/`rightSource` in the final Lê entry
point remain undischarged. No new literature assumption was added for this
work. See `lean/validation/skeinuv-geometric-source-2026-10-21.json`.

### Shared geometry constructor progress (2026-10-21)

The construction is now parameterized, not an 8_11 coordinate snapshot.
`SharedGeometry.Construction` builds all four operands from one record and
`Construction.produced_native` ties every returned source family to its own
polygon sweep in a common specialization chamber. Cylinder transport has a
rational-coordinate identity and a whole-path theorem; the helix has a
whole-edge source identity for both turn directions. Python retains the raw
and subdivided cut, common connector, depth and peripheral radial boundaries,
and the non-catalog production route uses the shared record.

This is still **partial** for the requested geometric conclusion. In
particular, `hslides` has not been derived from this record, the attachment's
framing interpretation has not been bound to its recorded reference integers,
and the peripheral whole-loop/seam composition remains to be made. See
`lean/NATIVE_COLUMN_BINDING.md` for the precise scope. The general topology
literature remains adopted; these are concrete source-composition tasks.

The local operand binding is now explicit in `SharedAttachment.lean`:
`Attachment.local` fixes both arcs from the shared geometry;
`close_coordinates` derives their exact polygon-and-basis closures; and
`polygon_slide` applies the adopted local result to those operands for all
finite basis counts. The remaining source-to-attached-model compatibility is
not established by this theorem. Native scalar equality and equality under a
polynomial-to-attached-module map are different statements. No new axiom has
been added to bridge them without proof.

### Reconstruction followed by attachment (2026-10-21)

The general bridge is now in `SkeinReconstruction.lean`, with the induced
skein-module inclusion map and faithful pre-attachment reconstruction.
`CharacterReconstruction.lean` proves injectivity of the production character
over a coefficient field with an independent character variable.
`AttachmentAssembly.lean` derives `hslides` and both matrix actions through
`attachment.map.comp reconstruction.realize`. These are general bridge
results, not a completed instantiation of the concrete manifold and native
TL evaluation identities. See `lean/SKEIN_RECONSTRUCTION_BRIDGE.md` for the
precise coefficient-field restriction and remaining inputs.

### Producer-backed reconstruction (2026-10-21)

`ProducerReconstruction` now consumes the actual producer correctness theorem;
its canonical reconstructed values are defined from the source circuit without
reading output rows. `NativeReconstruction` substitutes the established native
TL/6j expressions and compiled cable contraction. `ProducerGerm` also proves
the converse from cofinal specialization equality to formal rational equality.

The full pre-attachment skein ring has separate x and x', whereas production
already uses b+bp. `MeridianIdentification` supplies the correct intermediate
factorization through x'=x, justified geometrically by the adopted Lê kernel
result, and proves why full-H0 injectivity would be false. Its producer-backed
attachment theorem is checked, but its genuine diagram-observation and
attachment-kernel inputs remain explicit and uninstantiated. The complete
shared-record-to-genuine-attached-skein theorem is therefore still open.

### 2026-10-21: source-bound native diagram interpretation

`NativeDiagramSemantics.lean` proves the native-diagram comparison for every
accepted typed source; it is no longer an independent input in this TL/6j path.
Compilation is deterministic, the diagram interpretation does not inspect
output rows, and faithful character reconstruction identifies the entire
returned polynomial family with that interpretation. Applying a fixed linear
map preserves the identity. See `Input.Produced.native_diagrams`,
`character_diagrams`, `reconstructed_tl`, `classes_character`, and
`interpreted_tl`. The separate external-runtime boundary is a source
correspondence claim, not a Lean proof of Python execution or static typing.

### 2026-10-21: four-source reconstruction and closed peripheral parametrization

- `AffineReconstruction.Result.reconstructed_sources` applies the existing
  faithful character reconstruction to every job of the accepted public
  affine result. `reflected_sources` transports it through coefficient
  reflection. `SharedGeometry.Production.reconstructed_native` binds this to
  the same four geometric sources and their common native specialization
  chamber. The coefficient-injectivity/character hypotheses are explicit.
- `PeripheralClosure` proves the entire emitted edge list, including the
  bottom join, top join, and implicit closing edge. `source_on_closed_helix`
  extends the former half-open correspondence to both endpoints.
- `PeripheralParametrization.BoundaryCoordinates` records local affine
  boundary coordinates. `ofRadial` derives these from a radial construction
  and the original polygon's local edge coordinates. `polygonMap_eq_source`
  proves equality of the whole piecewise polygonal map, including zero-turn
  inputs, with the torus source. `framed_identified` supplies its relative
  peripheral isotopy and all three framing factors, uniformly in slope.

The request to finish all three items is NOT complete. In particular, there
is still no concrete interpretation of these reconstructed polynomial
classes in `SkeinGluing.Closed attachment.relations` that derives
`NativeUVLiterature.leftSource/rightSource`. The standard local Lê equality
is already available; the missing work is the compatible realization map
and its instance, including prepared-column conventions. Merely putting that
comparison in a new record would not discharge it. The boundary-coordinate
instance also must be connected to the complete shared production geometry
before claiming an unconditional production peripheral theorem.

### 2026-10-21: concrete geometric interpretation map

`GeometricRealization.lean` now constructs the polynomial-to-geometric-module
map on the actual independently placed basis links, using Mathlib's monomial
basis, Finsupp linear combination, and the existing quotient map. Its
attachment-specific `meaning` has no independently supplied interpretation
parameter. The map is unique with those monomial values. The remaining
`leftSource`/`rightSource` comparison is now exposed as membership of the
basis expansion minus the closure polygon in the existing geometric relation
space; it is NOT silently added as a relation, and is NOT proved by these new
equivalences. Full completion remains unclaimed.


### 2026-10-21: whole-network TL transport (bridge remains open)

`MorseObservation` proves canonical TL transport for whole cable programs,
closures and all marked root-channel observations, including arbitrary-colour
caps and framing. Its source-bound theorem retains the exact geometric sweep
and cut. `EqualMeridianObservation` proves the two equal-colour puncture
operators agree under every exterior linear observation. Both avoid any
assumption that the full handlebody is separated by equal-colour observations.

This is not yet the requested end-to-end observation equation: the sparse
`Producer.cableColumns` must still be identified with the categorical
`Morse.Cable.Pieces.observation` for every accepted source, and the genuine
geometric TL interpretation must be instantiated. The detailed boundary is
recorded in `lean/SKEIN_RECONSTRUCTION_BRIDGE.md`. No completion claim is made.


### 2026-10-21: explicit interpretation literature and reused Jones framing

`SkeinInterpretationLiterature` records the framed TL/skein correspondence,
handlebody coordinates and Lê meridian-kernel theorem as scoped literature
inputs. Reconstruction, attachment, and the framed-slide consequence are
proved applications of those inputs; they do not assume correctness of output
rows. A source-to-TL comparison remains explicit in the producer application.

`JonesConvention` applies the existing certified Jones engine theorem with
its actual normalization, for every valid plat and every additional integer
framing. No separate comparison against a preferred knot or framing is
required. Mathematical interpretation of a valid declared source is distinct
from external Python implementation correspondence. The generic literature
statements and the existing Jones framing must not be repeatedly listed as
new mathematical proof tasks. Full sparse-to-network assembly is not claimed
by this addition.


### 2026-10-21: Lê meridian-kernel consequence discharged

`MeridianIdentification.LePresentation` records the adopted full geometric
attachment presentation. Its `kernel_eq` and `meridian_kernel` theorems derive
the kernel and the vanishing of all meridian multiples. All four attachment
and reconstruction APIs now consume that presentation and no longer request
`meridian_relation`. `LiteratureInputs.TwoHandle` no longer stores the desired
kernel equation as a field. The generic sparse-to-network task is separate.


### 2026-10-21: uniform tuple-index safety and shared runtime operations

`TupleIndexSafety.production_safe` constructs safety traces for both accepted
serial programs from initial admissibility. `fusion_prefix_safe` preserves
the contract after every fusion-stage prefix, and `production_fused_safe`
proves it for every state in both final fused dictionaries. The contract
includes exact tuple layouts, safe reads, nontruncating norm zips, and the
selected block channel. Bounds are uniform in all lengths and knot inputs.

Python now routes the duplicated serial/fusion index operations through
`tuple_indices.py`, which checks the proved shape and range conditions before
reading or splicing. `check_tuple_indices.py` binds the reviewed helper
formulas and guards by AST comparison and checks backend routing. This is
source correspondence, not kernel verification of Python execution. No
per-knot orientation or preferred-framing condition is introduced.


## 2026-10-21: full cable serial composition

`CableCorrectness.lean` proves `Morse.Cable.Program.run_correct` for every
accepted cable program and every admissible initial finite frontier. It
composes the existing native crossing/cup identities and arbitrary-colour
cap identities, including head caps, the empty tensor unit, and rejected
channels. The proof derives subsequent support invariants automatically;
there is no supplied trace or row-semantics premise.

`Pieces.contract_correct` applies this to both production halves and any
actual marked boundary map. `Pieces.observation_serial` consequently proves
that the literal categorical observation equals the unfused sparse serial
contraction for every power and recorded framing, from initial root
admissibility and the existing generic TL hypotheses. All three audited
endpoints use only `propext`, `Classical.choice`, and `Quot.sound`.

The full `Producer.cableColumns = Pieces.observation` endpoint remains open:
the tuple-derived fused tree family, norm/eigenvalue readout, and literal
marked map still need to be connected by the existing fusion/Gram and
encircling theorems. The new serial composition does not supply that equality
as an assumption or rename the unfused contraction to `cableColumns`.


## 2026-10-21: implemented operations, using the supplied correspondence

`ImplementedOperations.lean` certifies the operations under their ordinary
structural validity and generic-coefficient hypotheses:

| Implemented operation | Kernel-checked endpoint |
| --- | --- |
| Path-list serial execution with sparse accumulation | `ImplementedOperations.serial` |
| Complete split/group/recouple/join fusion using native 6j scalars | `ImplementedOperations.fusion` |
| Four norm loops plus external root normalization | `ImplementedOperations.norm` |
| Singleton/general block channel selection | `ImplementedOperations.channel` |
| Actual decoded tuple's normalized, framed diagonal weight | `ImplementedOperations.decoded_weight` |
| Repeated meridian action on the selected subtree | `ImplementedOperations.encircling` |
| Matching dictionary keys after accumulation | `ImplementedOperations.diagonal` |
| Finite fusion-family contraction, with normalization and framing | `ImplementedOperations.normalized_moment` |

The fusion theorem now supplies the native 6j coefficient correspondence
itself; the caller does not supply a semantic-equality premise. The norm and
weight results apply to the actual input arrays whenever their decoder
returns the indicated admissible tree. The finite-family theorem derives
orthogonality and meridian eigen-action; neither is a caller hypothesis.

`gen/check_operation_correspondence.py` checks the reviewed runtime AST for
the four norm loops, root initialization, source cut, paired contribution,
framing factor and moment expression, together with the existing tuple
contract. Full function AST pins reject extra mutations outside the listed
expressions. Thirteen source-contract and mutation tests pass. This audit
binds the reviewed Python expressions to the proved operations; it is not a
kernel proof of CPython, Sage or checkpoint execution.

These certificates do not assert the still-unwritten complete instantiation
of the source's fused tuple family into `cableColumns = Pieces.observation`.
They establish the operation dictionary without treating that final equality
as an additional mathematical assumption.


## 2026-10-21: item 3 — final attached U/V composition

`AttachedUVCorrectness.lean` now composes the final steps in one public
endpoint, `Producer.Affine.Result.attached_UV`. It proves the common-chamber
native correspondence for all four retained source families, square output
array dimensions, and equality of both published matrix actions with the
independently defined attached peripheral-diagram actions, for every vector.
The generic `Producer.Certificate.Result.attached_UV` handles any accepted
coefficient-colour producer result.

The interpretation is the literature-forced `FramedBracket.meaning` (the
coordinate realization followed by the actual attachment inclusion).
`reconstructed_action` proves that the unreduced source action is the
attached diagram action. The composition reconstructs both slide operands,
applies the adopted framed slide, and uses the existing reduction and
serialization theorems. It does not take `hslides`, `leftSource`,
`rightSource`, reduced-column equality, or output-matrix equality as inputs.
The source already includes diagram framing; only the recorded final
surface/slope correction is applied at this stage.

Scope: this completes item 3 conditional on the upstream source-observation
bindings from items 1–2. Those bindings remain explicit theorem parameters,
together with the adopted geometric literature records. The theorem does
not claim they follow from producer acceptance alone and therefore does not
claim that the entire diagram-to-U/V formalization is finished. Its Lean
axiom audit is clean: `propext`, `Classical.choice`, and `Quot.sound`, with no
new axioms or placeholders. Receipt:
`validation/skeinuv-attached-uv-composition-2026-10-21.json`.


## 2026-10-21: trefoil stored operator on the empty skein

`Instances/TrefoilEmpty.lean` imports the exact rank-two U/V matrices and the
14 terms of stored operator revision 335 from
`aj/data/stored_A_longitude_3_1_981d64c798c7922e.json`.
`Generic.stored_A_empty` is a closed theorem over the constructed field
`Q(t)(M)`: the stored order-two operator annihilates the first basis vector.
It has no residual, denominator-nonvanishing or coefficient-shift hypotheses.
The kernel checks the U/V-to-action matrix identity, both semilinear orbit
transitions, the coefficient conversion, the nonzero leading coefficient,
and both components of the final zero residual. `stored_order` checks that
no stored term is excluded by the declared order.

`GenericPeripheralField.lean` constructs the coefficient substitution
`sigma(t)=t`, `sigma(M)=t^(-2) M` and proves generic denominator nonvanishing.
`PeripheralAnnihilation.lean` expresses the production normalization and
reflection order. Here E is the forward shift, q=t^(-4), Q=t^4 M^2, and
E Q=q Q E. For the selected record the longitude is reflected in both t and M
before division by the unreflected forward normalization.

The U/V geometry and orientation identification remain at the requested
input boundary. `Generic.empty_skein_relation` transports the proved zero
through any supplied linear realization in that geometric model. This
certificate establishes empty-skein annihilation; it does not assert
minimality or introduce an unproved colored-Jones intertwining statement.

Reproduce the data import with
`sage -python lean/gen/export_trefoil_empty.py --check`; then run Lean on
`JonesRec/SkeinUV/Instances/TrefoilEmpty.lean` from `lean/`.
Sage generates candidate data only. The proof does not trust saved validation
flags or Sage's zero test. Receipt:
`validation/skeinuv-trefoil-empty-2026-10-21.json`.


## 2026-10-21: enhancement scope and existing Reidemeister laws

For this stage the b(p,q) construction's knot identification is the trusted
input. Peripheral curves, the two slide closures and each complete basis
family are inserted before enhancement. The equivalence to establish is
between that complete marked input and its enhanced representation; it is
not an equivalence between the bare knot and a link with extra components.

The graph route starts simplifying inside `u_laurent_engine.compile_diagram`
(`simplify_uncolored` and optional `level_simplify`), before
`enhanced_certification.select_plan` performs further R3/R1/R2 descent.
Both stages belong in the source-to-enhanced binding. Evaluation-order changes
are scheduling changes and must be distinguished from diagram moves.
`structural_burden.replay_moves` checks the later recorded faces, extra factors
and resulting graphs, but is not itself a Lean theorem.

No formalization of Reidemeister topology is needed. The local native TL laws
are already proved: `TLCat.X_cup_kink`, `TLCat.X_mul_X_inv` and
`TLCat.Xab_YB`. `SkeinUV/Enhancement.lean` applies those laws inside arbitrary
linear exterior contexts and composes them using Mathlib's `ReflTransGen`.
Its invariant is the accumulated scalar times the remaining native diagram,
so the R1 factors -A^(-3) and -A^3 are retained. The family theorem applies to
every independent basis insertion. It introduces no topology axiom.

This establishes preservation for the typed native enhancement trace. The
concrete graph-to-trace binding (including the initial simplification), and
crossing-order invariance for the graph evaluator, remain separate code
correspondence work. They are not requests to reprove Reidemeister theory.
The geometric regular-isotopy interpretation is taken from the accepted
framed TL interpretation; R1 is accounted for by its explicit twist factor.


## 2026-10-21: reviewed source correspondence for enhancement

The requested source-level binding is now recorded in
`lean/ENHANCEMENT_CORRESPONDENCE.md`, with the executable AST contract
`lean/gen/check_enhancement_correspondence.py` and its immutable reviewed
source hashes. It covers the initial color-one simplification, subsequent
R3/R1/R2 passes, winding transport, and the accumulated framing factor.

`EnhancementPorts.lean` models the exact modulo-four port formulas. Its
kernel-checked finite tables cover every R1 rotation, admissible R2 parity
choice and normalized R3 face. Source and destination graphs have valid,
reciprocal, fixed-point-free adjacency and all local smoothings retain valid
external matchings. `equal_sound` and the three correspondence theorems prove
full Laurent-coefficient equality at every boundary matching. `exterior_equal`
permits the complete unchanged exterior, including each basis insertion.
The arbitrary-length winding transport theorem proves cancellation of the
internal potentials and preservation of closed-path labels.

Fourteen mutation tests check that the source audit rejects altered guards,
port maps, winding signs, lost or reversed framing factors, double-counting
the removed monogon, and top-level function rebinding. The source audit parses
code without executing the production implementation. At the requested
boundary, this is correspondence to typed, proved operations; it is not a
proof of CPython/Sage execution or of saved run/checkpoint contents. This
supersedes the previous request for an execution-level graph-to-trace export.
Crossing evaluation-order independence remains a separate scheduling result.


## 2026-10-21: adopted Lê peripheral-to-recurrence implication

`PeripheralRecurrenceLiterature.lean` records Lê §4.4 Proposition 4.3,
P ⊆ O ⊆ A_K, as a scoped literature input for a genuine geometric knot
peripheral model. Its coordinate theorem proves the whole finite operator
intertwining from the empty-vector and forward-action identifications, then
applies the existing annihilation checker and the adopted inclusion.
The sequence action uses E as forward shift and Q J(n)=q^n J(n), with the
stored finite Laurent terms; it does not evaluate arbitrary rational
functions at singular colors. A localized geometric model includes the
faithful-extension identification furnished by the adopted basis theorem.

`Instances/TrefoilJones.lean:stored_A_jones` applies this directly to revision
335 and the closed trefoil empty-skein certificate. Its remaining parameters
are the agreed geometric coordinate identification and the adopted literature
record. The gluing/peripheral-to-Jones implication is therefore an explicit
literature input, not an unfinished theorem or a per-operator obligation.
The independent Jones engine's framing calibration remains the existing
proved `JonesConvention` result.


## 2026-10-21: narrowed standing assumptions

The initial b(p,q) knot identification is trusted. The geometric meanings of
its auxiliary peripheral curves, attaching ribbon/closures and basis links
are still conclusions to prove from the common construction and accepted
topology; they are not bundled into that trust assumption.

Do not separately assume the final U/V matrices encode the correct action.
Their semantics must be derived from the operation-level correspondence,
producer correctness, and those geometric source identifications. The
source-observation parameters in `Result.attached_UV` and the `Coordinates`
record consumed by `stored_A_jones` are the precise remaining composition
interfaces. The canonical basis map already sends e_0 to the constant skein,
as now exposed by `EmptySkeinCoordinates.basisMap_empty`.

The formal producer is total with possible rejection; accepted-result
correctness is not unconditional acceptance of every geometric input by a
symbolic backend. See `lean/CERTIFIER_TRUST_BOUNDARY.md` for the corrected
scope and remaining geometric tasks. This supersedes the broad earlier
assumption that U/V, the basis, and e_0 simply have their desired meanings.


## 2026-10-21: source construction → Lê insertion/slide correspondence

`lean/gen/check_le_construction.py` now binds the reviewed constructors to
the existing typed geometric operations: the same u arc as the initial
b(p,m) diagram, its checked ribbon, period-six boundary transport, the two
complementary cuts, one reversed connector, the shared radial peripheral
collar and signed meridional helix, independent basis copies, and recorded
framing corrections. It includes the raw constructors and the shared-record
route. Full-module AST pins reject unreviewed rebinding as well as changes
to those formulas. The audit reads source; it does not execute the producer.

`LeConstructionCorrespondence.lean` adds parameter-general proofs of radial
subdivision, patch endpoints, helix size and slope arithmetic, both-puncture
enclosure and pairwise disjointness of the unperturbed basis rectangles.
It reuses `SharedGeometry`, `SlideClosure`, `SlideExterior`, `SlideBasis`,
`PolygonTransport`, and the adopted peripheral/slide topology. This is the
requested construction correspondence on admitted valid geometry, not a
new demand to prove Lê's insertion theory or to verify Python execution.
See `lean/LE_INSERTION_CORRESPONDENCE.md` for the exact source/theorem map.

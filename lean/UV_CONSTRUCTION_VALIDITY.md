# U/V construction from valid marked diagrams

Current status (2026-10-21): the complete accepted affine producer now
specializes to the native U/V column algorithm; see the final section and
`Producer.Affine.Result.native_output`. Earlier progress sections below are
historical. The reader/interpreter and peripheral-input trust boundaries
remain explicit.

Peripheral slope and framing now have a composed theorem for geometrically
certified collars, with the explicit topology inputs documented in
[PERIPHERAL_SLOPE_ASSUMPTIONS.md](PERIPHERAL_SLOPE_ASSUMPTIONS.md).
The slide-band and geometric-to-matrix connections remain separate.

This argument assumes the supplied relative diagrams represent the specified
peripheral insertions and slide pairs, with their boundary ordering, orientation
and framing data. It does not assume the computed U or V is correct. A valid
unmarked knot diagram alone does not identify the peripheral slopes. Lê's basis
and slide presentation remain the named geometric input under the agreed trust
boundary. The target here is the constructive algebra after that input.

## Construction and correctness argument

1. **Relative TL evaluation.** Resolve each finite diagram in the TL category.
   Cup, cap, crossing and reassociation maps act on fusion-tree coordinates.
   The TL matching/tensor isomorphism permits the tensor implementation to
   represent the same morphism; it is not a substitute for proving that each
   runtime local formula is the specified map. The generic label/parity and
   denominator conditions must hold throughout. Linearity then proves that
   sparse coefficient accumulation evaluates the composite diagram. Changing
   event scheduling or worker ownership changes only the order of finite sums.

2. **The common cut and fusion.** Cut at `block_loop` and evaluate both halves,
   using the reversed relative traversal for the second half. Require identical
   boundary colors. Reassociation into the same fused basis uses the TL 6j
   identities. Distinct destinations add. Gluing is bilinear, not a Hermitian
   pairing: no complex conjugation of the right coefficient is performed.
   Orthogonality kills pairs of different states. Bubble elimination gives the
   norm of a state as the product of its vertex theta factors divided by the
   corresponding edge Delta factors, with external normalization
   Delta(2b)/theta(a,a,2b). This is the shape of `run.fused_norm`; matching every
   vertex/edge in the runtime's indexed tree remains a Lean obligation.

3. **Channel weights and inserted loops.** Let L_s and R_s be the two half
   coefficients, N_s the normalized tree norm, and c(s) the channel around the
   marked block. The runtime computes

   w_c = sum_{s : c(s)=c} L_s R_s N_s,
   m_j = sum_c w_c lambda_c^j,
   lambda_c = -(A^(2c+2) + A^(-2c-2)).

   The TL meridian-loop eigenvalue theorem identifies lambda_c with the action
   of one inserted loop on that channel. Orthogonality and bilinearity imply
   m_j equals the closure with j inserted loops. The grouping by c is only a
   finite-sum regrouping. Two states with the same c must both contribute; one
   cannot overwrite the other. `Gluing.moment_is_closure` now proves this
   implication for arbitrary finite states/channels, from explicit diagonal
   pairing and loop-action identities. `Gluing.framed_moment` proves the carried
   framing scalar is applied once to the closed value.

4. **Character descent.** `descent.descend` first requires a Laurent denominator
   and the stated exponent lattice. Write z=A^2 u^2 and w=A^2 v^4. Its exponent
   adjustment e -> e-2i-2j rewrites A^e u^(2i) v^(4j) as
   A^(e-2i-2j) z^i w^j. Weyl invariance identifies coefficients under independent
   inversions z->z^-1 and w->w^-1. Each orbit becomes a product of polynomials
   in x=-(z+z^-1), y=-(w+w^-1). For n>0, the signed Chebyshev polynomial gives
   z^n+z^-n; at n=0 the orbit contributes 1, not 2. The recurrence used by the
   runtime is C_0=2, C_1=-x, C_{n+1}=-x C_n-C_{n-1}, with the separate zero
   orbit convention. Thus the resulting polynomial denotes the same moment.
   The complete exponent-lattice/Weyl dictionary proof is now in Lean; see the complete dictionary-to-character descent section below.

5. **Slide reduction.** For every degree that can be reached, use an independently
   evaluated valid slide row of that degree. Normalize its nonzero leading
   coefficient. Subtracting the input's leading coefficient times this monic
   row strictly lowers degree. Thus reduction terminates, differs from the
   original insertion only by a linear combination of slide relations, and
   has degree below the basis rank. There is no multiplication of arbitrary
   slide relations by y: this is a module quotient. These facts are proved in
   `SlideReduction`, `RowNormalization`, and `Columns`.

6. **U/V columns and framing.** The j-th column is the coefficient vector of
   the reduced polynomial for the j-th basis insertion. Lê's basis equivalence
   makes these coordinates unique. The final framing scalar may be applied to
   the vector after reduction because the coordinate map is linear; this does
   not require the quotient to be an algebra. `PeripheralColumns` and
   `FramedColumns` prove these statements, conditional on the input diagram's
   evaluated meaning. Apply the same theorem separately to the U and V slope
   diagrams, with each slope's own framing/orientation. Any `mirror_A`
   substitution must be transported before identifying the target convention.

Consequently, once steps 1–4 and the diagram/framing identifications are fully
linked to the production code, the matrices are exactly the two specified
peripheral insertion operators. This conclusion does not assert that either
matrix alone is the sequence's forward shift E. Extracting and normalizing the
semilinear E-action, with Q multiplication by q^n and EQ=qQE, is the next stage.

## Current Lean boundary

Proved: finite frontier/scheduling identities, the abstract diagonal gluing and
channel-moment calculation, scalar framing placement, terminating slide
reduction, and basis-coordinate assembly. Still required: the production local
TL/6j identities and full indexed-tree norm, loop-eigenvalue instantiation,
character descent and exact geometric framing/convention bindings. The
existing TL isomorphism is a reusable ingredient; its existence alone does not
discharge these connections. No complete U/V correctness claim is made yet.

## Scalar bridges added in the next implementation step

`CharacterDescent.lean` proves the signed Chebyshev recurrence and its
reciprocal-variable evaluation, the two-variable product, finite sums of such
orbits, and the exact exponent-lattice transport. The dictionary-to-orbit
partition of an arbitrary accepted Laurent polynomial is still required.
`IntegerRecoupling.lean` matches theta (using nonnegative integer arms), the
regular delta factorial ratio, and the runtime's per-summand normalization to
`Engine.recouple`, including the precise tetrahedron label permutation. The
loop scalar specializes to negative `Engine.casimir`. These are scalar
identities, not a proof that the arbitrary production tree has that geometric
loop action. Generic affine factorial grouping and its regular specialization
must still be tied to these integer formulas.

`Framing.lean` proves scalar combination, cancellation and inversion under
A -> A^-1. It does not infer the geometric writhe or orientation from a diagram.
The corresponding exact Sage tests cover five recoupling instances, twenty
Weyl-orbit descent instances and three malformed-input rejections.

A relevant scope difference remains: the existing `recouple_of_TL_tet` and
`recouple_tensor` endpoint theorems cover the table with three equal external
colors. Production `generic.recouple` accepts more general external labels.
The arbitrary-label tetrahedron infrastructure is reusable, but the general
local change-of-basis theorem and its iteration over the runtime's indexed tree
still need to be supplied. This is not discharged by the scalar formula match.

## General native TL tree proof now implemented

`TL/GeneralTrees.lean` removes the equal-colour restriction for the local trees.
It derives both Gram formulas and the mixed tetrahedron pairing from the actual
TL morphisms, and proves the target family spans the projected generated
space. `TL/GeneralRecoupling.lean` therefore derives local recoupling for
independent x,b,c, with target-norm regularity explicit. The equality extends
through any linear surrounding tangle and to weighted sums of source states.
`TL/FusionDerivation.lean` proves soundness of finite weighted compositions of
these moves, without a constructor that simply assumes the desired equality.

This closes the native arbitrary-colour local recoupling gap described above.
It does not yet connect every serialized production tree index or full
product-of-vertices normalization to this proof, nor remove the remaining
native-to-affine-scalar specialization and character-grouping obligations.

## Completed finite-tree induction and gluing layer

The full shape induction is now implemented. `BinaryFusionTree.eval_gram`
computes the Gram operator recursively. `FusionShape.eval_orthogonal` proves
that different admissible labellings of a fixed binary shape are orthogonal;
`FusionShape.rooted_pairing` computes the complete fixed-root Gram matrix.
`FusionShape.norm_eq_vertex_product` identifies the recursive norm with the
product of vertex factors. These are consequences of local TL identities,
not assumed whole-tree pairing data.

`tree_gluing_correct` and `fusion_and_gluing` now give weighted closure directly
for the resulting native TL trees; `tree_expansion_unique` supplies uniqueness
when their computed norms are nonzero. This closes the native finite-tree
induction obligation. Relating production tuple slices and its scalar
normalization to these definitions remains a separate implementation bridge.
Validation: 32 modules in the dedicated graph pass with no nonstandard axioms;
see `validation/general-trees-2026-10-20.json`.

## Indexed production norm bridge

`SkeinUV/ProductionTree.lean` now connects accepted natural-colour
prefix/block/terminal/suffix tuples to the explicit binary tree. Its decoder
checks lossless re-encoding, and `decode_tree_binding` proves that the tree has
exactly the input leaves and channels. The product of the four loops in
`run.fused_norm` is proved equal to the native TL tree norm after Engine scalar
specialization, including right-subtree shifts. With the root channel identified
as 2b, `runtime_normalized_norm` supplies the exact external normalization.

This improves the earlier indexed-norm boundary: the accepted natural-colour
layout is covered. General affine-label specialization of Rat, completeness of
the layout decoder, binding the actual `fuse_local` index updates to native TL
moves, and the loop-eigenvalue/geometric conventions remain separate obligations.
The finite source-pinned Sage comparison covers 57 small cases; it is not a
proof of arbitrary Python execution or a completed named-knot computation.

## Affine specialization of the norm program

`AffineRat.value_specialize` now proves the entire Counter grouping/minimum-tail
algorithm specializes to the signed factorial product, including recombination
across coefficient-pair groups. `orders_in_chamber` supplies nonnegative orders
and a finite bound in the accepted generic chamber.

`AffineNorm.Tree.normalized_generic_native` composes this with the theta/Delta
program and native tree norm: for supported affine half-arm trees, complete
program sign/balance guards, and the stated regular coefficient domain, the
normalized symbolic expression equals the normalized native TL closure. It
does not assume the claimed scalar equality or per-vertex generic sign guards.
The current coefficient domain conservatively excludes zeros of any quantum
factorial. Support/admissibility and the serialized-tree-to-half-arm witness
must still be connected to the production front end; the remaining diagram,
recoupling-sequence and geometric-loop obligations are unchanged.

## fuse_local execution correspondence

`FuseLocal.fuseLocal_correspondence` now proves the grouped production schedule
is the same finite linear transformation as source-wise stage expansion.
`parameters_global_indices` checks all callback indices, and tuple lengths and
outside keys are preserved. This discharges the grouping/indexing/scheduling
obligation independently of scalar arithmetic. The native stage instance uses
the already-proved general-colour TL move; invalid candidate channels have
zero native contribution. The separate identification of whole stage contexts
with the knot diagram and the full generic Racah-sum specialization remain
explicit obligations.

The integer stage coefficient is now linked to the actual native coefficient
by `FuseLocalScalar.nativeCoefficient_eq_engine`, using the general tetrahedral
net evaluation and the exact argument permutation. Invalid target channels
vanish on both sides. `runtime_stage_sound` combines this with the indexed
update, deriving the target-family regularity from genericity. Full affine
Racah-sum specialization and diagram-specific context construction remain
separate from these new functional and integer-stage results.

## Complete finite affine Racah specialization

`AffineRacah.value_specialize` proves that the fully assembled affine Racah
sum specializes to `Engine.recouple`, and `AffineRacahNative.value_eq_native`
connects it to the native TL coefficient. This includes the face permutation,
bound selection certificates, exact interval length, all factorials, and
both theta denominators. `AffineRacahGuards.checked_specialize` provides the
accepted runtime-wrapper theorem; invalid triangles return zero and rejected
intervals/factorials remain errors.

The theorem and Python runtime cover any finite nonnegative constant span.
The former `count <= 8` restriction is removed from Python and the checked
Lean wrapper, with a ten-term Lean example and exact 10- and 11-term runtime
comparisons. Chamber, Counter parity/balance, and
nonvanishing hypotheses remain explicit. In particular, generic parity
rejection does not establish zero at every integer specialization.

Validation adds 48 exact full sums, 246 summand checks, three guard cases, and
two explicit ten-term sums. See `validation/skeinuv-affine-racah-sage-2026-10-20.json`.
The scalar gap is closed for the stated regular accepted domain; building
all diagram-specific stage contexts and proving the remaining geometric
assembly are still separate obligations.

## Production fusion-stage contexts

The remaining-stage context obligation in the earlier sections is now
implemented by `FusionSequence`, `FusionSchedule`, `ProductionFusion`,
`DiagramFusion`, and `AffineFusion`. The native prefix and untouched suffix
supply the outer diagram pieces. The proof constructs every intervening
block vertex and local context; it does not ask for their preservation as
hypotheses. Tuple parsing, mutable indices, recursive/native expansion,
whole-group accumulation, and final split/join reassembly are connected by
`fuseLocal_diagram_sound`. Affine coefficient entries are justified by the
full Racah theorem through `affine_coefficients`.

The input native pieces must still be identified with the initial marked
diagram's compiled event frontiers. That is the separate compiler/local-event
and geometric binding obligation. Meridian-loop action, complete dictionary
character descent, framing/convention transport, and end-to-end certificate
export remain open. The new source tests compare 55 configurations and 10,517
tree contexts, including 8,410 accumulated collisions; they are execution
correspondence evidence, not a Python-interpreter theorem.

## Native Morse compilation and the remaining frontier boundary

`MorseWord` and `MorseCompiler` now construct the native prefix and exterior
from an accepted emitted event list. They support unequal cable widths,
verify ordered boundary colors on both sides of `block_loop`, and prove the
right-half reversal is native TL dagger reflection, retaining crossing
signs. The initial production singleton is the native trivalent vertex by
`CompiledFrontier.frontierValue_initial`.

All ten saved production words have kernel-checked acceptance fixtures.
Independent source checks compare 5,724 event transitions across 30 color
specializations with the runtime boundary updater. These checks establish
event decoding and reversal correspondence; they do not check the runtime's
sparse rational coefficients.

The finite `FrontierWitness` acceptance theorem requires actual equality in
an exact decidable native TL model. No such production witness has yet been
exported and checked. Universal mixed-color `serial_step` correctness and
the geometric identification of the spatial diagram with the emitted word
remain open. Consequently the previous native-frontier input assumption is
only partially discharged, and end-to-end U/V validity is not yet proved.

## Native serial coefficient layer

The local scalar gap has been reduced by `SerialRecoupling`, `SerialCrossing`,
`SerialCupCap`, `SerialBoundary`, and `SerialSparse`. They derive both
associations, the full mixed-color crossing sum, fundamental cup/cap
amplitudes, first-position branches, admissible-channel filtering, and sparse
local aggregation from native TL identities. Both crossing signs are covered.
No local tangle-preservation equality is supplied as an input certificate.

Independent exact planar-matching comparisons against `generic.serial_step`
pass for 191 sparse event applications (90 crossings, 81 cups, 20 caps).
The remaining universal connection is the tuple/slice-to-context wiring and
composition with the compiled event program. The finite comparisons include
that wiring, but the new Lean theorems establish the local blocks, not yet
one end-to-end theorem for arbitrary emitted event streams. Spatial and
marked-diagram identification also remain open.

## Whole-tuple runtime and compiled maps

`SerialTuple` and `SerialLayoutCoverage` recover prefix/local/suffix layouts
from length-correct tuples. `SerialContext` and `SerialLift` establish native
naturality through the generated prefix and suffix; `SerialReadout` identifies
these maps with `Morse.basis`. The crossing, cup, cap, nonreturning-cap, and
first-position branches now have whole-tuple sparse-row proofs, including a
terminal cap with empty output. Their width transports are explicit.

`SerialComposition.run_sound` composes these concrete row proofs through the
checked `Morse.Program`. `compiled_pieces_sound` identifies the two runtime
frontiers, their native dagger closure, and the compiler's prefix/exterior
composition from the initial singleton. No native equality is accepted as a
certificate field. The symbolic `SerialCompositionExamples` fixture exercises
the actual decoder and composed theorem.

The remaining runtime hypothesis is structural `Serial.Trace`: each state in
each intermediate frontier must match a proved `RowCase` with admissible local
channels. These traces have not yet been constructed automatically for all
accepted production diagrams. This qualification replaces the earlier blanket
statement that whole-tuple wiring and program composition were both open;
it does not discharge spatial/marked-diagram identification or the other
end-to-end U/V assumptions.

## Automatic trace discharge

The `Serial.Trace` qualification in the previous section is now eliminated
from the public correctness results. `row_case_of_valid` derives each local
case from the initial fusion-path invariant; `kernel_preserves` and
`step_preserves` preserve it through every emitted destination and sparse sum.
`trace_of_admissible` constructs the trace for any checked program.
`run_correct_of_supported` therefore starts with only the admissibility of the
initial frontier, and `production_correct` starts with only the admissible
initial trivalent vertex, in addition to the pre-existing scalar regularity
hypotheses. Intermediate support, tuple lengths, root labels, and admissibility
are proved, not assumed.

Empty boundaries are included. Closing all strands and reopening a cup exposed
a missing Python branch, now corrected in `generic.serial_step`,
`kernels.transitions`, and the Lean rows model. The canonical reopened state is
`[0]`, with unit cup weight. These results establish the native compiled-word
semantics; they do not identify the spatial input curve with that word or
remove the remaining affine/geometric certificate interfaces.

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

## Exact affine scalar export boundary — 2026-10-20

`AffineExport.checked_counter` and `checked_racah` now bind a **reported
QQ(A,u,v) fraction** to an independently reconstructed Counter or full Racah
formula. `checked_native` composes that result with native TL recoupling;
it has no premise asserting that the producer's reported coefficient is
correct. The polynomial representation is Mathlib's `AddMonoidAlgebra`.
`SparseLaurent` proves soundness of the executable finite-list operations
against that representation, including repeated exponents and cancellation.

The producer-facing tool is `gen/export_affine.py`, run under `sage -python`.
It reads Counter or six-label Racah metadata, obtains the live producer's
reported value, and emits JSON containing exact rational coefficients and an
arithmetic certificate. `--lean` converts that packet into a Lean file. Every
intermediate fraction is checked by exact polynomial cross multiplication;
`decide +kernel` uses Lean's kernel, not `native_decide`. The expected
expression is compiled from the metadata independently of the reports. For
Racah packets, the generated proof also checks the complete emitted Counter
list against `AffineRacah.programs`. Changing the input, a summand, a fraction,
or the expression can therefore invalidate the proof.

`Certificate.denominators` explicitly enumerates the finite specialization
obligations; `regular_iff_denominators` proves that checking this list supplies
all arithmetic regularity assumptions. Denominators which are identically
zero are rejected before specialization. These checks do not make poles or
small colors outside the admitted chamber valid. Native specialization still
uses the established parity, factorial, admissibility and chamber hypotheses.

`AffineExportTable` adds a strict `Option` lookup interface for these checked
reports. Missing entries return `none`. This is separate from the historical
`affineCoefficient` interface with an integer fallback; consumers of the new
certificate format must use the strict interface.

This closes the scalar report-to-formula boundary for arbitrary finite
accepted Counter/Racah certificates. **It does not yet close item 2 in full:**
the affine channel/support and sparse serial accumulation must consume these
certificates and bind their resulting dictionaries to the final production
U/V export. The existing integer-specialized serial/compiler theorem and
final assembly theorem do not by themselves establish that connection.
Spatial/marked-input identification also remains open.

`Certificate.checked_rational_function` interprets the accepted report in
Mathlib’s fraction field of the Laurent-polynomial algebra. In that formal
field, acceptance itself proves all denominator guards; no separate
nonvanishing premise is needed. Explicit pole guards enter only on
specialization. This is a universal local algebra theorem, not a claim that
a finite regression suite certifies knot production.

Practical validation is narrower than the universal soundness theorem. A
larger two-term multivariable packet exceeded the 180-second development
verification budget; the final large-packet path remains unvalidated. The
optional `--extended` export test retains that case. See
`validation/skeinuv-affine-export-limits-2026-10-20.json`. No mathematical
bound on colors or Racah-sum length was introduced.

The bounded export suite passes 15 checks, including six accepted exports and
nine corrupt/unsupported input rejections. The 180-module targeted Lean graph
passes with only standard axioms (nine modules freshly compiled, 171 unchanged
hashes checked). These counts measure local validation coverage, not knots or
completion of the remaining end-to-end theorem.


## Whole-producer model — 2026-10-20 (item 2 still open)

The `Producer*` modules now compose checked scalar consumption with both
serial halves, full fusion, collision-safe intersection, norms, moments,
framing, character descent and U/V assembly. The formal fraction field
supplies the arithmetic nonvanishing guards automatically. The normalized
replay evaluator checks sparse zero elimination instead of requiring a
claimed support trace. No maximum color, fusion depth, or moment count was
introduced.

`Producer.Native.produced_compiled` proves the resulting integer-colored
columns equal the native compiler's complete sparse calculation.
`Producer.Affine.Result.correct` proves the serialized columns of the new
source-pinned affine model equal its complete formal calculation and binds
the output arrays to the accepted assembly. These statements do not identify
an arbitrary live Python run with that model.

The requested universal runtime refinement is **not finished**: the actual
Python full-diagram export must be bound to these inputs, and the affine
channel enumeration/support must be proved compatible with the native
compiler throughout the accepted chamber. This status is separate from the
already proved local affine scalar identities, integer native compiler,
descent and algebraic assembly. Spatial/marked-knot identification remains
the separate geometric obligation.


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
`validation/skeinuv-affine-specialization-2026-10-20.json`. No new example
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

### Input projection: part 1 remains open — 2026-10-20

The current user scope is a valid input diagram to its emitted Morse word;
enhancement is deferred. `Projection`, `ProjectionSweep`, and
`ProjectionShear` prove the exact rational intersection calculation, exhaustive
eligible pair enumeration, local crossing order and depth comparisons, and the
puncture-preserving affine shear isotopy. These calculations are matched to
`skein2disk.seg_intersection` and `punctured_fusion.compile_morse`.

They do not yet prove the entire compiler. The separate per-vertex perturbation
certificate still needs an embedding-isotopy theorem, and the complete sweep
needs an invariant connecting its active list and emitted events to the whole
input polygon, including vertices and fixed endpoints. No full diagram-to-word
correctness or new U/V correctness claim is made. The validation receipt is
`lean/validation/skeinuv-projection-2026-10-20.json`.

### Checked polygon motion and loop straightening — 2026-10-21

The input is the closed 3D polygon list consumed by `compile_morse`; producing
that list from an arbitrary planar diagram and diagram enhancement are outside
the current increment. `PolygonMotion` now proves a continuous isotopy of
embeddings from the runtime's finite displacement, separation and corner
conditions, including the actual affine shear. `SegmentDistance` justifies both
the bounding-box shortcut and closest-point optimality tests. Python now checks
the closest-point witness and covers the entire swept height range of the
puncture strands, rather than only heights zero to one.

`BlockStraightening` proves the corrected exact rational point guards prevent
contact with any loop edge at every real interpolation time. The runtime now
rejects contacts on the horizontal loop edges, which the former strict-strip
check skipped. Tests include a full valid-polygon compilation that previously
accepted such a contact, and a puncture collision above the unit slab.

`ProjectionSweep.frontier_constant_on_band` supplies the geometric invariant
between events. Complete transition induction, generic-projection admission,
and polygon-list/reader binding to the live compiler still remain; there is no
new complete polygon-to-word or U/V theorem. Validation and source identities:
`lean/validation/skeinuv-polygon-2026-10-21.json`.

### Sweep invariant ingredients — 2026-10-21

The sorted-event induction is not complete. `ProjectionSweep` now derives a
crossing-free band's frontier invariance from the actual exhaustive crossing
collection (including distinct parallel lines and skipped adjacent-edge pairs),
and proves that consecutive sorted events leave an empty event interval.
`SweepLocal` proves all four local list-order updates, the cup count/prefix
identity, and the elementary birth/death support inequalities.
`SweepCrossingConvention` verifies the y-depth sign against the native unit TL
crossing. `SweepBandIsotopy` supplies straightening through embeddings with both
boundary slices and vertical punctures fixed.

These results still require geometric genericity and event-window hypotheses.
They have not been derived for every Python-accepted polygon, nor assembled
into the emitted-prefix invariant or a whole-tangle reconstruction theorem.
Local event-to-generator isotopies and the concrete compiler/reader binding
remain open. The current status of part 1 is therefore incomplete. See
`lean/validation/skeinuv-sweep-2026-10-21.json` for checked sources and axioms.

### Complete valid-diagram sweep theorem — 2026-10-21

`Projection.SweepDiagram.compileMorse_correct` now proves the whole finite
sweep for the explicit geometrically valid, sliced polygon model. Validity
contains local endpoint/incidence and nonintersection conditions, aligned
regular cuts, and the fixed-puncture boundary geometry; it contains neither a
trace nor a preservation assumption. The proof constructs every update and
its frontier, proves both endpoint states, identifies all emitted positions
and signs with an independently computed geometric word, and constructs an
accepted native fundamental Morse program.

`MorseRealization` here means a geometric Morse presentation with exact
reconstruction of the original spatial image from the original segment
pieces, over real parameters. The theorem is not an ambient-isotopy
classification of arbitrary realizations. The Python reader/event-generator
binding and its validity checks are not proved by this theorem. Plain Morse
sweeping is covered; enhancement and `block_loop` insertion remain outside
this result. See `lean/validation/skeinuv-full-sweep-2026-10-21.json`.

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
[the exact assumption and references](RELATIVE_TOPOLOGY_ASSUMPTIONS.md).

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

### Complete checked affine-to-native producer — 2026-10-21

`Producer.Affine.Result.native_output` closes the previously open affine
control/support and scalar-to-column connection for every accepted public
producer result. All four serialized column families agree, in one derived
chamber, with the complete native producer. The matrix output retains the
existing checked slide-reduction and assembly binding.

The proof derives support through every serial event, proves every required
channel enumeration complete, reconstructs the fusion layouts and in-place
index updates, and carries every source contribution through fusion and the
final diagonal pairing. All six scalar cases are specialized from their
actual checked formulas. The norm proof reconstructs its native decoded tree
and external normalization from source acceptance. The entire emitted
arithmetic circuit has supported scalar queries; checked replay preserves
native meaning through normalization and zero pruning, including skipped
factors with no certificate. Character descent then connects the serialized
rows to those same native columns.

The two-nonconstant-colour invariant comes from the two initial punctures and
constant-colour cups; it is not a cap on channel enumeration or support.
Termination is structural over finite event, stage, and channel lists. No
practical time or memory bound enters the completeness proof.

This supersedes older statements in this document that the complete affine
producer correspondence was open. The Python reader/interpreter binding,
construction of enhancement/peripheral input, and the documented topology
and basis assumptions remain separate. Audit:
`validation/skeinuv-affine-native-2026-10-21.json`.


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

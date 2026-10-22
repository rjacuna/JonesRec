# Source columns in the native TL/6j algebra

The target for this binding is the existing native TL/6j calculation, not
an arbitrary interpretation of a newly introduced abstract skein quotient.
The earlier column-binding audit demanded a stronger geometric target than
this step requires. That demand is superseded by the scope below.

## Integer-colored source binding

`NativeColumnBinding.lean` adds `Producer.Native.Input.produce`. Its
successful result retains the original instruction list, color, root,
framing, column count and checked scalar/arithmetic inputs. The compiled
pieces are recovered from that same successful compilation; independently
chosen pieces cannot replace them.

`Input.Produced.rows_native` applies the existing complete native producer
correspondence to the entire returned row family. `rows_length` proves
that every requested column exists. `row_native` identifies each actual
returned polynomial row with its native TL/6j column, using its original
compiled prefix and exterior, complete fusion, norm and encircling pairing.
No row-value equality, support trace, or example computation is an input.

`column_framing` factors out `(-A^3)^framing` from the native bilinear
pairing. `row_reference` specializes this to the runtime's
`reference-projected` framing integer. The blackboard reference is the
native evaluation with zero additional framing; it is not a new runtime
band payload.

## Affine public producer

`AffineColumnBinding.lean` uses the existing
`Producer.Affine.Result.native` theorem. `sources_native` preserves the
single common specialization chamber for left, right, U and V.
`sourceRows_length` proves exact source-column counts.
`source_entries` gives the actual row at every in-range index and its
native TL/6j value throughout that chamber. It does not substitute a
default zero when a row is missing, introduce a support cap, or generalize
from sampled color values.

## Boundary of this result

These are source-to-native bindings for the accepted Morse diagrams. The
meaning of “diagram” here is the original typed instruction stream and
its native TL/6j evaluation, as in the preceding compiler and fusion
proofs. Identification of those source diagrams with the geometric
attaching-circle construction, application of the framed-slide literature
input to those particular diagrams, and the final U/V assembly are
separate composition steps. These files do not claim that the two raw
slide polynomials are equal before passing to the handle-slide relation.

No new geometric interpretation, equality assumption, or global axiom
was added for the source-column binding.

Validation is recorded in
`validation/skeinuv-native-column-binding-2026-10-21.json`.

## Final assembly from those same source columns

`ProductionSourceAction.lean` proves `Result.output_actions`: decode either
published matrix applied to an arbitrary vector as a linear combination of
meridian powers, and the result equals the corresponding linear combination
of the original unreduced source columns, with their recorded conventions.
`Input.build_source` recovers the exact accepted assembly from those source
arrays. The degree bounds are extracted from acceptance. `source_coverage`
and `output_shape` prove all required source rows exist and both outputs have
the requested square dimensions.

This formulation needs no separately supplied insertion operator, basis
equivalence, or coefficient-transport identity. It proves equality in the
chosen target after coordinate decoding; it does not manufacture a proof
that the monomials are an independent geometric basis. Reflection is applied
directly to the source polynomial. `Options.sourceAction` shows that source
diagram framing is not applied twice: assembly only adds reflection and the
final surface/slope factor.

The stronger, unconditional `Result.output_slide_combinations` proves that
for every vector the unreduced source insertion minus the decoded output is
a finite linear combination of the actual prepared right-minus-left source
rows. The coefficients are concluded, not supplied. This uses the existing
polynomial algebra and Mathlib's finite-span theorem; no new quotient is
needed.

`NativeUVAssembly.lean` combines this with the existing public producer's
native TL/6j correspondence in `Result.native_UV_certificate`. Its only input
is a successful public result. The complete algebraic assembly therefore has
an unconditional certificate modulo its own source slide relations.
`Result.native_UV` and `Result.output_source_columns` additionally show that
imposing the upstream geometric `hslides` makes these actions equal in the
chosen target. Identifying the source geometry and justifying those slide
relations geometrically remain open; the certificate does not assume or
claim they have been settled.

Validation: `validation/skeinuv-native-assembly-2026-10-21.json`, with
dependency-source checks in the companion `-dependencies.json` receipt.

## Adopted literature and the production entry point

The general framed handle-slide theorem is an accepted literature input,
not an outstanding theorem to prove. `LiteratureInputs.FramedAttachment`
records its two interpreted classes and the Lê theorem for that attachment.
Its `exterior_slide` and `framed_exterior_slide` consequences apply uniformly
to every independent exterior/basis index.

`Producer.Affine.Result.native_UV_from_Le` consumes that accepted context
and derives the production slide relations before applying the final U/V
theorem. It takes the concrete source-to-closure identifications, not a
separate `hslides` proof. Those identifications remain application data;
they must not be confused with reproving the general literature theorem.

`LiteratureInputs` also adopts the existing precise PL/relative-topology
interfaces through four named external axioms: `planarRegularNeighborhoods`,
`jordanNesting`, `relativeTangleNormalForm`, and `relativeIsotopyExtension`.
Their applications to checked polygons, whole ribbons, and complete sweeps
are exported there without requiring callers to reprove those library facts.
These external axioms are recorded explicitly in the literature audit;
the earlier standard-axiom-only receipts for algebraic modules remain distinct.

## Geometric source construction — partial integration

`PolygonSource.PolygonSweep` constructs the sweep's segment array from the
actual closed polygon lists and the two fixed puncture strands. Its carrier
theorem covers every point of every edge, so a separately supplied segment
array cannot replace the source polygons.

`GeometricSource.MarkedSweep` inserts the fusion marker into the geometric
event stream. `cut` proves the production splitter recovers exactly that
cut; `erase_word` proves removing the marker gives the original geometric
Morse word. `source_relative` applies the adopted whole-sweep theorem.
`produced_native` then proves that all rows of an accepted source equal the
independent native TL/6j evaluation of that same marked sweep in the derived
chamber. It has no supplied row-equality or support-trace premise.

This is not yet the requested complete attachment/peripheral binding.
The geometric fusion-loop placement, the instantiation with the particular
left/right closure constructors, and the instantiation with both peripheral
constructors are still needed. In particular, no theorem in these two files
discharges `NativeUVLiterature`'s `leftSource` and `rightSource` hypotheses.
Do not report those hypotheses as closed by this source-construction work.

Validation: `validation/skeinuv-geometric-source-2026-10-21.json`.

## Uniform shared coordinate source (2026-10-21)

`SharedGeometry.Construction` retains the core polygon, planar core arc,
subdivided boundary cut, push depth, radial width and initial linking. Its
`geometry` constructs both slide paths and both peripheral polygons; they are
not four independently supplied lists. `Production.input` constructs the four
source jobs from sweeps indexed by those lists. `Construction.produced_native`
proves one specialization chamber for all four returned families. The
reference-minus-projected correction is the correction passed to these jobs.

`PolygonTransport.liftQ_cast` identifies the rational coordinate formula with
the continuous rectangular-cylinder map. `path_transport` proves the identity
on whole paths whenever their subdivision pieces lie within individual faces.
`Construction.ribbon_transport` applies the adopted neighborhood and periodic
transport theorems to this record's core and boundary.
`Geometry.exterior_coordinates` identifies both closures with the constructed
exterior for every independently placed finite basis family.
`PeripheralPolygonBinding.source_on_helix` binds every complete straight helix
segment to the continuous peripheral model, for either sign of the turns.

The Python entry point `ProductionGeometry.construct(p,m)` retains the same
construction data and checks literal coordinate identities before compilation.
The non-catalog branch of `fusion_certification.prepare` uses its
`compile_sources` and exports `source_geometry.json`. Existing catalog inputs
retain their existing validation; this change does not retrospectively certify
their geometric provenance.

**Scope still open:** these results do not yet derive `hslides`. The record's
reference integers are not yet identified with the framing of the interpreted
attachment, and the whole peripheral polygon (including the unchanged radial
edges and the seam) is not yet identified with its continuous source. The
current `FramedAttachment` literature interface stores an equality of already
interpreted local classes; it does not construct that interpretation from this
record. The results above must not be described as the complete requested
geometric-to-U/V theorem. No new axiom was introduced to hide this gap.

### Geometry-indexed attachment operands

`SharedAttachment.lean` instantiates the existing local interface with
`relativeClass relations (leftArc geometry.realCut)` and the corresponding
right arc. Its `Attachment.local` has no independently supplied left/right
values. `Attachment.close_coordinates` derives both closing-map identities
from `Geometry.exterior_coordinates`. `Attachment.polygon_slide` consequently
proves equality of the classes of the exact two polygon links, for every
independently placed finite basis family, under the adopted local literature
input for those arcs. No new global axiom or slide generator is introduced.

This closes the identity between local operands and closed polygon lists in
that interface. It does not construct the polynomial-to-attached-module map
or prove its compatibility with the native scalar evaluator. In particular,
`interpreted_slide` is explicitly a congruence result for an existing map,
not an evaluator-soundness theorem. The earlier claim that the remaining
production `hslides` was only an omitted composition overstated the existing
interfaces; see the corresponding entry in `MISTAKES.md`.

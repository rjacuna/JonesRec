# Reconstruction in the meridian quotient, then attachment

The assembly interpretation is `attachment.map.comp reconstruction.realize`.
It is not `Producer.Affine.meaning`, which returns native scalar values.

`SkeinReconstruction.lean` defines a presentation of an ambient skein module
from its diagram type and its pre-existing geometric relations. `Inclusion`
acts on diagrams and preserves those relations. `Inclusion.map` is the induced
linear map on modules; `map_class` proves its action on diagram classes.
Neither presentation is generated from computed U/V rows.

`Reconstruction.reconstruct` is a general conditional theorem using faithful
observation on its chosen source module. For production, that source must be
the meridian-identified intermediate module, not the full pre-attachment
handlebody module. Its
inputs are two scalar evaluation identities, not a skein equality.
`Reconstruction.meaning_class` then applies the attachment map.
`Reconstruction.hslides` composes these identifications with the geometric
slide equality in the target. It does not equate the two pre-attachment
polynomials or their native scalar values.

`CharacterReconstruction.lean` proves that the production character
`-(A^2*z^4 + (A^2*z^4)^(-1))` is transcendental over a coefficient field `K`
when `z` is the independent variable of `RatFunc K`. Evaluation at this
character is therefore injective on `K[X]`. Combined with a basis
identification of the meridian quotient, it constructs a faithful observation
map on that quotient. It does not separate the full handlebody module.
This is not injectivity of evaluating `K[X]` at an element already in `K`.
In particular, one must not simply use the existing full scalar field,
including its character variable, as the coefficient field in that argument.

`AttachmentAssembly.Result.actions_after_attachment` supplies the derived
`hslides` to the existing assembly theorem and obtains both serialized matrix
actions under the composite interpretation.

## What is and is not instantiated

These modules prove the general bridge. The concrete ambient skein
presentations, inclusion on their diagrams, and handlebody basis identification
remain model inputs. The concrete TL evaluation identities linking the native
producer to those diagram classes have not been instantiated. The character
injection does not alone perform that identification or justify changing the
producer's coefficient field. All these inputs are visible in the signatures;
no new axiom or quotient by computed rows is used to suppress them.

The shared-record coordinate/closure results in `SharedGeometry.lean` and
`SharedAttachment.lean` remain available for the concrete diagram operands.

## Producer instantiation and the meridian quotient

### Corrected contradiction statement

In the localized polynomial model `Full K = K[y][x']`, the first meridian
`x` is a coefficient and `diagonal x` substitutes `x' = x`. For a geometric
diagram with full coordinates `d` and returned polynomial `p`, the required
observation identity is

```
observe A p = observe A (diagonal x d).
```

Character injectivity implies `p = diagonal x d`, **not**
`sectionMap p = d`. Polynomial division then gives
`d - sectionMap p = (x' - x) * q` for some `q`. The sign of the meridian
generator is immaterial to its ideal. If this discrepancy were outside the
meridian ideal, the observations would differ, a contradiction.

The existing `CharacterReconstruction.observe_injective` first gives
`p = diagonal x d`; substituting this into
`MeridianIdentification.difference_multiple` gives the stated discrepancy.
`MeridianIdentification.reconstruct_attached` then gives
`meaning push p = push d`, using the genuine attachment map's meridian-kernel
property. Composing with the geometric closure identification supplies each
`leftSource`/`rightSource` binding. `produced_attached` already packages this
argument for producer rows. No extra full-space separation theorem is needed;
no computed rows are added to the relation space and no Python change is
required for this correction.

The geometric-to-native observation identity remains to be supplied by the
complete sweep and local TL interpretation, including the recorded framing
and reflection. These lemmas do not prove that identity. The generic
`SkeinReconstruction` interface remains valid under its explicit injectivity
hypothesis, but instantiating it on the full handlebody using equal puncture
colors would be invalid.

`ProducerReconstruction.Job.Produced.observed` now derives the polynomial
observation equation directly from the existing `Job.Produced.correct`.
`NativeReconstruction.produced_cable_observed` substitutes the existing
native TL/6j query formulas and returns the original compiled native cable
contraction. Neither theorem assumes agreement of reported coefficients.
The coefficient map into the observation field is explicit.

`CharacterReconstruction.recover` is the unique inverse on the image of the
character observation. `Job.reconstructedRows` applies it to the original
source circuit, without consulting its output rows.
`Job.Produced.canonical_reconstruction` proves that all returned polynomials
equal these independently reconstructed source values.
`reconstruction_then_attachment` composes this equality with the chosen
linear interpretation simultaneously for every returned row.

There is an important correction to the original H0 formulation. Lê §1.5
identifies the full two-punctured handlebody skein module with R[x,x',y].
Production already merges x and x' (`Term.value` uses b+bp), so its K[y]
polynomial does not reconstruct the full H0 class. Lê §5.6.4, Lemma 5.6,
places (x-x')S(H0) in the geometric attachment kernel. Therefore one first
uses the intermediate diagonal module and then its induced map to S(H).
Source: https://arxiv.org/html/math/0407521v4#S5.SS6.SSS4

`MeridianIdentification` proves this factorization by polynomial division,
and proves that the diagonal map is not injective on the full source ring.
Its `produced_attached` combines producer correctness, faithful character
reconstruction in the intermediate module, and the attachment factorization.
The full diagram coordinates and their native TL observation still refer to
the genuine geometric model. The theorem's `native_diagrams` argument and the
attachment-kernel property have not been instantiated for the shared-record
model; they are not silently asserted by the constructor.

Finally, `ProducerGerm.rational_identity_of_eventually` proves the converse
specialization result: equality on an entire cofinal integer-color chamber
implies equality of formal rational values. It uses the injective field map
into the nontrivial germ ring, not finite examples.

### Checked source-to-native reconstruction

`ProducerReconstruction.Job.Produced.canonical_reconstruction` proves that the
returned polynomial list equals canonical reconstruction of the original
source circuit's character values. The canonical values do not read the
output rows. `reconstruction_then_attachment` transports this identity through
any already defined linear interpretation. The `observed` theorem is derived
from `Job.Produced.correct` over an explicit scalar extension; the native
integer version `NativeReconstruction.produced_cable_observed` substitutes the
existing TL/6j formulas and compiled cable maps.

`MeridianIdentification.produced_attached` is the direct composition suitable
for the real geometry: it compares the source's native observations with
observations of full diagram coordinates, reconstructs their diagonal images,
and applies the genuine push map, using the geometrically established
meridian-kernel relation. The `native_diagrams` and `meridian_relation` inputs
remain visible. No instance identifying the complete shared-record geometry
with a genuine ambient skein model has been supplied in this change; therefore
this is not yet the completed knot-diagram-to-attached-U/V theorem.

## Typed TL/6j interpretation (2026-10-21)

`NativeDiagramSemantics.lean` closes the diagram/evaluation square **in the
existing native TL/6j target**. `Input.Compiled` retains the original source
instructions and the successful dependent Morse compilation. It contains no
output rows. `Input.Compiled.unique` proves that any two successful compilations
of that source give the same typed diagram.

`Input.Produced.native_diagrams` derives equality of all returned native row
values with that diagram's contraction, using `rows_native`.
`character_diagrams` transports the existing native contraction into the
independent character field. `reconstructed_tl` then proves equality of the
returned polynomial list with the source's reconstructed TL classes;
`classes_character` proves those classes recover every native value. These
results have no `native_diagrams`, per-column equality, or representability
premise. They apply to all accepted input sources. The field-injectivity and
meridian-character assumptions in the reconstruction theorem remain explicit.
`interpreted_tl` transports the resulting identity through a fixed linear map.

Here “class” means the polynomial representation of the native TL character,
in the already meridian-identified coefficient model. The earlier general
`SkeinReconstruction.Presentation` interfaces are still available for separately
chosen geometric models; this file neither defines a geometric quotient by
computed rows nor claims to instantiate arbitrary geometric presentations.

The software boundary is operation-by-operation source correspondence, not
execution of Python inside Lean. The Lean source is typechecked and its
algorithm is proved correct. Python uses dynamic types; parsing its source and
checking correspondence do not establish a static typing theorem for Python.
The associated validation receipt records exact source hashes, syntax checks,
the reviewed operation map, and the successful Lean axiom audit. No verification
of the Python parser, Sage implementation, worker scheduler, or machine runtime
is claimed by the mathematical theorem.

## Four-source and peripheral follow-through

`AffineReconstruction.lean` now applies reconstruction to the actual public
result's four source jobs and transports it through reflection. Its shared
geometry theorem retains both the exact source compilation and the common
native specialization chamber. This eliminates the former restriction to
one manually selected native input.

`PeripheralClosure.lean` and `PeripheralParametrization.lean` prove the full
closed curve/patch identity from local polygon coordinates, rather than just
interior helix edges. The parametrization covers the unchanged boundary,
both joins and the periodic seam, and the zero-turn case. The relative isotopy
uses the already adopted extension theorem. The framing theorem then combines
projection, reference-minus-projection, and final surface corrections.

These additions do not instantiate the geometric attachment interpretation.
`SkeinGluing.Closed` is a quotient of geometric links; the reconstructed source
classes are polynomials. The source-bound native reconstruction theorem does
not itself construct a map identifying these two particular representations.
The still-required instance must derive the prepared-column identities used
by `native_UV_from_Le`. No equality of computed slide rows was introduced as a
new axiom, and no quotient by those rows is asserted to be the intended
geometric module.

## Concrete basis-link realization

`GeometricRealization.lean` constructs the map previously left abstract:
`realizeFree` sends the Mathlib monomial basis of K[y] to the literal
independently placed link family `delta.family j`, and `realize` follows it
with the existing geometric quotient map. `realize_X_pow` proves the defining
basis equation; `realize_unique` proves uniqueness. No algebra structure on
the target is needed. `Geometry.Attachment.meaning` specializes this map to
the same attachment record used by `close_coordinates`.

The source identities themselves are not yet proved. `leftSource_iff` and
`rightSource_iff` identify their exact remaining content: the difference
between the free basis-link expansion and the literal closure polygon must
belong to the pre-existing geometric relation space. The native evaluator
comparison establishes the normal form on the polynomial side; it does not
by itself supply membership in an arbitrarily supplied geometric relation
space. These equivalences do not add the difference as a generator. The
geometric TL/skein interpretation must establish it using the intended local
relations. The earlier description that the *map itself* was missing is now
superseded; its required source equalities remain open.


## 2026-10-21: categorical sweep observation and equal-meridian descent

`MorseObservation.lean` now transports an entire compiled cable program under
`Match.lift`, using the existing initiality of the noncrossing-matching TL
category. The proof includes projected cable caps of arbitrary colour,
projectors, boundary casts, dagger, and closure. `Pieces.observation_eq_matching`
compares the complete root-channel observation, including every marked
meridian, the external theta normalization, and the recorded framing factor.
`Code.eval_mirror` proves the crossing-sign/A-inversion convention for complete
Morse words. `MarkedSweep.observation` retains the original geometric sweep,
its exact cut and its relative-tangle normal form alongside this comparison.
The latter uses the previously adopted `relativeTangleNormalForm` input; the
TL transport itself uses only standard Lean axioms.

`EqualMeridianObservation.lean` proves that the two equal-colour puncture
meridians act identically on the input trivalent vertex. Composing with any
exterior morphism and linear scalar closure annihilates their difference.
This is compatible with the meridian quotient; it does not claim that the
observations separate the full pre-attachment skein module.

**The requested bridge is still not complete.** In particular, the new
categorical observation is independent of the sparse producer definition.
The universal equation still needed is the equality between
`Producer.cableColumns` (the two serial dictionaries, block recoupling and
diagonal sum) and `Morse.Cable.Pieces.observation` (the composed categorical
network), at each row of every accepted source. Existing serial, fusion,
Gram-norm and encircling lemmas have not yet been assembled into that equation
for the complete cable compiler. `Cable.Program.map_native` proves naturality
of its categorical program, not correctness of `Cable.run`'s sparse dictionary.
These statements must not be conflated.

Nor does naturality construct a TL model from arbitrary
`SkeinGluing.Closed` relation data. The genuine geometric model/interpretation
must still be instantiated when applying the result to `leftSource` and
`rightSource`. No desired observation equality has been added as a field,
axiom or computed-row relation.


## 2026-10-21: adopted interpretation and the existing Jones convention

`SkeinInterpretationLiterature.lean` now types the missing general literature
inputs explicitly. `LiteratureInputs.FramedBracket` gives the handlebody
coordinate isomorphism and the equality between the same framed diagram's
TL observation and the observation of its diagonal coordinates.
`LiteratureInputs.TwoHandle` is Lê's meridian-kernel input for the actual
inclusion, uniformly on every multiple of the meridian difference.

These are scoped, user-authorized literature assumptions. Their semantic
contract fixes the genuine geometric presentation and the independent TL
observation. There is no global axiom asserting these properties for arbitrary
relation sets or arbitrary evaluators. There is no assumed equality of
producer output rows. The derived `FramedBracket.reconstruct`, `slides`, and
`produced` apply the existing reconstruction and attachment results. The
producer theorem retains a source-identification premise for its original TL
calculation; it does not add a new output-equality premise.

`JonesConvention.lean` reuses the existing
`TLCat.jonesP_eq_klJonesP_any` theorem from `TL/KLJonesIndep.lean`.
`engine_bracket` displays the exact existing normalization, and `engine_framed`
transports it through every additional integer framing. These are proved
consequences, not literature assumptions. The engine convention is the
normalized coloured Jones value with cable colour n (sequence index n+1).
The coloured twist is (-1)^n A^(n^2+2n); the fundamental U/V diagram factor
(-A^3) is a separate instance of framing bookkeeping.

The target is the valid input diagram with its recorded conventions. A
mirror or differently framed valid diagram is a legitimate different target;
matching a preferred knot name or independently chosen framing is not a new
mathematical obligation. Implementation correspondence for Python tuple
operations is a separate engineering question. The mathematical source
comparison still uses the declared operations, and the existing sparse-to-
network assembly should not be claimed proved by these literature records.


## 2026-10-21: meridian-kernel theorem discharged from Lê's presentation

The earlier `TwoHandle.meridian_kernel` field has been removed. The accepted
literature input is now `MeridianIdentification.LePresentation`, the full
attachment-presentation theorem of Lê §5.6.4--5.7: the genuine inclusion
corresponds to the quotient by the meridian ideal plus the image of the
distinguished geometric slide operation. This is independent of computed
producer rows, and only uses a linear structure on the target.

`LePresentation.kernel_eq` derives the complete kernel equality.
`LePresentation.meridian_kernel` then proves that every multiple of x'-x
vanishes. `attachment_factors`, `reconstruct_attached`, `hslides`, and
`produced_attached` all use this derived theorem. None takes a separate
`meridian_relation` hypothesis. `LiteratureInputs.TwoHandle` is an alias for
this presentation in the same coordinate/inclusion context, and the framed
bracket reconstruction and producer applications have been updated.

The full attachment presentation remains an explicit adopted literature
input. The meridian-kernel property is now a kernel-checked consequence of
it, not an additional user or algorithm proof obligation. This change does
not assert a new sparse-to-network or Python implementation correspondence.


## 2026-10-21: tuple-index safety scope

The earlier hypothetical tuple-index concern now has a dedicated uniform
proof in `TupleIndexSafety.lean`: full serial traces, every fusion-stage
prefix, both final dictionaries, exact norm-zip lengths, and identification
of the readout channel with the selected subtree root. The runtime shares
these operations through `tuple_indices.py` and rejects inputs outside their
dimension/range contract. An AST check binds the reviewed Python formulas
and backend calls, with source hashes in the validation receipt.

This proves the list/index portion of the mathematical algorithm and audits
its source correspondence. It does not change the independently recorded
scope of the categorical scalar interpretation, nor claim that CPython,
Sage, multiprocessing or the AST checker is verified by the Lean kernel.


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

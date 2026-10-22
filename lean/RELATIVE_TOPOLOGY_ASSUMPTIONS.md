# Relative topology assumption for the polygon sweep

The theorem `Projection.diagram_to_morse_relative` in
`JonesRec/SkeinUV/RelativeTopology.lean` proves the full finite sweep for every
`SweepDiagram.Valid` diagram, **assuming** `RelativeTopologyLiterature`.
That argument is an explicit theorem parameter, not a global Lean axiom or an
implicitly installed instance. Printing the theorem's axioms therefore does
not eliminate this mathematical assumption.

## Exact assumed statement

For one geometrically valid isolating event slab and its correct lower
frontier, the spatial polygon pieces in the slab are ambient isotopic to
`elementaryRepresentative`: through chords, a cup, a cap, an ordinary vertex
replaced by a chord, or the two crossing chords with their actual depths.
The isotopy fixes both cut planes, everything outside the open slab, and
both entire puncture lines `(1,1,z)` and `(5,1,z)` pointwise.

`AmbientMotion` expresses this as a jointly continuous family of
homeomorphisms of real three-space, with jointly continuous inverses, starting
at the identity and carrying the source set to the target set at time one.
This is a relative ambient-isotopy statement, not just equality of a word or
a family of embeddings. The assumed field is named
`RelativeTopologyLiterature.isolated_slab_normalization`.

## Literature and specialization

* V. G. Turaev, *Operator invariants of tangles, and R-matrices*, Math.
  USSR-Izv. 35:2 (1990), 411–444,
  [DOI](https://doi.org/10.1070/IM1990v035n02ABEH000711),
  [publisher record and text](https://www.mathnet.ru/eng/im1288).
  This is the elementary tangle decomposition reference.
* J. F. P. Hudson, *Extending Piecewise-Linear Isotopies*, Proc. London Math.
  Soc. s3-16 (1966), 651–668,
  [DOI](https://doi.org/10.1112/plms/s3-16.1.651).
  This supplies the PL isotopy-extension reference.
* C. P. Rourke and B. J. Sanderson, *Block Bundles III. Homotopy Theory*,
  Ann. of Math. 87 (1968), 431–483,
  [primary text](https://webhomes.maths.ed.ac.uk/~v1ranick/papers/rs005.pdf),
  Theorem 0.7 (printed p. 439), records extension of a locally unknotted
  isotopy of compact M to the ambient Q, crediting Hudson–Zeeman.

The field above is the **explicit relative, supported specialization** needed
here, combining local straightening with extension. It is not quoted as the
verbatim statement of one numbered theorem. In particular the fixed puncture
and fixed exterior requirements remain part of the assumption, rather than
being silently inferred from an unrestricted extension theorem. No
codimension-at-least-three concordance theorem is used for knots in 3-space.

## What the repository proves

`RelativeAmbient.lean` proves composition and gluing of these ambient motions,
including their support and fixed-set obligations. `SweepRun.relative_ambient`
then inducts through every event and glues the local representatives.
`diagram_to_morse_relative` combines that result with the proved total
geometric compiler and native Morse acceptance. The conclusion supplies an
actual placed elementary realization of the entire emitted word ambient
isotopic to the original spatial tangle, relative to its boundaries and
punctures. Neither successful compilation nor whole-tangle isotopy is an
assumed field.

## Runtime and remaining boundary

`twobridge/projection_genericity.py` checks the actual rational post-perturbation
projection, including every moving/puncture edge pair. It rejects horizontal
edges, overlaps, nonincident endpoint contacts, coincident event heights,
and crossings with equal depths. Permitted crossings are transverse isolated
double points. These checks run even when `compile_morse(certify=False)`;
that flag only disables the separate perturbation-isotopy certificate.
The fixed perturbation is not assumed to always produce a generic projection.
Failure is reported, and successful output includes its genericity certificate.

The Python reader/event-generator-to-`SweepDiagram.Valid` binding is not yet
mechanized. Runtime validation and the universal Lean theorem are separate
layers, and this result does not claim a verified Python interpreter or parser.
Constructing a spatial polygon from an arbitrary planar diagram, enhancement,
framing, and the inserted `block_loop` operation are outside this plain sweep
theorem. No generic-projection existence theorem is required to validate an
already supplied projection.

# Checked polygon → regular neighborhood

`SlideNeighborhood.checked_polygon_regular` proves that every input accepted
by `SlideAdmission.Data.check` bounds a disk that is a regular neighborhood
of that input's actual core. `Regular` means existence of a homeomorphism of
the plane carrying a fixed disk-and-arc pair onto the candidate pair. It is
not an arbitrary Boolean predicate. No slide relation is a hypothesis.

`checked_polygon_relative` also produces a motion fixing the core and the
complement of any prescribed open neighborhood containing the disk.
`checked_polygon_marked` obtains the motion fixing protected points from
their finite zero-winding and boundary-separation checks. Boundary cut marks
move with the boundary; they are not asserted to remain fixed.

## Explicit literature boundary

`SlideNeighborhood.Literature` is a parameter, not a global Lean axiom.
This development does not construct that parameter from Mathlib: its fields
are the explicitly trusted classical theorems used by the application.
It supplies these classical PL facts:

- Polygonal Jordan–Schoenflies and winding-number recognition of the
  interior. Sources: Jeff Erickson's [Simple Polygons](https://jeffe.cs.illinois.edu/teaching/comptop/2023/notes/01-simple-polygons.html)
  and [Winding Numbers](https://jeffe.cs.illinois.edu/teaching/comptop/2023/notes/02-winding-number.html).
- Existence of a thin regular neighborhood inside a prescribed disk.
- Collapse of the annulus between nested disks; collapse of a regular
  neighborhood onto its core; recognition from collapse; and relative
  uniqueness of regular neighborhoods. See J. L. Bryant,
  [Piecewise Linear Topology, §3](https://webhomes.maths.ed.ac.uk/~v1ranick/papers/pltop.pdf),
  especially Theorems 3.14, 3.16, and 3.18, and
  [M. M. Cohen, A general theory of relative regular neighborhoods](https://www.ams.org/journals/tran/1969-136-00/S0002-9947-1969-0248802-6/home.html).

The elementary-collapse relation is part of that external PL vocabulary.
Its finite reflexive/transitive closure is `Relation.ReflTransGen`;
transitivity and the disk-to-core composition are proved in Lean. This
development does not claim to formalize simplicial collapse theory itself.

The proof chooses a thin neighborhood `N`, obtains `D ↘ N ↘ core`, and
applies recognition. Core connectedness, whole-core containment, exact
segment separation, and extraction of the arithmetic checks are proved
internally. The theorem applies uniformly to all accepted finite lists.

## Production binding and scope

`slide_admission.py` implements the same finite predicate and emits the
actual rational core, boundary, and protected-point lists. `certify_ribbon`
calls it before accepting a candidate. Thus the application is to the
checked polygon constructed around `arc(p,m,'u')`, not a separately chosen
disk. The original periodic-translate checks remain in place.

This theorem concerns the planar covering-space disk. It does not by itself
formalize descent of its motion to the cylinder, or prove the framed
handle-slide relation after attachment. Those are distinct subsequent
applications; no numerical isotopy is required for them.

`SlideNeighborhoodExamples.trefoil_checked` kernel-checks the literal
admission input emitted for `(3,1)` with `decide +kernel`, and
`trefoil_regular` applies the universal theorem to it. This is a concrete
nonvacuity check, not the basis for generalization to other inputs.

## Whole-ribbon transport to the cylinder and rectangle (2026-10-21)

`CylinderBoundary.crosssection` is a proved homeomorphism from `AddCircle 6`
to the perimeter of `[0,2] × [0,1]`. It uses precisely the four affine
pieces in `le_geometry.crosssection`; continuity at the corners, inverse
parameters, injectivity, and surjectivity are proved in Lean using Mathlib.
`CylinderBoundary.transport` is its product with the identity on the
longitudinal coordinate. No literature assumption is needed for this map.

`PeriodicRibbon.check` checks edge-height bounds and all positive translates
through a finite count `N`, with `upper-lower < 6*(N+1)`. Its soundness proof
covers whole real edges, derives negative translates by symmetry, and uses
the height bound for every larger translate. The runtime now emits this
exact predicate's rational input in `periodic_ribbon_input` and rejects
failure. The pre-existing distance checks remain in place.

There is one additional explicit planar literature input:
`PeriodicRibbon.JordanNesting.nested`. Two planar closed Jordan disks with
disjoint boundaries are disjoint or one contains the other. This is the
usual nesting consequence of Jordan separation, for example the separation
statement in Erickson's Simple Polygons notes cited above. Lean then proves,
using extrema of the height coordinate on a compact disk, that a nonzero
translate cannot contain or be contained in its source. The application
does not assume that the projected disk is embedded.

`PeriodicRibbon.checked_boundary_transport` combines these steps with
`SlideNeighborhood.checked_polygon_regular`. It produces a disk containing
the *actual checked core*, and a homeomorphism of that entire disk onto its
image under the quotient followed by the rectangular cross-section. The
homeomorphism is pointwise the specified map; its image of the core is
proved to be exactly the image of the supplied core. Thus the transported
pair retains the regular-neighborhood chart. This is not a statement about
only the boundary vertices.

This closes the covering-space transport obligation. The local framed
disk-slide theorem is adopted from Lê through `LiteratureInputs.FramedAttachment`;
it is not an outstanding theorem to reprove. Identifying particular evaluated
closures with that attachment context is separate from this transport result.
No motion across the punctured boundary disk is used or asserted.

Validation: `validation/skeinuv-periodic-ribbon-2026-10-21.json` records
successful compilation and transitive axiom audits for `CylinderBoundary`,
`PeriodicRibbon`, and `PeriodicRibbonExamples`. Only `propext`,
`Classical.choice`, and `Quot.sound` appear. The literature records remain
explicit theorem parameters, not constructed Mathlib instances. The
literal `(3,1)` periodic input is kernel-checked with `decide +kernel`;
that example witnesses admission but is not the universal proof. All 43
related Python geometry/admission tests passed after the new check.

The later `LiteratureInputs` module adopts these precise PL and relative
topology interfaces through four named external axioms, rather than leaving
their supply to each application. Its dependency audit lists those axioms
explicitly. This does not change the earlier parameterized theorems or their
recorded standard-axiom-only audits.

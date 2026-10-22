# Annihilation certifier: remaining trust and proof boundaries

This supersedes the overly broad standing-assumptions report of 2026-10-21.

## Trusted inputs

* The initial b(p,q) construction identifies the intended knot and its chosen
  orientation. This does not automatically identify every auxiliary insertion.
* The explicitly adopted geometric literature: regular neighborhoods,
  relative isotopy extension, framed skein interpretation, Lê's attachment
  presentation and peripheral-to-recurrence theorem.
* The reviewed source-to-Lean correspondence and the external execution stack.
  Source contracts check the reviewed operations. They do not kernel-verify
  CPython/Sage, checkpoint execution or the provenance of an arbitrary output.
* Lean's kernel and ordinary logical foundations.

## Geometric conclusions and constructor bindings

Do not assume the insertion meanings independently of their construction.
The source-level correspondence in `LE_INSERTION_CORRESPONDENCE.md` now binds
the common constructors to the following geometric operations and their
already adopted general topology:

1. The actual radial collar and meridional patch identify the produced U/V
   polygons with the intended slopes and induced framings.
2. The checked ribbon around the specified attaching arc identifies its
   transported boundary with the attaching curve. The actual complementary
   closures, connector and support region instantiate the relative framed
   handle-slide theorem.
3. The independently placed rectangles represent the indicated powers of the
   core skein, with the prescribed framings and clearance from slide support.

Existing results already establish coordinate identities, finite geometric
check consequences, bounded basis placement, peripheral helix identities,
and relative sweep correctness. Their source-level constructor bindings are now recorded in
`gen/check_le_construction.py`; no new independent assumption of the three
conclusions is introduced.
`SharedGeometry.Construction.ribbon_transport`,
`Construction.peripheral_coordinates`, `PeripheralIdentification`,
`PeripheralTopology`, `SlideBasis`, and `SharedAttachment` are the relevant
current interfaces. In particular, `Geometry.Attachment` still contains an
adopted local slide instance and is not itself a construction of the attaching
geometry from the original knot.

## The algorithmic boundary is smaller than an assumed U/V interpretation

There must be no independent blanket assumption that the output U/V matrices
are correct. For the supported certified input domain, reuse the operation
correspondences and the formal producer to derive their native semantics,
framing factors and matrix assembly. Derive the geometric source observations
from the preceding geometric proof, then apply `Result.attached_UV`.

The concrete remaining interfaces are the source-observation parameters in
`AttachedUVCorrectness.lean` and the geometric `Coordinates` record in
`PeripheralRecurrenceLiterature.lean`. They are conclusions to construct from
the preceding results, not additional freely chosen semantic axioms.

The empty coordinate vector is fixed by the basis convention:
`EmptySkeinCoordinates.basisMap_empty` proves that the canonical map sends e_0
to `meaning 1`. The separate geometric basis identification sends the constant
skein to the empty link. One should not assume the entire coordinate map and
then separately assume the meaning of e_0.

Termination and success also have distinct formal meanings. The Lean producer
functions are total and return `Option`; accepted-result theorems establish
correctness when their checked arithmetic and supported-input conditions hold.
That is not a theorem that every arbitrary geometric diagram is accepted by
every symbolic backend. Unsupported inputs may be rejected. This distinction
must be retained when stating the domain of the certifier.

## What is already checked

The concrete trefoil arithmetic certificate proves the imported stored
operator annihilates e_0, without a zero-residual assumption. It checks the
coefficient conversion, normalized action, coefficient shifts, every orbit
step, generic denominator conditions and nonzero leading coefficient.
The scoped Lê theorem turns that into a Jones recurrence after the genuine
geometric coordinate interpretation is supplied. No new per-operator gluing
or pairing identity is required.

# Peripheral slope and evaluator framing

`PeripheralIdentification.certified_peripheral_identified` composes the
radial-collar input, the actual square-helix formulas, and explicit topology
inputs. It treats every integer slope and both signs of the turn count.
Slopes 0 and 1 give longitude and longitude plus meridian.

## What is proved

`PeripheralHelix` constructs a continuous ramp supported on the closing
patch. If the collar boundary has linking `k`, its corrected phase in
preferred coordinates is

```
k*x + (s-k)*ramp(x).
```

Subtracting `s*x` leaves a continuous real function with equal endpoint
values. It descends to the circle. The explicit ambient torus shear in
`PeripheralTorus` removes that periodic part, keeping the longitudinal
coordinate fixed. Thus the corrected section is isotopic to `(x,s*x)`;
linking number alone is not used to classify an arbitrary curve.

`PeripheralSquare.square_signed_phase` and `signedQuarter_vertices` identify
the continuous phase with each literal straight edge between the four
vertices `(1,0)`, `(0,1)`, `(-1,0)`, `(0,-1)`. Negative turns traverse those
edges in reverse. `Data.patch_segment` includes the exact height formula
`bottom + (j+u)/(4*abs(turns))*(top-bottom)`, for every segment and every
real `0 <= u <= 1`. Zero turns retain the original boundary (`Data.no_turns`).

`Data.source_eq_chart` combines the local patch equality and unchanged
exterior into equality for the entire generated curve. Its inputs do not
include a whole-curve equality or an assumed peripheral isotopy.
`Data.source_isotopy` constructs an isotopy through embedded spatial curves.
`Data.source_relative` upgrades it to a relative ambient isotopy using the
extension input described below.

The final scalar calculation is independent of the chosen projection.
For projected writhe `p` and reference writhe `w`, the three factors are

```
(-t^3)^p * (-t^3)^(w-p) * (-t^3)^(-w-s) = (-t^3)^(-s).
```

The sign agrees with `u_support.writhe`, which returns the negative of the
usual oriented crossing-sign sum. The classical surface self-linking of a
preferred `(1,s)` curve is `s`; its evaluator framing is therefore `-s`.
U has evaluator framing 0 and V has evaluator framing -1.

## Explicit inputs and assumptions

`CertifiedCollar` contains geometric conditions on the original input:
a finite polygonal core and embedded complete radial annulus with the production center, its two
boundaries, positive width, the oriented vertical closing segment, exclusion
of other radial faces from the meridional prism, and the initial signed
linking number. It contains no claim about the corrected curve. The radial
injectivity results are in `RadialCollar.lean`; the source checks are in
`peripheral_collar.py`. A Python receipt is not itself a Lean proof term.

The following classical results remain **explicit theorem arguments**:

1. `CollarNeighborhoodLiterature`: a tame embedded annulus with the stated
   isolated patch extends to a marked tubular torus chart agreeing with the
   annulus boundary and the local square-meridian coordinates. The annulus
   longitude has preferred-coordinate meridional coefficient equal to its
   signed linking number. This supplies a chart and its open normal
   neighborhood, not a slope identification of the output curve.
2. `RelativeExtensionLiterature`: an ambient isotopy on that locally flat
   torus extends to ambient space relative to a closed fixed set disjoint
   from the torus. `NormalNeighborhood` requires an **open embedding** of a
   full normal neighborhood; arbitrary wild torus embeddings are excluded.
3. `SurfaceLinkingLaw`: surface self-linking is preserved by an ambient
   torus isotopy and equals `s` on the preferred `(1,s)` curve. The invariant
   is classical signed self-linking, before conversion to evaluator sign.

These are not global Lean axioms. They remain visible in the final theorem's
type; a clean `#print axioms` does not remove them. The relative, marked
regular-neighborhood version in item 1 is an explicit specialization being
assumed here, not claimed as a verbatim statement of one published theorem.
The literature references are PL normal-neighborhood theory and the
[Hudson isotopy-extension theorem](https://doi.org/10.1112/plms/s3-16.1.651),
with the extension discussion in Rourke--Sanderson,
[Block Bundles III, Theorem 0.7](https://webhomes.maths.ed.ac.uk/~v1ranick/papers/rs005.pdf).
For surface self-linking, the classical torus-parallel calculation is `pq`,
specialized here to `p=1`; see also Banchoff's
[explicit calculation of torus-knot self-linking](https://www.math.brown.edu/tbanchof/gc/self-linking/NK.html).
Applying that calculation to a preferred tubular torus of a general knot is
part of the stated surface-linking input, rather than inferred from the
unknotted-torus example alone.

## Scope

This establishes slope and framing for the stated geometrically certified
construction under those explicit literature assumptions. It does not
construct a Lean certificate from every Python receipt, certify arbitrary
planar-to-spatial input construction, prove marked enhancement, identify the
slide band, or discharge the geometric evaluation inputs of the U/V matrix
assembly theorem. No example or computed matrix is an input to this proof.

Validation: `validation/skeinuv-peripheral-identification-2026-10-21.json`.

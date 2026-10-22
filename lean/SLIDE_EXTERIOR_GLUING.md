# Constructed exterior gluing maps

Item 2 of the slide-to-U/V connection now has explicit constructors. A
family of arbitrary linear maps `close j` is no longer required at the
`hslides_from_production_exterior` entry point.

## Geometric exterior

`SlideExterior.BasisPerturbation.family j` is a list of exactly `j`
separate polygonal components. Component `i` uses the four coordinates in
`SlideBasis.vertex i`, with independent bounded horizontal perturbations
and unchanged height. `family_get` identifies every component; the
construction does not multiply a single closed link class by a power of y.

`BasisPerturbation.ofBoundedCoefficients` uses the actual runtime tolerance
`1/(10^11*(i+1)*(i+2))` and coefficients bounded by 102. Thus the support
proof covers every such coordinate-dependent perturbation without assuming
a particular hash computation is formally verified. It also covers zero
perturbation.

`family_fixed` proves containment of every complete edge in the fixed basis
region. `family_disjoint_support` then proves disjointness from the entire
slide support for every natural-number count. `production_connector_support`
and `production_connector_disjoint_basis` cover the complete connector,
including both endpoint edges, under the existing endpoint-height guard.
`connector_cast` identifies the rational Python connector formula with its
real-coordinate version.

`productionExterior` combines that single connector with the indexed basis
family. `production_glue_left` and `production_glue_right` identify its
outputs exactly with the two lists from `SlideClosure`, followed by the
same basis components. The right closure reverses the connector.

## Linear maps and relation preservation

`SkeinGluing.glueFree` is the linear extension of that explicit operation on
diagram generators. For a chosen local skein relation family R:

- `Relative R` is the free relative-diagram module modulo the span of R;
- `Closed R` is the closed-diagram presentation imposing the images of R
  under admissible exterior insertion;
- `respects_relations` proves inclusion of the source relation submodule
  in the preimage of the target relation submodule;
- `glueMap` descends the explicit free map using Mathlib's `Submodule.mapQ`;
- `productionClose R delta j` selects the constructed production exterior.

`productionClose_left/right` prove its values on both local arc classes.
No input relation identifying the left and right slide is added by the
constructor. In particular, `closedClass_empty_ne_zero` proves that with
an empty relation family, every diagram generator stays nonzero: the
construction is not a quotient that kills all outputs by fiat.

`Closed R` is a presentation, not an assertion that an arbitrary relation
family is the skein theory of the knot complement. The chosen skein
relations and the interpretation of this closed presentation in the target
skein module belong to the semantic binding. A single such interpretation
map composes with all the constructed maps via `productionCloseTo`; no
separate gluing map or gluing equality is assumed for each j.

## Production bridge and remaining scope

`SlideRowRealization.hslides_from_production_exterior` consumes these
constructed maps. Its evaluation premises mention the literal closed
polygon lists with the independently placed basis family. It retains the
named local literature input and raw diagram-evaluation bindings from
items 1 and 3. It does not assume `hslides` or vanishing of a slide row.

This completes the exterior/map construction. It does not complete the
remaining interpretation of the chosen relation presentation or prove
raw-polynomial semantics for the concrete production diagrams. No Python
band object, numerical motion, or reader/interpreter proof was introduced.

# Peripheral collar correction

The fixed `1/1000` shrink is not a universal push-off. Its exact collision
for `knot(1997,1)` remains recorded by `PeripheralObstruction.lean`; changing
the implementation does not invalidate that counterexample.

`twobridge/peripheral_collar.py` now constructs a radial annulus with a
checked width. For source edge `[a,b]`, center `c`, and selected width `e`,
its whole face is

```
F(s,t) = (1-t) ((1-s)a+s b) + t c,  0 <= s <= 1, 0 <= t <= e.
```

The checks concern this entire two-parameter surface, not only the final
polygon and not only equal-time slices:

1. Each face has nonzero transverse normal and therefore unique coordinates.
2. At a common source vertex, the two face normals either are nonparallel or
   have negative dot product. This excludes overlapping faces and identifies
   precisely their common radial seam, including independent depths.
3. Nonadjacent source edges have squared separation greater than
   `4 (e R)^2`, where `R` bounds every source point's L1 distance to the
   center. Axis-aligned boxes, exact separating axes, and integer-grid
   closest-point KKT witnesses establish these bounds. Thus two points of
   different faces cannot meet, even at different radial depths.

When a positive separation bound is too small, `e` is halved until the
strict inequality holds. Previously accepted bounds remain valid because
the width only decreases. Actual source intersections cause an error;
they are not treated as a reason to retry indefinitely. There are finitely
many edge pairs, and each halving loop has a strictly positive fixed bound.
No floating-point tolerance or guessed maximum channel/geometry size is used.

For a general polygon, the standalone constructor can select a transverse
center from a finite rational family. The production Lê route deliberately
keeps `(3,1,1/2)`, because the existing closing-strand patch uses its specific
coordinates. A failed transversality check in that route is an explicit
unsupported geometry, not an assumed isotopy.

## Meridional adjustment

`le_geometry.peripheral_with_certificate` uses this annulus, computes the
initial linking, and checks an isolated prism around the original left
closing strand. Every other radial face is outside the prism's interior
height interval. The original diamond-helix construction is then used in
that patch, followed by a fresh exact polygon-disjointness gate and the
requested linking check. The compatibility API `peripheral_from_knot`
continues to return the same pair as before.

The returned certificate records the width, geometry hashes, local checks,
separation checks, patch isolation, and meridional turns. It explicitly does
**not** claim a Lean-checked instance or identification of the evaluation
framing. The old tested polygons for `(3,1)`, `(5,3)`, `(13,5)`, and `(27,17)`
retain their exact coordinates and their two tested slopes.

## Lean status

`JonesRec/SkeinUV/RadialCollar.lean` proves:

- injectivity of a face from its nonzero normal;
- intersection of adjacent faces only at their common radial seam;
- separation at independent depths from the uniform displacement bound;
- the vertex-to-edge L1 radius bound and the separating-axis inequality;
- `certified_strip_injective`, assembling those local and nonlocal conditions
  over an edge family into uniqueness of the underlying knot point and depth.

These theorems use only standard Lean axioms. This is not yet a parser or
kernel check of each Python receipt. The finite receipt-to-Lean instantiation,
the topological collar/peripheral identification, the precise surface versus
blackboard framing conversion, and the slide-band identification still need
their explicit connections. In particular, neither linking number alone nor
the word “collar” in a Python result discharges `hu`, `hv`, or `hslides` in the
production assembly theorem.

## Reproduction

```
python3 -m unittest discover -s twobridge -p test_peripheral_collar.py -v
python3 -m unittest discover -s twobridge -p test_peripheral_separation.py -v
python3 lean/validation/check_radial_collar.py
```

The optional large regression was removed at the user's request. It is not
part of the Lean proof or its assumptions. Small regression receipts likewise
are not imported by Lean; the general theorems use explicit mathematical
hypotheses rather than empirical test results.


## Subsequent slope and framing theorem

The certified-model slope/framing composition is now in
`PeripheralTopology.lean`. It uses an explicit marked regular-neighborhood
existence theorem, relative isotopy extension, and surface-linking law as
literature inputs. It proves the full corrected section represents `(1,s)`
and that the three source framing factors give evaluator framing `-s`.
See [the exact assumptions and scope](PERIPHERAL_SLOPE_ASSUMPTIONS.md).
Receipt-to-proof construction and slide-band identification remain separate.

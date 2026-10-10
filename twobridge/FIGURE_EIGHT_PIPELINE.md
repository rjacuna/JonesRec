# Figure-eight quantum longitude and stored operator comparison

The exact relative-skein calculation for `4_1=b(5,3)` produces a rank-three
quantum longitude matrix and a peripheral operator of order three. Its monic
normalization agrees exactly with stored Jones operator revision 336 (64
monomials). The matrix calculation takes no Jones values or fitted recurrence
as input. The comparison loads the stored operator only after the matrix and
its cyclic relation have been constructed and checked.

Run from the repository root:

```sh
sage -python twobridge/figure_eight_pipeline.py --compute
sage -python twobridge/test_figure_eight_pipeline.py
```

## Construction and exact checks

The basis is `1,y,y^2`. There are six peripheral inputs (slopes `(1,0)` and
`(1,1)`, each with three basis insertions) and eight slide inputs (two closures,
each with insertions `1,y,y^2,y^3`). The fourth slide insertion is essential:
the peripheral diagrams reach degree six. Its independently computed row is
used instead of multiplying another slide row by `y`.

The existing local KL fusion rules and shared TL connectivity frontier retain
the handlebody coordinates. Each diagram is reconstructed by finite-field
Laurent interpolation and integer CRT with independent exponent and coefficient
bounds. All fourteen reconstructed diagrams are also checked against the
independent exact-coefficient bracket evaluator. Data and checkpoints are
appended to `out/skein_longitude.sqlite` under the existing immutable contract.

After identifying the meridians, triangular slide reduction gives two slope
matrices. The calibrated surface-framing exponents are -2 and -1. Extracting
the oriented longitude gives `D`, with inverse matrix `T`; the two semilinear
inverse identities are checked exactly over `Q(t,M)`. The coefficient twist is
`sigma(M)=t^-2*M`, `sigma(t)=t`. The reduced Jones longitude is

```text
E = D / (-(t^-2*M-t^2/M)/(M-1/M)).
```

Starting with `v=(1,0,0)`, form `v_j=(E sigma)^j v`. The first three columns
are independent, and the fourth has a unique expression in them. Therefore
the first dependence defines a monic peripheral operator `Phat` of order
three. Its relation is checked exactly, with the coefficient twist at every
step. The cyclic determinant specializes at `t=-1` to

```text
(M^2-1)*(M^2+1)^3/M^4,
```

which is nonzero in `Q(M)`. The specialized operator is

```text
(L-1)*(L^2-(M^4-M^2-2-M^-2+M^-4)*L+1).
```

## Exact comparison and mathematical consequence

Stored operators use `s(k)=J(k+1)` and coefficient coordinate `x=q^k`.
The meridian convention in the matrix uses `M^2=q^N` for color `N`.
Consequently the comparison substitutes

```text
q=t^-4, stored x=q^-1*M^2,
c*q^e*x^j*E^b -> c*t^(-4*(e-j))*M^(2*j)*E^b.
```

This conversion is documented independently in `aj/pretty.py`. Revision 336
matches the extracted operator after division by its nonzero leading
coefficient. The test additionally applies the unchanged stored polynomial
directly to the four quantum orbit vectors and obtains the zero vector;
no division by the leading coefficient is needed for that identity.

The resulting proof is: the stored operator kills the empty skein; gluing
against every colored core therefore gives zero. By the standard peripheral
to Jones inclusion (Le, *The colored Jones polynomial and the A-polynomial
of knots*, Proposition 4.3), it annihilates the colored Jones sequence at all
colors. This is an exact Sage algebra certificate together with the geometric
skein interpretation, not a new Lean kernel certification of that bridge.
It does not claim Jones minimality or general equality of the peripheral
and Jones ideals.

The regression rejects the wrong index conversion, the opposite coefficient
twist, and a perturbed operator coefficient. A repeated computation adds no
mathematical bindings; attempt and completion events remain append-only.

## Immutable exports

- `aj/data/figure_eight_quantum_longitude_9b113af04bc78243.json`: full matrix,
  slide rows, cyclic basis, exact relation, and classical specialization.
- `aj/data/figure_eight_peripheral_comparison_91ebb943342d2aec.json`: stored
  revision identity, coefficient hash, leading coefficient, and exact match.
- The earlier comparison export `cbf074d749010660` is retained; it has the
  same successful match and omits the subsequently recorded leading scalar.

The computation required about 25 seconds for fresh diagram reconstruction
on this host; replay including independent brackets took about four seconds.
General high-color fusion compression is still not implemented, and these
timings do not predict the cost of the rank-fourteen `8_11` calculation.

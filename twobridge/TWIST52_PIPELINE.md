# Exact stored-operator verification for 5_2

The full rank-four quantum longitude action for `5_2` has been computed from
relative skein diagrams. Applying the unchanged stored Jones operator
(revision 342, order four, 262 monomials) directly to the empty-skein orbit
gives the exact vector `(0,0,0,0)` over `Q(t,M)`. Its monic normalization also
agrees with the first cyclic dependence of that orbit.

Run from the repository root:

```sh
sage -python twobridge/twist52_pipeline.py
sage -python twobridge/test_twist52_pipeline.py --replay
```

## Geometry, convention, and reduction

The presentation is `b(7,5)`, equivalent to `b(7,3)` since `3*5=1 mod 7`.
SnapPy identifies the constructed complement as `5_2` and simplifies its
diagram to five crossings. Exact polygon separation checks certify that the
small projection perturbations preserve the embeddings in the punctured
handlebody.

The geometric presentation has the opposite handedness from the stored
Jones convention. This is fixed independently of the recurrence by the
ordinary Jones polynomial: the geometric calculation gives

```text
-t^24+t^20-t^16+2*t^12-t^8+t^4,
```

whereas the stored convention, with `q=t^-4`, is

```text
q-q^2+2*q^3-q^4+q^5-q^6.
```

Thus the action is transported by `t -> t^-1, M -> M^-1`. Both substitutions
are needed: they mirror `q` and `q^N` together and preserve the forward
coefficient twist `sigma(M)=t^-2*M`. The raw geometric matrices and the
transported matrices are both retained in the immutable matrix export.

The basis is `1,y,y^2,y^3`. Eight peripheral diagrams (two slopes and four
basis insertions) reach degree nine. Six independently evaluated slide rows,
of degrees four through nine, reduce these columns. Each slide row uses its
own inserted basis link; no row is obtained by multiplying another by `y`.

All twenty diagram evaluations use the existing local KL fusion rules,
shared TL connectivity frontier, independently bounded Laurent interpolation,
and integer CRT. Each reconstruction agrees with the independent exact
coefficient bracket evaluator. Essential handlebody coordinates are retained
before meridian identification and quotient reduction.

## Operator check

The two peripheral slope matrices yield the oriented longitude matrix `D`
and inverse. Both semilinear inverse identities are checked over `Q(t,M)`,
before and after mirror transport. In the stored convention the reduced
forward action is `E sigma`, where

```text
E = D / (-(t^-2*M-t^2/M)/(M-1/M)).
```

With `v_0=(1,0,0,0)`, the vectors `v_(j+1)=E*sigma(v_j)` are computed through
`j=4`. The stored monomial `c*q^e*x^k*E^j` has `x=q^(N-1)` and is transported
to `c*t^(-4*(e-k))*M^(2*k)*E^j`. The exact sum of these coefficients times
the corresponding orbit vectors is zero. This check does not divide by the
stored leading coefficient or assume that the stored recurrence is valid.

The first four orbit vectors are independent. The first dependence has order
four and matches the stored operator up to its nonzero leading coefficient.
The source operator revision and coefficient hash are recorded in the
comparison export. No Jones recurrence or fitted Jones values enter the
matrix construction.

Since the stored operator kills the empty skein, gluing against every colored
core gives zero. The standard peripheral-to-Jones inclusion (Le, *The colored
Jones polynomial and the A-polynomial of knots*, Proposition 4.3) then gives
all-color Jones annihilation. This is an exact Sage certificate with the
geometric skein interpretation, not an end-to-end Lean certification.
Jones minimality is not claimed.

The tests verify the unchanged stored polynomial, full cyclic rank, both
inverse identities, and involutive mirror transport. Wrong index conversion,
opposite coefficient twist, and a changed operator coefficient are rejected.
Replay reuses immutable reconstructions in `out/skein_longitude.sqlite`.

## Saved results

- `aj/data/twist52_quantum_longitude_071db4f22c9015cb.json`: full geometric and
  transported longitude matrices, slide rows, cyclic relation and basis.
- `aj/data/twist52_peripheral_comparison_49eb9e82887c3621.json`: exact stored
  operator identity and the direct zero residual.

General high-color fusion compression remains unimplemented. This rank-four
result does not by itself supply the rank-fourteen `8_11` matrix.

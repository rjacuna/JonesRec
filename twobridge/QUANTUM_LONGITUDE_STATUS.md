# Regular quantum longitude: exact first jet and remaining full computation

Status 2026-10-09: the **14 by 14 quantum longitude matrix is computed
modulo (q-1)^2**, in `aj/data/k811_longitude_first_jet.json`. The
untruncated matrix over Q(q,M) is **not computed**.

Run:

```
sage -python twobridge/k811_longitude_first_jet.py --compute --compare-store --check
sage -python twobridge/k811_quantum_slide.py --check
sage -python twobridge/test_bracket_first_jet.py
python3 twobridge/test_graph_bracket.py
sage -python twobridge/test_quantum_longitude.py
```

The matrix is obtained from the actual slide and peripheral polygons, not
by guessing a quantum lift of a classical matrix. It uses basis
`1,y,...,y^13` and h=t+1, with q=t^-4=1+4h modulo h^2. Entries are encoded
over Q(x)[mu]/(mu^2-x*mu+1), with mu=-M and x=-(M+M^-1).

The outward boundary convention of these polygons is

    L mu=t^-2 mu L,  U=L+L^-1,  V=t^-1(mu L+mu^-1 L^-1).

It gives sigma(M)=t^-2 M, matching the forward shift in q=t^-4. The
component blackboard writhes of the two peripheral polygons are -9 and
-10; their torus surface framings are respectively 0 and -1 in the
evaluator convention. The matrix files contain both the skein action and
the reduced Jones normalization. The latter divides by

    Delta_N / Delta_(N-1) = -(t^-2 M-t^2 M^-1)/(M-M^-1).

This convention is checked exactly on the unknot for all t and M. The
first-jet longitude and its inverse satisfy the semilinear inverse identity
over the generic quadratic meridian field, not just at sample values.

The first genuine full quantum slide row is also computed:
`aj/data/k811_quantum_slide.json` contains the two closure evaluations and
their difference, of 6471 terms and leading term -t^143*y^14. Their ambient
framed-unknot brackets agree, and the specialization xprime=x,t=-1 is
exactly (y+2)*phi(x,y+x^2), including the degree-three character component.
`geometry_certificate.py` certifies that the generic projection perturbation
preserves the input embeddings away from the two removed strands.

For the first jet, mirroring sends t to t^-1, so the derivative at t=-1 is
the sum of classical B-smoothing minus A-smoothing over crossings.
`bracket_first_jet.py` computes these classical values using nonabelian
free-group words and SL2 trace identities. For k parallel basis copies,
the mixed first-order contribution is k*y^(k-1) times the one-copy
contribution. This is checked against direct two-copy diagram evaluations.
It is a first-order formula, not permission to multiply a full quantum
slide row by y^k.

At M=2 the vacuum Krylov matrix has classical rank 12 and its first-order
map from classical kernel to cokernel has rank 1. A 13 by 13 minor therefore
has nonzero first Taylor coefficient, proving generic **boundary cyclic
rank at least 13**; freeness gives the upper bound 14. The unresolved
second direction could appear at higher order, so exact generic rank 13
is not claimed. The classical cokernel lies in the trefoil longitude
summand, of eigenvalue -64 at this fiber.

Stored operator 401 annihilates the boundary vacuum **modulo (q-1)^2,
generically**, after the actual database coordinate conversion
q^e*x_store^j=q^(e-j)*Q^j. Its coefficient jets and source hash are saved
with the matrix. This does not prove all-q annihilation or minimality.

The untruncated contraction remains expensive: the simplified longitude
diagram has 529 crossings and the tested ordering has peak cut 42. A higher
slide evaluation exceeded 12 million intermediate polynomial terms. The
full computation needs a stronger diagram reduction or recoupling/compressed
contraction; no unfinished expansion is exported as a full matrix.

## Earlier classical computation and backend

Follow-up computation: `aj/k811_longitude_matrix.py` now exports both exact
classical matrices in `aj/data/k811_longitude_matrix.json`. In the CRT basis
the raw-forward matrix is `diag(1,-M^6 I_3,T_10)`. The raw stored coefficient
row b has L exponent b, as in Lean; its epsilon has factor `(L+M^6)^2`.
The previous specialization audit instead used exponent 13-b and hence
the reciprocal longitude with factor `(M^6 L+1)^2`. These are explicitly
different coordinate conventions. The new audit independently evaluates
SnapPy's meridian `Ba` and its longitude at M=2 and checks the resulting
rank-13 characteristic polynomial, after adding the abelian factor,
against the forward rank-14 matrix. This is a classical fiber check.

`le_geometry.py` constructs the b(27,17) knot and peripheral push-offs as
rational 3D polygons. The companion arc is routed through the gaps between
the attaching arc's strands. SnapPy identifies its complement as 8_11;
the peripheral linking numbers 0 and 1 are checked directly. The resulting
inputs are saved in `aj/data/k811_peripheral_diagrams.json`. Their first-order framing conversion and reduction are now computed above;
the untruncated peripheral contraction and higher slide rows remain.

The local tools are present: `skein/recoupling.py` computes exact six-j
moves, while `TL/Faithful.lean` proves the tensor/matching TL isomorphism.
`TL/NOTES.md` explicitly distinguishes this from a basis theorem for an
exterior skein module. `SixJFormula.lean` also retains its spanning inputs.
These local theorems validate local evaluation. They do not themselves
specify the knot exterior handle-slide quotient or peripheral diagrams.

## Executable backend

`quantum_longitude.py` now provides:

1. `evaluate_slide(left, right, basis)` and `evaluate_insertion(peripheral,
   basis)` evaluate layered framed diagrams using the punctured-disk TL
   matching sweep, retaining the puncture variables.
2. `SlideReducer` performs triangular *module* reduction using separately
   evaluated rows r_k = sl(a_1) star y^k, of leading degree 14+k for 8_11.
   It checks the leading coefficient is a t-monomial unit, checks
   regularity at t=-1, and refuses missing rows. It does not replace r_k
   by y^k r_0. Such replacement would assume an ideal structure not supplied
   by Lê's quantum module presentation.
3. `columns` produces the reduced action matrices U and V for the two
   peripheral slopes (1,0) and (1,1), on 1,y,...,y^13.
4. `oriented_longitude` performs the eigenvalue extension and extracts D,
   with the meridian sign convention explicitly supplied. `semilinear_apply`
   applies D sigma to coefficient vectors, where sigma(M)=t² M.

In the quantum torus convention

    Phi(a,b)=t^(-ab)(L^a mu^b+L^(-a)mu^(-b)), L mu=t² mu L,

we have

    U=L+L^-1, V=t(mu L+mu^-1 L^-1),
    D=(t^-1 V-mu^-1 U)/(mu-mu^-1).

The denominator is a generic meridian unit; t=-1 remains regular.
Here mu=sign*M and x=mu+mu^-1. The output uses this quantum-torus longitude
convention. A spin/sign change or inversion to the stored operator's
preferred longitude must be justified separately. One unoriented
longitude curve alone does not give the two oriented actions.

## Repairs and checks

The existing punctured-disk evaluator had an invalid trefoil self-test
and incorrect crossing strand-label bookkeeping. Its Markov closure
example is now an actual three-crossing diagram, through smoothing
exchanges the physical strand IDs, and cup-cap smoothing retains the
correct east endpoint order. Sweep sampling now uses exact midpoints
between events instead of a fixed numerical-sized rational displacement.

`sage -python twobridge/test_quantum_longitude.py` checks:

- the corrected matching evaluation equals the independent six-j
  evaluation of the blackboard-framed trefoil, exactly over Q(t);
- distinct slide rows are respected, poles and missing rows are rejected;
- extraction from two slope matrices works in both meridian sign
  conventions, and the coefficient action is genuinely semilinear.

The slide and slope examples in the last two tests are **synthetic tests**,
not 8_11 data. No polynomial g, generic image rank, or torsion obstruction
for 8_11 is inferred from them.

`sage -python skein/test_identities_exact.py 1 2` additionally passes the
existing exact recoupling inverse, braid, framing and Markov checks.
These finite checks do not add new all-color formal theorems.

## Remaining input to obtain the actual matrix

For the untruncated computation, the b(27,17) handlebody presentation still requires:

- full evaluations of higher slide insertions (the two closure polygons and row r_0 are now available);
- their placement relative to each basis link y^k;
- untruncated evaluation and reduction of the peripheral insertions;
- any higher-order checks of the stored recurrence beyond its verified first jet.

Lê's [math/0407521, §§5.3–5.7](https://arxiv.org/pdf/math/0407521) specifies
the rectangular presentation and slide quotient; §1.4 specifies the
boundary quantum-torus convention. Encoding those geometric objects is
still necessary. A Schubert word for the classical holonomy matrix does
not encode the crossing and framing information for these quantum skeins.
The remaining step is to contract those diagrams beyond first order and
reduce their full polynomials. The first jet above does not finish that step.

## Trefoil prototype

`trefoil_pipeline.py` now computes the full rank-two quantum longitude action
for b(3,1), using retained handlebody coordinates, certified modular/CRT
reconstruction, and an append-only resumable store. Both full semilinear
inverse identities and all eight exact diagram references pass. Details and
the limitation of its current local-fusion/connectivity backend are in
`TREFOIL_PIPELINE.md`. This does not compute the full 8_11 action.

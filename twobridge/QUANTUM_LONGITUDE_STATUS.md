# Regular quantum longitude: computation backend and remaining geometric input

Status 2026-10-09: **the 8_11 quantum action matrix has not been computed**.
The classical rank-14 matrix is not being treated as its quantum lift.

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
inputs are saved in `aj/data/k811_peripheral_diagrams.json`. These inputs
still require framing conversion and handle-slide evaluation/reduction.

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

The following data are still required in the b(27,17) handlebody presentation:

- the two closures a_1 omega_left and a_1 omega_right used for the slide;
- their placement relative to each basis link y^k;
- conversion of the compiled peripheral push-offs' boundary torus framing
  to evaluator framing, and the oriented quantum coordinate conversion.

Lê's [math/0407521, §§5.3–5.7](https://arxiv.org/pdf/math/0407521) specifies
the rectangular presentation and slide quotient; §1.4 specifies the
boundary quantum-torus convention. Encoding those geometric objects is
still necessary. A Schubert word for the classical holonomy matrix does
not encode the crossing and framing information for these quantum skeins.
The next step is to compile those diagrams, evaluate their distinct slide
and peripheral insertion rows, reduce, and verify that D(-1,M) is the
previously checked classical longitude action in the transported basis.
Until that happens, this backend is not a computation of D for 8_11.

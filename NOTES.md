# Notes

## 1. Brown–Jordan's localised quantum A-ideal versus Dimofte's Â (2026-09-15)

Both start from an ideal triangulation with n tetrahedra, build a quantum torus
with 2 + (n − 1) + n generators, impose one three-term relation per tetrahedron,
eliminate the n − 1 auxiliary generators, specialise the n "gluing" generators
to powers of q, and intersect with C_q[M^±, L^±]. The differences:

| | Dimofte (arXiv:1102.4847, §5.2) | Brown–Jordan (arXiv:2505.14836, Thm 1.6) |
|---|---|---|
| origin of the torus | quantisation of the shape-parameter phase space with the Neumann–Zagier form; generators ℓ̂, m̂², γ̂_j, ĉ_j after a symplectic change of basis | skein algebra of the surface Σ_△ (T-region torus with one G-handle per long edge) with parabolic defects; generators L, M, skeletal Y_j = ratios of long-edge skeins, thread monodromies r_i |
| tetrahedron relation | the quantum Lagrangian ẑ + ẑ′⁻¹ − 1 (annihilator of the quantum dilogarithm) | a Kauffman-type relation filling the four-punctured sphere of the tetrahedron, B_i, with q^{3/2} constants |
| gluing variables | ĉ_j are central after the basis change; ĉ_j → q^{κ_j} is a two-sided quotient, legal the moment γ̂_j is gone | the r_i q-commute with the Y_j they cross; I_thr is only a *right* ideal, and the paper's Remark 1.7 calls eliminating modulo a left plus a right ideal "an interesting complication" |
| normalisation | divide out invertible factors of the localised ring (5.24) and take a single generator (gcrd) | none: for 3₁ their (1.7) is (q^{11/2}M⁴ + L)(q^{3/2}M⁶ − L), the "purely quantum" factor being exactly Dimofte's invertible left factor before it is stripped (apoly/Dimofte.md §5.3); for 4₁ a non-principal ideal, which is the unstripped, un-gcrd'ed Plural output |
| intrinsic object | none; a recipe, triangulation-dependent, "bad" triangulations give a wrong classical A | Definition 1.4: the annihilator in C_q[M,L] of the localised internal parabolic skein module, triangulation-independent by construction (factorization homology); I_△ ⊇ I(K) is its triangulation-dependent over-approximation |
| relation to FGL's P | none | not P either: the module is the parabolic-defect skein module with the flag condition σ_B ≠ 0 imposed by localisation, so the q = 1 limit is the *non-abelian* A-ideal (their Remark 1.2), whereas P at q = 1 gives the full radical A-ideal including (L − 1) |

So, as elimination problems, they are the same problem in two coordinate systems:
at q = 1 the long-edge skeins are cross-ratios along edges, i.e. shape parameters
(their Definition 1.5), and the 3d quantum trace maps of Garoufalidis–Yu and
Panitch–Park, which Brown–Jordan cite as the closest work, are the dictionary.
What Brown–Jordan add is the intrinsic definition and the excision formula
(their (1.3)); what they lose relative to Dimofte is the centrality of the gluing
variables, which is why the order of specialisation matters and why the exporter
finds inconsistent q-powers for the same r_i from three tetrahedra on.

## 2. What the runs established

* The exporter (`bj_export.sage`) reproduces their generators, commutation
  relations and bulk relations for 3₁, 4₁, 5₂ (their §4.3) and 8₉ (8 tetrahedra).
* `torus_elim.sage` (the staged engine of apoly/dimofte on their data) gives
  their (1.7) and (1.9) in 0.1 s; their own one-shot Plural elimination needs
  4 s and 3 s. On 5₂ their code stalls; ours does stage 1 by substitution and
  stage 2 has no unit pivot: exact over Q(q^{1/2}) the Plural fallback exceeds
  10 min; over GF(2³¹−1) with q^{1/2} = 5 the linear ansatz closes at box m = 2
  (33338 × 12500, kernel 108) in 1184 s and returns three Y-free elements. So a
  single evaluation point is feasible where the exact computation is not, and a
  full reconstruction (hundreds of points) is not yet.
* On 8₉, six of seven skeletal variables fall to substitution and Euclid in
  seconds; the last stalls exactly like Dimofte's 6₁ (apoly/Dimofte.md §8.5):
  no unit pivot, ansatz kernel empty at m = 0, box m = 1 unfinished in 30 min
  exact and in 40 min over GF(p) with q^{1/2} = 5 (the m = 0 box alone has
  32465 equations in 256 unknowns). Specialising q does not rescue 8₉ with
  this engine; the certificate, not the coefficients, is what is large.

## 3. Second-stage engines on 5₂, and a bug in the thread substitution

* Plural (Singular's `eliminate`) on the stage-2 ideal alone, five generators
  (Y₁, M, L, r₁, r₂ — the threads are not yet central after stage 1), over
  GF(2³¹−1) with q^{1/2} = 5: no result in 30 min. The linear ansatz at box
  m = 2 (16–20 min per point) is the only engine that closes this stage.
* The staged driver tries several gamma orders; my thread-substitution callback
  kept its "already eliminated" state across attempts, so on the second order
  it substituted threads before their skeletal partners were gone, which is not
  legal (they do not commute). The elements from the first classical-point run
  (q^{1/2} = −1 in GF(p)) were consequently not multiples of A₅₂ in any of the
  eight symmetry variants. Fixed (state resets when a gamma is seen twice); the
  classical-point run is being repeated as the correctness test of the whole
  pipeline on three tetrahedra.

## 4. Computing the pairing ⟨∅, S_n(K)⟩: what it is, what exists, what the module adds (2026-09-15)

**Structure (Lê, math/0407521, Thm 2, Prop 6.1, Thm 3).** For a two-bridge knot b(p,m)
the exterior is X = X₁ ∪ (2-handle along ω) with X₁ a thickened two-punctured disk, so
K(X₁) = R[x, x′, y] is a commutative algebra. In K(X), x = x′ is the meridian
and y is represented by the loop around both bridges. Sliding relations, with
unit leading coefficient at y-degree (p+1)/2, give the free R[x]-module basis
1, y, …, y^{(p−1)/2}. This does not give the generic knot-complement skein
module a canonical multiplication. The filling map to
K(S³) = R sends x, y ↦ −t² − t⁻²; the meridian acts by multiplication by x; at t = −1,
g specializes to a character relation in Fricke coordinates, including the
reducible branch; it is not the parabolic Riley polynomial used in `PLAN.md`.
The coloured Jones is
J_K(n+1) = (−1)ⁿ φ((0,n)_T · ∅), the n-cable of the longitude on the boundary torus
pushed into X₁ and reduced modulo g — and that cable is *not* the algebra product
S_n(ℓ) of the longitude element, because parallel copies on ∂X are not stacked copies
in F × I. What the module buys is Lê's Proposition 6.1: the elements (0,a)_T · ∅ for
a ≤ (p+3)/2 are dependent over R(M), the dependence is the peripheral polynomial
β_K ∈ P of L-degree ≤ (p+1)/2, β_K is divisible by the recurrence polynomial α_K, and
ε(β_K) is M-essentially the peripheral polynomial B_K. Its reduced zero set
corresponds to the boundary character image; identifying B_K itself with
(L − 1)A_K requires further degree hypotheses. The peripheral dependence can
be sought using finitely many
cabled brackets, bounded by p not by n — but computing those brackets is recoupling
theory (Masbaum's 2003 twist-knot computation is exactly this), not something the
relation g alone provides.

**What exists.** `apoly/Jones Recurrence` already does the fit this suggests, and calls
it AJ-reconstruction (AHAT_FROM_A.md): the search assumes order = 1 + deg_L A_K
(with A_K excluding the abelian factor). This need not equal Lê's upper bound
(p+1)/2 for two-bridge knots; the q = 1 slice pinned to content(M)·(L − 1)·A_K with the content free,
unknown q-band fitted over F_p from a few coloured Jones windows, multi-prime CRT.
Stored `A`-recurrences: 3₁, 4₁, 5₁, 5₂, 6₁, 6₂, 6₃, 7₂, 8₁ — all two-bridge. Coloured
Jones values in the cache: those knots plus 8₅ (n ≤ 13).

**What the module establishes (corrected 2026-10-08).** Lê's Theorem 1(a)
gives the unconditional upper bound (p+1)/2 on recurrence order. It does not
assert equality with 1 + deg_L A_K for every two-bridge knot: Theorem 1(c)
explicitly adds an A-polynomial degree and irreducibility hypothesis. A
Riley degree in its representation coordinate is not an L-degree of the
boundary image. For example, T(2,7) has parabolic Riley degree 3 but a linear
nonabelian A-factor. See [Lê](https://arxiv.org/abs/math/0407521) and `PLAN.md`.
M-essential identities do not fix M-only content. For 8₅, neither the degree
of a nonreduced elimination output nor a geometric-only factor list proves
the minimum recurrence order. The historical order-6 Habiro C-recurrence
attempt described here failed validation.

**What would be new.** Either (a) generate coloured Jones values for a two-bridge knot
beyond 8₁ (Levitt's algorithm, hours) and run the existing fit with SkeinA's A, or
(b) implement the recoupling evaluation of the cabled longitude in F × I, which computes
β_K from the module with no coloured Jones input at all — the genuine "Jones recurrence
from the skein module". `twobridge/skein2disk.py` is a start on the resolver for curves
on the two-bridge sphere (sweep with winding data; trivial, x, y loops verified;
its trefoil test is not finished); it is what g and the small cables would be built on.

## 5. The skein engine for the coloured Jones polynomial (2026-09-15)

`skein/recoupling.py` computes ⟨S_n(K)⟩ inside the Kauffman bracket skein theory:
the n-cable carries the Jones–Wenzl idempotent, and instead of resolving the cabled
diagram term by term the bracket is evaluated by Temperley–Lieb recoupling
(Kauffman–Lins ch. 9): a coloured crossing in fusion channel c is the twist coefficient
λ^{ab}_c, a re-association of the fusion tree is a 6j-symbol
{a b i; c d j} = Tet·Δ_j/(θ(a,d,j)θ(b,c,j)) with the tetrahedron in Kauffman–Lins'
edge convention, a Markov closure is Σ_j Δ_j·tr on the trees of total label j, and a plat
closure is the cup/cap matrix element. No quantum-group representation appears; every
number is a network evaluation. Checks: the 6j orthogonality relation; the braid
relation and invertibility of the coloured braid action; Markov stabilisation; the kink
factor (−1)^n A^{n(n+2)}; and the coloured Jones values: with J_K(N) = (−1)^{N−1}⟨S_{N−1}(K)⟩
for the 0-framed knot (Lê's normalisation, J_unknot = [N]), J_K(N)/[N] at q = A⁻⁴ equals
Sage's `colored_jones_polynomial(N)` for 3₁ and 4₁ at N = 2, 3, 4, and for 5₂ up to the
framing monomial before the oriented plat writhe was used, exactly after
(`skein/cjones.py --validate` runs all 26 two-bridge knots through 8 crossings against
Sage at N = 2, 3; the first eight — 3₁, 4₁, 5₁, 5₂, 6₁, 6₂, 6₃, 7₁ — agree exactly, the
chiral ones up to the mirror image because SnapPy's braid words and our 4-plats pick
opposite chiralities; the rest are running, Sage's reference being the slow side).

For a 4-plat the state space collapses: with total label 0 the only free label is the
channel c of strands (1,2), so the coloured Jones of a two-bridge knot is a product of
(n+1)×(n+1) matrices (diagonal twists for σ₁, one 6j-sandwich for σ₂) applied to the cup
vector — the skein-theoretic form of the known two-bridge formulas, and exactly the
structure of Lê's module. Exact arithmetic in Q(A): 4₁ at N = 10 in 0.3 s, N = 15 in 5 s,
N = 20 in 34 s; the growth is in the size of the rational functions, and the vectorised
GF(p) evaluation with interpolation (the CRT machine) is the way past N ≈ 25.

## 6. Faster than Levitt's Mathematica code, and the coloured Jones function of 8₅ (2026-09-15)

**Timing attribution corrected 2026-11-10:** the old table below measures
Sage, not the Mathematica implementation. See the appended audit.


`skein/modjones.py` runs the same recoupling evaluation with the Kauffman variable
specialised to K points of GF(p) at once (numpy int64 vectors, p < 2³¹ so products stay
exact), interpolates J_K(N)/[N] as a Laurent polynomial in q = A⁻⁴ from 2E + 9 points with
E the q-breadth bound of Lê's Proposition 2.1 (the extra points verify the interpolant),
and lifts the coefficients by Chinese remaindering over the eight largest primes below
2³¹ until the symmetric lift is stable. For a 3-strand braid the Markov trace is a sum over
the total label j of traces of products of (d_j × d_j) matrices, d_j ≈ n/2, so the cost
is polynomial in the colour, against Levitt's walk enumeration which is exponential.

8₅ (braid −1 2 2 2 −1 2 2 2), values equal to the cache of `apoly/Jones Recurrence`
(Levitt's ColorJones.wl) for every stored N:

| N | Levitt (s) | this engine (s) | terms |
|---|---:|---:|---:|
| 7 | 32.6 | 0.6 | 163 |
| 10 | 414.8 | 2.5 | 350 |
| 12 | 1578.1 | 5.3 | 516 |
| 13 | 3062.3 | 7.3 | 612 |
| 14 | — (never computed) | 10.1 | 714 |

The run continues to N = 60 in the background, writing `out/8_5_cjones.json` (Sage's
normalisation, J_unknot = 1, variable q) after each N; `skein/compare_cache.py 8_5
out/8_5_cjones.json` re-checks the stored values. The exact Q(A) engine (`recoupling.py`)
is slower than Levitt from N ≈ 15 on because of rational-function arithmetic; the
GF(p)+CRT engine is the one to use.

## 7. The Â reconstruction: fast engine, solver port, and the size of the 8₅ problem (2026-09-15/16)

### 7.1 Engine speed-up (`skein/modjones.py`, v1 kept as `modjones_v1.py`)

Profiling the N = 28 run of 8₅ (338 s) showed two O(N⁴)-numpy-call bottlenecks: the
Kauffman–Lins 6j symbols (one tetrahedral sum per (j, c, e)) and the dictionary-based
braid propagation. Both are gone:

* **6j matrices by a three-term recurrence.** For fixed colour n and total label j the
  matrix U[c,e] = {n n c; n j e} satisfies x(e)·U[c,e] = a_c U[c+2,e] + b_c U[c,e] +
  g_c U[c−2,e] with x(e) = A^{2e+2} + A^{−2e−2} (tridiagonality of the (2,3)-Casimir —
  a colour-1 loop around strands 2,3, eigenvalue S_{1,e}/Δ_e — in the (1,2)-fusion
  basis). Tested numerically against the tet formula for all (n ≤ 6, j); the candidates
  A^{4e+4}+A^{−4e−4} and A^{e+1}+A^{−e−1} fail. The engine computes the first two rows
  and three entries per further row by the tet formula (these are one-term sums at the
  extreme labels), solves (a,b,g) per evaluation point by Cramer, propagates the row and
  verifies it against a fourth directly computed entry (fallback to the direct row on any
  mismatch; none occurred). The inverse 6j matrix is U rescaled: f2[e,c] = f1[c,e]·
  Δ_c θ(n,j,e) θ(n,n,e) / (Δ_e θ(n,n,c) θ(n,j,c)) (same tetrahedron), so σ₂ =
  U·diag(w)·Uᵀ·diag(D).
* **Batched GF(p) matrix products** (K, B, B) over the evaluation points as three float64
  BLAS matmuls on 16-bit limbs (exact for p < 2³¹, inner dimension ≤ 2¹²); runs of equal
  letters use cached powers.
* **Exact q-degree window.** J_{8₅}(N)/[N] has q-degrees exactly [−(N−1)(N−2),
  (3N+2)(N−1)] (constant second differences −2 and 6 from N = 1 on); `--qdeg` uses such a
  window instead of Lê's bound, halving the evaluation points, with the interpolation
  still verified on 8 extra points. Vectorised Newton interpolation, `--jobs` primes in
  parallel processes.

Timings (8₅, 3-strand Markov closure): N = 28: 338.6 s → 12.7 s single process; with
`--jobs 4`: N = 42 in 35 s, N = 55 in 128 s. Every value equals the v1 value.

The degrees give the Jones slopes 4·3 = 12 and 4·(−1) = −4; the Newton polygon of
(L−1)·A₈₅ has boundary edges of slope ±12 and 4 in (deg_L, deg_M), i.e. the slope
conjecture data are consistent (up to the mirror convention).

### 7.2 The A-polynomial of 8₅ and the order of Â

SkeinA's A₈₅ (deg_L 12, deg_M 106) factors as (L − M¹²)·F₁·F₂² with F₁ of (deg_L, deg_M)
= (5, 50) and F₂ = (3, 22). Culler's A₈₅ is F₁F₂ in the mirrored convention. The factor
L − M¹² was interpreted in the earlier computation as the boundary image of
the trefoil character locus under a map 8₅ → 3₁. The saved Wirtinger presentation
now has an explicit Lean-checked surjection in
`lean/JonesRec/Character/Quotients/WirtingerK85.lean`, but the group surjection
alone does not identify this particular boundary factor. The topological
input and the 8₅ peripheral eigenvalue calculation remain separate obligations. The repeated F₂ factor in an elimination output does
not alone prove nonreducedness of the character scheme: a norm can repeat a
factor because of the generic degree of the boundary map. If the reported
reduced full A has deg_L 9 (excluding the abelian factor), order 10 is the
corresponding AJ-based search target, not an established minimum recurrence
order. See `MULTIPLICITY_PLAN.md` for this correction. `out/8_5_polygon10.json` holds the
Newton polygon of (L−1)·A_red in (b, j = deg_{M²}): 157 lattice points.

### 7.3 The ported solver (`aj/rec_a.py`) on 5₂ and 6₁

* 5₂: order 4, qN-degree 13, 262 q-terms in 52 cells from our J values (N ≤ 22, fit on
  16), equal to the stored Jones Recurrence operator (`aj/compare_stored.py`).
* 6₁: order 5, fit on 24 values, held out 8: the minimal element has **qN-degree 16**,
  734 q-terms in 82 cells, classical limit (L−1)(M²−1)⁴(M²+1)⁴·A₆₁, annihilating all 27
  windows. The stored operator has qN-degree 28, 2048 terms and content
  M⁴(M²−1)⁸(M²+1)¹⁰; it is not a multiple c(q,M)·(ours) with a common c, so the stored
  6₁ operator is a non-minimal annihilator. Its content (and probably those of the stored
  6₂, 6₃, 7₂, 8₁) overestimates the minimal content.

### 7.4 Why the dense fit cannot do 8₅: the lens

`aj/support3d.py`, `aj/lens.py`, `aj/calibrate.py` on the stored operators: for each
L-power b the q-support of the cells (b, j) is bounded by a convex parabola from below
and a concave one from above (a lens closing at both ends of the j-range), half-width
≈ κ (j − j_min)(j_max − j) with κ ≈ 0.09–0.12 for the 40-wide rows of 8₁ and 6₃ and
0.16–0.29 for the short rows of the minimal 6₁ operator; chord slopes 2–5 vary with the
knot and the row. The q-Pochhammer bases (x;q)_k, (x;q⁻¹)_k in x = q^N make the support
~10× larger (`aj/basis_test.py`), so the monomial basis is the sparsest. For 8₅ (rows
40–50 wide once a content margin is added) the exact support alone is ≳ 30–60k q-terms
and a safe band 60–100k unknowns; a dense GF(p) kernel at that size needs 30–80 GB.
The tilted band of the original solver (SLOPE 4.8, W 20) would not even contain the
stored 6₃ or 8₁ operators (max deviation 31).

### 7.5 PM-Basis: the fit as a Hermite–Padé problem (`aj/pmbasis.py`)

The ansatz Σ_{(b,j)} u_{bj}(q) q^{jk} J[k+b] = 0 for windows k = 0..W−1 says that the
vector (u_c(q))_cells is a left kernel vector of the m × W polynomial matrix
F[c,k] = q^{jk} J[k+b]. A minimal approximant basis of F at order σ > deg F + deg u
(Giorgi–Jeannerod–Villard M-Basis / divide-and-conquer PM-Basis) contains the exact
kernel vectors of small degree as its lowest-degree rows — no guess about the q-support
of any cell is needed; the cost is Õ(m^{ω−1} W σ) instead of (cells × spread)³.
Implementation in numpy over NTT primes below 2³¹: vectorised radix-2 NTT along the
degree axis, polynomial-matrix products as pointwise limb-split float64 matmuls
(transforms of the right factor stored once as int32, the left factor in row chunks),
M-Basis base case with the pivot rows found by an RREF of the transposed residual (the
greedy independent rows in increasing row-degree order), residuals by middle products.
The kernel module of an m × W matrix has rank m − W, so the basis has m − W exact kernel
rows; the true operator must have smaller degree than the spurious ones and is selected
by held-out windows (random-point evaluation) and then minimised in M-degree by constant
combinations of the equal-degree rows.

5₂ (70 cells, 14 windows, σ = 1738): the row of degree 42 is Â₅₂ (262 terms, equal mod p
to the dense result, `aj/compare_modp.py`), the 55 spurious rows have degree 82; 18 s.

6₁ (174 cells = full rectangle order 5 × qN-degree ≤ 28, 36 windows, σ = 6700, 670 s): 138 exact
kernel rows; 13 of degree 59 — the minimal operator and its twelve M-shifts (qN-degree 16 in a
box of 28) — and spurious ones of degree 471–606; the minimal-M-degree combination equals the
dense result (734 terms) mod p. Degree structure: the m − W kernel rows stay small while the
W non-kernel rows absorb Σ rdeg = Wσ, i.e. reach degree ≈ σ; so the products P₂·P₁ are done
row-group-wise with cyclic convolutions of length nextpow2(rdeg_i + 1) (the aliasing of the
individual products cancels in the sum, since deg(row i) ≤ rdeg_i), the few high rows with the
right factor transformed in column chunks, and at the top level only the candidate kernel rows
(rdeg ≤ σ − deg F − 1) are formed.

## 8. Brown–Jordan's ideal in J-coordinates: the dictionary, and a bug in the elimination driver (2026-09-16)

Testing the eliminated elements on the coloured Jones data (`research/brown_jordan/jcoords.py`, `research/brown_jordan/bj_normalise.py`)
instead of trusting the classical limit:

* **The exporter is right, `torus_elim.sage` was wrong.** Redoing the trefoil elimination by hand in
  an ordered-monomial torus (`aj/ordered_torus.py`: Y·B₂ mod ⟨Y + Y₁⟩ with B₁ = q^{7}r⁻¹(Y + Y₁),
  then r → q^{5}) gives q^{−1/2}·(q^{11/2}M⁴ + L)(q^{3/2}M⁶ − L), their (1.7) exactly. The driver's
  output had the same classical limit but wrong q-powers: it converted Brown–Jordan's ordered
  monomials (order M, L, r₁…, Y₁…) to the engine's symmetric monomials with the engine's generator
  order (Y's before r's), which is off by q^{±cd} on every monomial containing both r^c and Y^d.
  Fixed (`to_ordered_bj`); the first 3₁ element is now (1.7) up to a monomial. The earlier 5₂
  elements over GF(p) (§2) came from the buggy driver and are being recomputed.
* **The dictionary** (found by the trefoil, checked on all four fixed 3₁ elements, whose residuals
  become exponential sums with order-1 annihilators of x-degree 4, 6, 8, 10): their qrt2 = τ is our
  q^{1/4}, i.e. their q is our q^{1/2} (so "q → q²" converts, as guessed); their M acts as
  q^{N/2} = τ^{2N} (M² ↔ q^N, consistent with LM = τ²ML = q^{1/2}ML for L a unit shift); their L
  acts as −τ^{−5}·(N → N+1); the function is the *unnormalised* coloured Jones J_Lê(N) = [N]·(J/[N])
  (J_unknot = [N]), annihilated only up to an inhomogeneous term: their ideal is the non-abelian one.
  Equivalently Â_BJ annihilates (−1)^N q^{−5N/4} J_Lê(N) modulo the abelian part.
* **Our own data says the same without the ideal.** `aj/inhom_fit.py` fits the minimal inhomogeneous
  recurrence Σ α_b(q^N) f(N+b) = β(q^N): for the trefoil with f = (q^N−1)/(q−1)·J/[N] it returns
  q^{−2}f(N+1) + q^{3N}f(N) = β, i.e. (q²M⁶ + L)·f, the pure factor (our normalisation: content
  (1 − M²) sits on the right: P = (q²M⁶ + L)(1 − M²) on J/[N]); the mismatch between q² here and
  Brown–Jordan's q^{3/2} is the τ^{−5} gauge. For 4₁ the order-2 non-abelian factor comes out the
  same way (x-degree 6 on the unnormalised J).
* **What J-input can and cannot buy.** It cannot shorten the trefoil (instant anyway) and it does
  not shrink the certificate of a big elimination; it gives the target operator directly (the
  inhomogeneous fit or the PM-Basis fit) and turns the elimination into a membership check with a
  known right-hand side, and it catches normalisation bugs the classical limit cannot see.

## 9. Module first, ideal second; gluing order; the 8₅ package (2026-09-16)

* **Module first.** `module_first.sage` builds the localised module A′/I′ (threads specialised in normal order,
  inverse generators adjoined with x·x⁻¹ = 1) as a G-algebra in Plural and computes a *left Gröbner basis in a
  degree ordering* (no elimination ordering), then the quantum A-ideal as the kernel of C_q[M^±, L] → A′/I′ on a
  box of monomials M^aL^b by linear algebra over GF(p) (normal forms via the GB). 3₁: 0.0 s. 4₁: 0.0 s, and the
  box kernel contains 7-term order-2 elements, i.e. the non-abelian factor itself, where the elimination ordering
  returned order-4 non-principal output. 5₂: 1.1 s for 14-term order-3 elements, against 20 min for the blind
  box ansatz and an unfinished Plural elimination. The degree ordering is the whole difference; the elimination
  ordering is what made the Gröbner route unaffordable.
* **Classical control** (`aj/classical_check.py`, commutative elimination at q^{1/4} = −1 with all thread signs and
  16 symmetry variants): 3₁ and 4₁ give A_K; **5₂ does not** — its eliminant (12 terms, coefficients ±4) is not
  A₅₂ in any variant. The exported 5₂ thread relations are mutually inconsistent (r₁ = q^{3/2} and q², and
  r₁r₂ = q^{−3/2} and q^{−1} from the two-thread entries), and the bulk relations already fail at q = 1. So the
  exporter is wrong from three tetrahedra on, as its own warning about inconsistent thread q-powers suggested;
  every 5₂ and 8₉ Brown–Jordan result in §2–3 and above is void until `bj_export.sage` is fixed against their
  §4.3. (The quantum J-coordinates test of the 4₁ module-first element also fails for every thread value
  0..16 while its classical limit is right; unresolved.)
* **Gluing order.** `module_first.sage --yorder` orders the skeletal variables in the degrevlex ring; for 8₉ the
  incidence counts of Y_j in the bulk relations are {Y1:5, Y2:3, Y3:6, Y4:5, Y5:5, Y6:6, Y7:4}, and runs with
  most-local-first (Y2,Y7,Y1,Y4,Y5,Y3,Y6), most-global-first and the default order were started; moot until the
  export is fixed, but they measure the ordering effect on the Gröbner cost.
* **8₅ on a faster machine.** The PM-Basis fit was killed at the user's request (the first attempt had been
  killed by the OS at hour five under memory pressure). `pmbasis.py` is now pure numpy (`PM_THREADS`, `PM_MEM`
  environment variables); `pkg/` and `jonesrec_8_5_pmbasis.tar.gz` hold the solver, J₈₅(1..70), the cell lists,
  `crt_pm.py` and `README_RUN.md` with the exact commands (one prime per run; CRT with Sage afterwards).

### 9.1 Backend switch for the solver (2026-09-16)

`aj/pmbasis.py` now runs its two kernels on numpy (threads over chunks; Accelerate/OpenBLAS GEMMs) or on cupy
(`PM_BACKEND=cupy`: cuBLAS batched fp64 GEMMs on 16-bit limbs, elementwise int64 NTT on the device, the folded
right-factor transforms kept resident on the GPU within `PM_GPU_MEM`, the left factor streamed in row chunks).
The numpy path exercises the identical code and reproduces 5₂ exactly; the cupy path is untested here (no CUDA).
Micro-benchmarks on this machine: batched GEMM mod p 196 GFLOPS single thread / 241 with the pool on 64 x 619²;
NTT 0.45 ns per element-stage (2048 x 29093 columns, forward+inverse); FLINT's fft_small does 0.38 ns single
thread, so a FLINT/Haskell port would gain at most ~2x overall; MLX (Apple GPU) has no fp64 and is out.
`pkg/bench_kernels.py` and the 6₁ calibration fit are in the package so a rented machine can be checked before
the 8₅ run.

### 9.2 Fused NTT kernel for the cupy backend (2026-09-16)

On the GPU the NTT butterflies of one stage are a single `RawKernel` (one read and one write per element, Barrett
reduction with `__umul64hi`, mu = floor(2^64/p)); a second tiny kernel scales the inverse. A pure-Python mirror of the
kernel's indexing and arithmetic (`barrett_stage_reference`) reproduces the elementwise transform stage by stage and
the inverse roundtrip, which is all that can be checked without CUDA. Expected effect on an A100: the NTT share falls
from ~19% to ~4% of the laptop time, ~3.5x overall per prime; the host-side parts (base case, folding, transfers,
bookkeeping, ~26%) then dominate and the card model stops mattering.

### 9.3 Fused NTT on the CPU and on the Apple GPU (2026-09-16)

The butterfly stage as one compiled pass (C via ctypes, compiled on the fly, Barrett reduction with the 128-bit
high multiply, columns split over 8 threads) runs at 0.16–0.22 ns per element-stage against 0.42–0.57 for the
numpy transform: 2.6x on the NTT, and the 6₁ fit drops from 510–573 s to 318 s (operator unchanged). The same
stage as a Metal kernel through MLX on the M5 Pro's 20-core GPU runs at 0.094 ns per element-stage (170 GB/s),
five times the C kernel, but each transform must be copied to the device and back because the exact pointwise
products stay on the AMX unit (no fp64 on Metal); the copies cancel the gain (0.20 ns end to end) and it
collapses on the widest transforms, so it is opt-in (`PM_NTT=mlx`). Local estimate for the 8₅ pilot: ~2 h.
`PM_BACKEND=mlx` keeps the whole polynomial-matrix product on the Apple GPU: transforms resident, pointwise
products as sixteen fp32 matmuls on 8-bit limbs with the inner dimension blocked at 256 (exact), recombined mod p
in int64. It is exact (polymul, polymul_rows and the 619-cell products agree with the CPU backend) but 4–7x
slower on realistic products (174 cells, degree 1500: 15.0 s vs 2.2 s; 619 cells, degree 300: 70.6 s vs 16.4 s):
the limb matmuls run far below the GPU's fp32 peak at these batched shapes and the int64 recombination passes
cost more than the CPU's three fp64 AMX matmuls. Left in as an experiment; the CPU backend with the C kernel is
the local default.

### 9.4 Memory: grouped storage, checkpoints, and the 8₅ pilot on the laptop (2026-09-16)

Two local pilot runs of 8₅ (619 cells, 52 windows, order 18070) were killed by the OS at the first half of the top
level: the approximant basis was stored dense as (degree+1) × 619 × 619, 12.5 GB at degree 4077 although only the
52 non-kernel rows are long. `GPoly` now stores the basis by row groups (each kept to its own degree; 1.4 GB at
the same point), residual products use a transform length per group, and the streamed chunks are sized by a
working-set budget (`PM_WORK`) separate from the resident-buffer cap (`PM_MEM`), which had also shrunk the chunks
to a few rows and left the products Python-bound. `--ckpt` saves the completed halves at depth 0 and 1 (keyed by
the recursion path) and reuses them on restart. The third pilot run (grouped storage, old chunking) reached the
first half of the top level in 8066 s at 7.7 GB resident, with row degrees 400–8595: the kernel rows, Â₈₅ among
them, are near degree 400, far below the ~1500 of the spurious rows.

### 9.5 Code review of the solver; regressions 5₂/5₁/6₁; the ladder's mirrored cells (2026-09-17)

A full read of `aj/pmbasis.py` found no wrong-answer bugs and seven performance-class ones, all fixed and checked
bit-for-bit against the previous version on random inputs with planted kernels (`mbasis`, `polymul`, `pmbasis`, every
branch of `polymul_rows`, `build_F` on 5₂ data):

1. The streaming branch of `polymul_rows` re-transformed the right factor once per chunk of left rows (the 9-hour
   quarter of the 8₅ pilot). Now the smaller operand is kept resident as int32 and the other is streamed once; when
   neither fits, the right factor's column loop is outermost.
2. The held-out verification re-evaluated the whole F matrix at the three random points for every candidate row.
   Hoisted: three Horner passes total.
3. `build_F` was a pure-Python triple loop (≈4·10⁸ dict iterations for 8₅); now one vectorised assignment per (window,
   order, cell).
4. The residual product used the largest group's degree for every row group. With per-group middle-product slicing
   the short rows get half the transform length, and the padded right factor (8 GB at the top level for 8₅) is never
   materialised: its transform is built in column blocks straight from F.
5. `F` and `Fpad` were both alive through the recursion, and `Fall` through the verification (≈9 GB for 8₅); freed.
6. The M-Basis base case reallocated P every step, updated the residual over all σ coefficients when only those ≥ k
   can be nonzero, and rebuilt a set per row. Preallocated, restricted, hoisted.
7. `transform_dev` imported and compiled the Metal kernels on every machine that has MLX, even in the default mode.

Also: checkpoints are now keyed by a hash of the input (a rerun with other cells, windows or prime cannot pick up
stale halves), and the three backup copies of the solver were removed (they are in the git history). The lean test
is `aj/test_pmbasis.py` (products, grouped storage, chunked mode, PM-Basis on a known kernel), plus the three knot
regressions below; `aj/stored_to_json.py` exports an operator from the Jones Recurrence cache in the integer format
that `aj/compare_modp.py` reads.

**The ladder's cells were mirrored.** `aj/ladder.py` builds the cells from the Newton polygon of (L−1)A(M, L) with a
content margin, but the solver's shift index runs opposite to the L-exponent: cell b ↔ L-exponent deg_L − b. With the
unreflected cells the operators' supports fell outside the cells for 5₁ and 6₁ (the polygon is symmetric only at its
ends), no kernel existed, and the solver correctly reported no exact row. Reflected, the ladder reproduces:

| knot | cells | windows | time | peak RSS | result |
|---|---|---|---|---|---|
| 5₂ (`4 --dmax=13 --windows=14`) | 70 | 14 | 6 s | — | 262 terms, ≡ `out/5_2_pm.json` and the integer `out/5_2_recA.json` |
| 5₁ (ladder, J ≤ 50) | 23 | 42 | 11 s | 2.1 GB | 16 terms, ≡ the cache operator |
| 6₁ (ladder, J ≤ 50) | 82 | 39 | 74 s | 6.9 GB | 734 terms, ≡ `out/6_1_pm.json` and `out/6_1_recA.json` |

(The earlier 6₁ timings of 318–670 s used 174 hand-made cells; the ladder's 82 SkeinA cells are the tighter set.)

## 10. The q-holonomic solver at points, ported onto the skein engine (2026-09-17, branch `qholo`)

The Jones Recurrence project (`~/Projects/apoly/Jones Recurrence`, journals 2026-07-02 and 07-06) had replaced ore_algebra
and every band search by one idea: a q-holonomic sequence specialised at q = g in GF(p) is a plain numerical sequence,
and its annihilating operator at g is the nullspace of a (#windows × #cells) matrix, one scalar equation per colour.
Detection of the corner (order, degree) is a rank jump at two points; extraction normalises the null vector by a monomial
corner cell, collects it at as many points as the operator's q-band is wide, interpolates each cell by a Vandermonde
solve, CRTs over primes and rationally reconstructs; the certificates are exact annihilation of every honest window over
Z, the Laurent-extension oracle for rec_C, and the AJ slice.  The production scripts were `ahat_detect.py`,
`ahat_extract.py` (numpy workers in `modp_batch.py`, primes < 2²³ because Sage's LinBox path needs them) and `qholo.py`.
Their wall was colours: the pointwise system needs about as many colours as cells, and the only source beyond Levitt was
rec_C, the Habiro-coefficient recurrence, which for 8₅ could not be pinned by the 14 available values.

`aj/qholo.py` is that pipeline on this project's data with three changes.  (i) Colours come from the skein engine
evaluated at points: `skein/modjones.py: jones_at_points` runs the closure at Kauffman points a with q = a⁻⁴ and never
interpolates, so J₈₅(N) for N ≤ 120 at 64 points costs 222 s (cost per colour grows like N³–N⁴, per chunk it is
overhead-bound: 2 points 13 s, 64 points 22 s at N ≤ 60).  rec_C is then detected and extracted from pointwise C(k),
and rec_C at a point extends C, hence J, to any colour in scalar arithmetic — that is what feeds the Â nullspace.
(ii) 31-bit primes with int64 elimination (products < 2⁶², reduced after every rank-one update), which halves the primes
the CRT needs; `batched_nullspace` eliminates a block of points at once with a shared pivot profile (points are generic;
deviants are dropped).  (iii) The cells for Â are SkeinA's polygon cells with the content margin and the Jones-test
orientation (§9.5), not the full (order+1)(qdeg+1) box; translate slack (margin above the true content degree) shows up
as a kernel of dimension 1 + slack and is removed by peeling the top j-layers of the cells — the pointwise form of the
minimal-M-degree choice in `pmbasis.py`.  Everything is parallel over (prime, point-chunk) with a fork pool.

Results (this laptop, 3 primes, 6–8 processes; every operator annihilates all honest windows exactly over Z):

| knot | honest J | rec_C (order, qk-deg, monomials) | Â (order, qN-deg, monomials) | time | reference |
|---|---|---|---|---|---|
| 5₂ | 94 | (2, 3, 7) | (4, 13, 262) | 7 s + 3 s | = cache operator |
| 6₁ | 50 | (2, 2, 7) | (5, 16, 734) | 2 s + 1 s | = PM-Basis result (74 s); cache's (5, 28) is non-minimal |
| 6₂ | 60 | (5, 6, 41) | (6, 31, 3076) | 2 s + 5 s | = cache operator; PM-Basis took 658 s |
| 7₂ | 40 | (3, 5, 24) | (6, 21, 1774) | 2 s + 2 s | cache's (6, 37, 4910) is non-minimal |
| 8₁ | 40 | (3, 4, 24) | (7, 24, 3502) | 2 s + 4 s | cache's (7, 43, 10246) is non-minimal |

Where the PM-Basis solver (§7–9) extracts its equations from the q-dependence of few colours (48 windows × ~10⁴
q-powers for 6₂) and pays m^ω·σ polynomial-matrix algebra, the pointwise solver pays one small nullspace per point and
gets its equations from colours, which rec_C makes free.  The ladder now has `--solver qholo`.

### 10.1 The MLX fork and the engine at points (2026-09-17, branch `mlx`)

Measured on the batched modular GEMM alone (180 points, B×B matrices), the Metal path with 8-bit limbs in fp32, int32
group sums and one compiled int64 recombination is exact and 3–4× faster than the CPU (B=150: 16 ms against 54 ms
single-thread, 43 ms with 8 threads).  Inside the engine that gain is invisible below B≈100: the per-call GPU
synchronisation costs more than the small products save (4₁ as a 3-braid, N ≤ 40, 180 points: 6.5 s CPU, 9.9 s MLX;
6₃ end to end 26 s CPU, 30 s MLX).  The fork is therefore opt-in (`MJ_BACKEND=mlx`) for the large-B regime.

Profiling with small cases (N ≤ 40, 180 points) showed the real fixed cost of the Markov route to be the 6j
construction's scalar-vector arithmetic: per table row two modular inversions by exponentiation, a 3×3 Cramer solve
and four tetrahedral sums.  Since the reference entries live in the three lowest columns, where the sums have at most
three terms, the construction was rewritten: tetrahedra batched over all tables of a colour (`tet_batch`,
`sixj_tables_batch`), Cramer vectorised over rows, all inversions of a colour in one Montgomery batch, only the row
recurrence sequential — bit-identical to the row-by-row version on every case, no fallbacks.  The engine's 6j share
fell from 0.43 s to 0.04 s on the 4₁ profile; what remains is products (30%), tetrahedra (17%) and the row loops.

Frontier through the pointwise solver (plat colours from the engine, 300 per knot, seconds each): 7₁ Â (2, 10, 16
monomials); 7₃ rec_C (10, 16, 803 monomials, band ±216, 400 s) and Â (7, 52, 9336 monomials, 27 s), both new.

### 10.2 The store, the catalogue, and the frontier (2026-09-17)

Everything now lives in one HDF5 file, `out/jonesrec.h5` (`aj/jdb.py`): per knot the presentation, the honest values
(lossless strings), the engine values at points per prime as a colours × points int64 matrix padded with −1 where a
point's colours are not yet computed (so points with different colour counts coexist, nothing is dropped or recomputed:
cached points are extended colour by colour, new points appended), and the operators with their certificates.  HDF5
because the bulk is dense integer matrices growing along both axes.  `aj/jdb_migrate.py` imported the JSON/npz data;
`aj/knottable.py` builds the catalogue of the 84 Rolfsen knots to 9 crossings from KnotInfo: 50 two-bridge (plat
route), 9 with braid index 3 (Markov route: 8₅, 8₁₀, 8₁₆–8₂₁, 9₁₆), 25 with bridge index 3 and braid index ≥ 4, which
the engine has no fast route for yet.  `aj/precompute_all.py` runs one knot at a time, skipping knots with a certified
rec_C, honest values first, then 180 points × 400 colours per prime into the store.

`aj/pipeline.py SPEC` is the per-knot entry point (2026-09-22): it reads a knot in any notation SnapPy accepts — KnotInfo's
names (Rolfsen's table through 10 crossings, `11a_1` above), Hoste–Thistlethwaite names (`K11a1`), SnapPy census
manifolds that are knot exteriors (`m004`), torus knots (`T(3,4)`), two-bridge fractions (`b(25,9)`), DT codes in either
spelling, PD codes, braid words — identifies the diagram against KnotInfo (prime knots through 13 crossings) to fix the
canonical name the store files it under and to report chirality, picks the engine's presentation (recorded one, else
the 4-plat, else a 3-strand braid, else spherogram's bridge position of the given diagram), and runs the stages
honest → points → recC → ahat → aj, each as its own process logging to `out/pipeline/`, each skipped when the store
already holds its result.  A knot outside SkeinA's tables is handed to SkeinA as its own diagram (`knotcells.apoly`
writes a one-line `data/pd.txt` in a scratch directory), so the A-polynomial and the Jones-orientation test see the
same diagram the J values came from.  `aj/test_pipeline.py` pins the resolver: eleven notations of 8₈ land on one name.

Two extraction failures taught two rules.  7₄'s rec_C ran an unbounded band widening (12 737 points on one prime)
because the chosen reference cell was not a monomial: the extraction now cycles through corner candidates with a cap on
the band.  7₄'s Â then failed with every candidate: none of its cells is a monomial, so the ratios are rational
functions; the extraction reconstructs their common denominator (rational reconstruction on witness cells, verified on
held-out points; here degree 9), multiplies it out and interpolates — the same step ahat_extract used for 6₃'s
two-dimensional slice.  Results: rec_C(7₄) (3, 9, 76 monomials); Â(7₄) (6, 25, 3364 monomials), exact on all honest
windows.

## 11. Conditional minimality tests and the stored 8₁₁ operator

**Mathematical correction (2026-10-08).** The former unconditional minimality
claims in this section are withdrawn. Finite exact residual windows and the
operator store's `valid` flag do not prove that a candidate annihilates the
independently defined Jones sequence at every index. The results below concern
factor exclusions, conditional on that missing annihilation theorem and the
stated specialization hypotheses. `aj/certify_minimal.py` now reports this
scope explicitly; it cannot set `certified_minimal` to true.

Over the Ore field, the annihilator ideal of a nonzero sequence germ is a
principal left ideal. If a candidate Â actually annihilates that germ, then
Â = Y·A_min. Excluding right factors of order m that kill the germ therefore
excludes **minimal order m**. It does not assert that no order-m annihilator
exists: a smaller minimal annihilator has left multiples of larger orders.
This distinction corrects the former order-(r−1) statements.

The factor tests used in the earlier computations were:

* For a candidate of order r, compute order-1 left factors X and their right
  cofactors R, check Â = X·R exactly, and test whether R kills the sequence.
  A complete search can exclude minimal order r−1 under the required hypotheses.
* At q=1, use the applicable Newton-polygon and specialization theorem to
  restrict possible right-factor orders. Order-1 right-factor searches,
  exterior powers and d-curvature certificates address further orders.
* A nullspace test in a rectangle of coefficient exponents only addresses that
  bounded search space. Empty finite boxes do not exclude all larger degrees.

The 2026-09-30 computation reported bugs in stock ore_algebra 0.5's q-case
`right_factors(order=1)` (Newton-edge twisting, merging at infinity and pruning
higher-dimensional classes). `aj/ore_patch.py` fixes those cases and was tested
on 996 stress operators at q in {2,3,5}. Those regression results are useful
validation; they are not themselves a proof of a complete generic factor search.
The former “28 of 31 certified minimal” description must consequently be read
as a report of conditional factor exclusions.

The v1.29.0 work used `aj/mincert.py` and `aj/mincert_check.py` for order-zero,
d-curvature, degree-squeeze and Plücker-system certificates at q=2, including
7₇, 8₅ and 8₁₁. Its operator-specific algebra is separate from all-index Jones
annihilation. In particular, proving existence of some Jones recurrence in
`JonesHolonomicity.lean` does not identify a stored candidate as that recurrence.
The detailed Lean obligations remain visible in `Ore/Minimal.lean`.

A nonzero residual value can rule out a candidate cofactor only with the
appropriate germ and trailing-coefficient argument. Values before the last
exceptional index are insufficient. Generic q conclusions also require
regular specialization and preservation of the relevant orders; computations
at q=2,3,5 alone do not supply those facts.

**Stored 8₁₁ computation.** The earlier run reported order 13, coefficient
degree 144 and specialization
`ε(Â) = (L−1)·A_K·(M⁶L+1)·B(M)`. Its reported inhomogeneous cofactor R has
order 12 and degree 279 at q=2 or 284 at q=3,5. These are descriptions of the
stored operators, not new minimality or AJ theorems. The polynomial
`M⁶L+1` was previously attributed to an epimorphism onto the trefoil merely
because 3 divides 27. That inference is invalid and is withdrawn. In the
explicit Schubert convention the actual Riley polynomial of 8₁₁ has factor
degrees 3+10 and value −192 at the trefoil parameter 1. `PLAN.md` gives the
corrected polynomial and the precise standard-meridian-map obstruction.

Repeated factors in a specialization or elimination output do not identify
character components or prove a multiplicity-refined AJ statement. The full
character quotient, peripheral map, regular specialization, cyclicity and
identification with the actual Jones module remain separate obligations.
`MULTIPLICITY_PLAN.md` states the corrected algebraic formula and counterexample.
`Character/QuotientMultiplicity.lean` and `QuotientResultant.lean` now prove
that formula over any field, including the exponent from primary length
and the field-map degree. `CyclicMultiplicity.lean` proves the additional
generation criterion needed for equality with the minimal polynomial.
`RegularSpecialization.lean` constructs evaluation on a specified regular
localization and proves that companion form there suffices to preserve
equality of characteristic and minimal polynomials after specialization.
These commutative-algebra results do not discharge the knot-module obligations.

## 12. Reduction machine and sequence-index notation (2026-10-01)

**Convention:** for any q-holonomic sequence F(N), write (Q F)(N) = q^N F(N)
and (E F)(N) = F(N+1), so EQ = qQE. The same Q is used for the Habiro sequence:
(Q C)(k) = q^k C(k). It follows the sequence's indexing set, not the name of
the sequence. Internal x remains a coefficient coordinate. Stored Ahat acts
on s(k)=J(k+1), so displaying it on J(N) requires x=q^(-1)Q; stored rec_C
already has x=Q. The printer defaults already respected this; command-line
output now states the action explicitly. Historical Sage code sometimes
names the shift generator Q: that is an internal alias for E, not the display
convention. New explanations use P=T B, reserving Q for multiplication.

**Objective:** reduce an input annihilator to the minimal annihilator of its
sequence, then certify minimality with packed kernel arithmetic (L9). Assume
initial pointwise annihilation from a known index until its independent
certificate is supplied. Do not assume annihilation afresh after each factor:
from P=T B and P F=0, the residual H=B F satisfies T H=0. Past the leading
singularities, ord(T) consecutive zero residuals prove a zero tail. This is
now formalised by Ore.ZeroWindow; a finite-prefix check upgrades it to
pointwise zero. Seq.germ_ne_zero_of_window supplies the complementary
trailing-coefficient test for a nonzero germ.

`aj/reduce_window.py` now exports conditional Lean certificates as well as
preparing exact symbolic factor/window checks. `Ore.SingularWindow` proves
the exponent-separation bound; `Ore.PolyAction` proves pointwise twisted
composition and agreement with the localized Ore action on germs. The exporter
handles Laurent-q coefficients and produces an explicit zero-tail theorem
for use by the next reduction, as well as germ-annihilator membership.
Five generated examples compile, and `Check/Reduction/Minimal.lean` proves
the planted reduction (E-2)(E-q) -> E-q is minimal. Product, value and leading
witness tampering are rejected by the kernel. Its tests also include a sequence
which becomes nonzero after a long zero prefix at a leading singularity.
Bounded monomial-factor discovery and recursive proof composition are now in
`aj/reduce_search.py`; supplied nonmonic candidates can be divided over Q(q,Q)
by `aj/reduce_sage.py`, with denominators cleared to T B = D P. The two-step
pilot preserves threshold 4 through order 3 -> 2 -> 1 and proves minimality
conditional only on the original recurrence and exact values. The CLI reports
conditional minimality only after Lean accepts its generated proof; exhaustion
of the bounded search alone does not establish minimality.

L9 now has a proved arithmetic foundation in `Ore/PackedNat.lean`: carry bounds,
packed dot products and modular matrix inverse checks. A synthetic 12x12 pilot
over F_89 kernel-checks in 2.88 seconds on this machine (single run, including
Lean startup); this is not a measurement of a complete orbit witness. Generic
factor reconstruction, knot reduction runs, and packed orbit-witness integration
remain open.
The active stages, assumptions and remaining work are in
[aj/REDUCTION_PLAN.md](aj/REDUCTION_PLAN.md). A modular factor or a q=2
annihilator is discovery evidence, not a smaller generic Jones recurrence.

The system witness now has a packed-inverse bridge in `Sys/WitnessPacked.lean`:
it still requires proof that the supplied residue matrix equals the actual
computed orbit witness. Synthetic 66x66 inverse checking over F_65537 passed
in 21.99 seconds (single run under concurrent load); the inverse and packed-row
tampering controls both fail as expected. The generator uses proof-producing
`norm_num` for primality to avoid the costly naive `decide` check. Already-minimal
first-order inputs are supported as well as outputs of reduction chains.

An actual 8_11/q=2 order-3 class-0 inverse certificate (66x66, p=1082415077,
d=44) now passes packed kernel checking in 17.84 seconds, standard axioms only.
`lean/gen/packed/from_mincert.py` reproduces it from the existing local corpus.
This measures inverse verification only; certifying the orbit matrix and all
classes remains outstanding.

**Clarification: certification of the first reconstructed operator.** The
finite-window Lean theorem is complete only given a residual recurrence; it
does not yet prove that the initial CRT-fitted Hhat/Ahat is an annihilator.
The user's intended stronger task is an effective stopping bound from the
braid or plat presentation. Garoufalidis–Le, *The colored Jones function is
q-holonomic*, Theorem 2 and Sections 3–5, provides the relevant constructive
literature (including the cyclotomic sequence):
https://people.mpim-bonn.mpg.de/stavros/publications/holonomic.pdf.

An arbitrary evaluation oracle promised q-holonomic has no general finite
identity decision: delayed steps defeat any fixed prefix, and a program
reporting whether a machine halts within N steps gives the halting reduction.
The finite knot presentation provides more structure. Construct a recurrence
for the residual Ghat F from its state sum, then use a singularity-safe zero
window. This yields a theoretical decision procedure; we have not implemented
or formalised the presentation-to-residual-recurrence step, nor computed its
numerical bound for these knots.

The stopping count must depend on the candidate or its allowed support as
well as the presentation. With fixed support S={(b,j)}, a common annihilator
of q^(j*N)F(N+b) gives one bound for every coefficient choice c_bj(q). This
would certify an entire CRT reconstruction box without assuming its output
annihilates. The proof outline and exact window-count convention are in
`aj/REDUCTION_PLAN.md`.


**Habiro probes rerun (2026-10-01):** at q=2, p=1073754191, all three
right divisions have zero remainder: 8_9 order 11 -> 9 (51/51 zero honest
windows), 8_13 order 14 -> 11 (19/19), and 8_6 order 14 -> 10 (20/20).
Witness kernels have dimension one. The random-operator controls fail every
window. Factors are now saved in `out/reduction_hhat/probe_*_g2.json`;
`lean/gen/reduction/hhat_probe.py` reproduces the tests. This is a replay of
the modular discovery stage, not a generic reduction certificate from the
new driver. Exact generic lifting, initial-annihilation certification and
minimality certificates remain outstanding. An overstrong consequence in
`out/casmin/C.md` was corrected accordingly.

**Constructive Ann certifier (first implemented backend).** `aj/ann_cert.py`
now computes T G=U P for an arbitrary candidate G by exact Ore linear algebra;
G need not right-divide P. `aj/holonomic_state.py` starts instead from a finite
state definition and constructs/proves P F=0, then discharges the value and
recurrence premises of the candidate certificate. `Ore/StateSequence.lean`
proves the shifted-row construction. The final generated theorem has no
assumed scalar recurrence. The input DSL supports sums, termwise products,
shifts, weighting, prefix sums and polynomial finite-state systems.

`Ore/Telescoping.lean` also proves the finite-sum certificate interface with
explicit support and boundary obligations. Automatic telescoping and the
braid/plat-to-holonomic-description bridge are still outstanding: this does
not yet remove the original annihilation hypothesis for the knot runs.
See `aj/ANN_CERT.md` for commands, exact guarantees and current limitations.

Validation for this backend: seven generated constructive pilots compile,
plus the zero-operator and initial-E-shift edge cases. Their final axiom
audits contain only propext, Classical.choice and Quot.sound. The original
certificate passes; corruptions of the transition, initial state and Ore
multiplier are rejected. Both CLI paths were exercised with --check-lean.
The constructive example also exports certified_pointwise; finite-support
examples correctly claim only germ annihilation.

**Scope of telescoping clarified:** J and C themselves need not be single
q-hypergeometric terms. The knot route telescopes the q-proper hypergeometric
summands in their constructive multisum presentations (Garoufalidis–Le,
Proposition 3.7 and Section 4). General finite-support summation closure is
available for multivariate q-holonomic functions as well (their survey,
Theorem 5.3). Our finite-sum certificate checker proves soundness of a supplied
identity; it does not yet generate these identities or prove termination.
References and normalisation caveats are recorded in `aj/ANN_CERT.md`.


**Telescoping producer milestone (2026-10-01).** `aj/telescoping.py` implements
bounded rational q-telescoper search, commuting-ratio validation, independent
exact verification, and Lean export with explicit denominator hypotheses.
`Ore/Telescoping.lean` now retains the inhomogeneous endpoint contribution and
proves the boundary-homogenization rule. For the figure-eight product summand,
order 2 and degree 2 suffice. The boundary is nonzero; homogenization gives
order 3, exactly proportional to the stored CRT Ahat after the N=n+1 shift.
The algebra theorem is kernel checked with standard axioms. Four exact
braid-evaluator colors agree with the sum. Neither observation proves the
all-color source identification; that and the formal support/specialization
laws remain open. No new unconditional knot-annihilation or Habiro-minimality
claim follows yet. Commands and obligations: `aj/ANN_CERT.md`.

**Presentation sources and lessons audit (2026-10-01).** Work now uses 8_9
and 8_13 generated directly from plat words. `aj/knot_sum.py` produces finite
recoupling sums; `knot_hypergeom.py` keeps factorial ratios and support guards.
`Ore/PlatSource.lean` proves an all-color finite-sum presentation of the Lean
plat engine, with both knots instantiated in `Check/Ann/PlatSources.lean`.
The Python AST-to-Lean-source identification remains unproved; small exact
evaluation checks do not replace it. `HabiroTerm.lean` proves cleared shifts
and support for the universal Habiro kernel.

Read the apoly July 2/6 journals, Jones Recurrence architecture, BENCH1,
Mathematica brief and reconstruction code alongside our ore study and solver.
The practical correction is to measure local certificate ansätze over finite
fields before symbolic solving, keeping certificate poles separate from
kernel-normalization denominators. The old fast polynomial-solution prototype
falls back for nonempty RHS; the existing factor patch does not repair
symbolic-q rational solutions. Historical finite-window/Laurent-extension and
AJ checks remain evidence, not all-index Ann proofs. The July 6 statement
equating a hypergeometric summand with an order-one SUM is incorrect.

`aj/multitelescoping.py:Problem.probe` now reports modular kernel dimensions
and their projection onto telescopers, separately from certificate-only
identities. On 8_9's generated (e17,z18) component, two points found a line
at order 3, numerator degree 32, relative denominator degree 24 (~0.16 s
each). Tested order-two ansätze had no projected solution. Neither result is
a generic certificate. Four tests pass, including a specialization where
the projection dimension drops and a pole-rejection case. Replay:
`sage -python aj/bench/probe_local_telescoping.py --knot 8_9`.

5_2 profiling is task-dependent: warm sample reconstruction takes ~0.030 s
here versus ~0.136 s in ore_algebra; qZeil/HolonomicFunctions take ~0.006/
0.068 s on the supplied short C-summand. HF times out at 60 s on a local
system generated from the plat word. No blanket package-speed conclusion
follows. Full source audit, replay paths and revised dependencies are in
`aj/ANN_CERT.md` under "Plat sources and lessons audit".


### Effective generic Ann certification and Hhat source (2026-10-01)

Garoufalidis–Lê Theorem 2 and §§4–5 provide an effective construction from a
knot presentation, including the cyclotomic sequence and sufficient initial
data bounds. The presentation is the input; the tool must derive its certified
holonomic description. Requiring the user to supply a separate proven Jones
recurrence would miss the intended task. See `aj/ANN_CERT.md` for the source
and the exact implementation boundary.

New formal modules `HabiroInverse` and `HabiroSource` prove generic triangular
inversion, inverse-weight support/nonvanishing/cleared shift, and the bridge
to the plat Jones invariant. They do not yet discharge a concrete Hhat
certificate's local and boundary hypotheses. The generic Python H-source
adapter passes three tests on 5_2, 8_9 and 8_13. Its all-index identification
with the formal source is still required.

The 8_9 H-source local certificate is now exact, not merely a modular probe:
one order-3 internal elimination solved in 114.045 s, checked by exact rational
substitution before and after gauge restoration. The reusable triangular and
fraction-free solvers and generic gauge transport pass seven tests. Full
Hhat annihilation, generic factor lifting and minimality remain unproved.

The constructive state backend now separates all-index annihilation from germ
annihilation by checking the finite prefix. The singular-prefix positive pilot
is kernel checked (standard axioms); nonzero finite-support cases correctly
remain tail-only. Convention throughout: Q F(n)=q^n F(n), also for C(k).


### Versioning and lessons recovered from Git (2026-10-01)

The history uses one SemVer tag sequence for two maturity tracks: `lean/`
proof milestones and `aj/` solver milestones. Before this work, their latest
milestones were v1.31.0 and v1.29.0 respectively. Keep focused implementation
commits, pair completed capabilities with CHANGELOG entries and lightweight
vX.Y.Z tags, and record validation and remaining hypotheses. A failed search,
modular pilot or unfinished concrete proof is not a completed theorem release.
Do not gather concurrent native-check experiments or live run outputs into
these commits merely because they share the worktree.

Useful history: `80803d7` made the solver independent of knots; `74e8841` used
non-knot sequences to find the missing degree-zero case. `09a5a11` records why
rational reconstruction must reject noninvertible denominators. `e37db4a`
separates the skein engine theorem from recurrence-search correctness.

Crucial correction for current work: `068588e`/`35bddb8` already prove the
Racah recurrence with both boundary terms and the a=0 case; `f710fac`
(v1.10.0) discharges `SixJFacts`/the engine row recurrence from genericity.
The abstract RowRecurrence file's hypotheses are not unproved project-wide.
Reuse those theorems through a compiler/parameter bridge. `c4ea3ee`
(v1.30.0) already supplies kernel-checked Kronecker substitution in ListPoly;
the large direct-ring H-source experiment remains unverified and should be
replaced by that style of checking. Global Hhat elimination is still open.


### Three-agent design review: compute a sufficient window without another annihilator

The 2026-10-01 review separates the missing algorithm from the already-proved
zero-propagation lemma. A q-holonomic evaluator alone cannot admit a uniform
sufficient-prefix algorithm (a delayed halting-indicator sequence gives an
order-one counterexample). Require an effective structural presentation.

For a fixed d-dimensional polynomial state presentation and residual readout h,
uniform q-spans w_h,w_M and Q-degrees j_h,j_M give
B=d*w_h+(w_M+j_h)*binom(d,2)+j_M*binom(d,3), and N=B+d+1 residual windows
suffice. The proof uses a bounded Cramer minor existentially; the executable
bound computes no recurrence or determinant. Rational states reduce to this by
a scalar denominator gauge, with a finite exceptional prefix.

The general proposed kernel uses a source-derived matrix [A|C]: positive
output projection is cols(A)>rank([A|C])-rank(C). If its cleared entries have
q-degree <=delta and its rank is rho, an existential recurrence has q-span
<=rho*delta. The real remaining proof is a sound, complete, boundary-inclusive
elimination construction from the admitted presentation language. Knot fusion
matrices grow with color and do not already instantiate the fixed-dimension
state theorem. Quantitative summation closure is required for Hhat.

This is a reviewed design, not newly implemented or formalized capability;
no version bump is justified yet. Full theorem statements, input restrictions,
Lean module plan and primary references are in aj/ANN_CERT.md under
"Bound-only decision strategy". Existing TG=UP computation is an optional
backend, not the required path for this algorithm.


### J/C holonomicity first; quantitative bounds second (agent plan)

User's requested formalization order is now recorded in REDUCTION_PLAN.md:
proper-term semantics and boundary-complete multisum existence -> all-index
q-holonomicity of the existing J and inverse-Habiro C definitions -> bounded
minor theorem and N=B+d+1 -> quantitative multisum closure and executable
required-window bound for G. No theorem in this new chain is yet claimed proved.

The support audit located the centered A-band for general plats:
center=n*(sA-sB)-wr*(n^2+2n), halfwidth=|word|*n^2+n*(sA+sB-2).
Use jonesPolyP_supportedIn_le and its q-window transfer (including PlatParity),
plus intermediate Good/HiBd/LoBd diagram bounds. These supply exact residual
support and can improve source coefficient bounds after a proved matrix bridge.
A quadratic center gauge must transport G as well; compare original and
centered bounds, as a smaller source phase need not mean a smaller final N.

Literature: Garoufalidis–Le Theorem5 order bound is
(4*S*T*b^2)^r/r!, visually verified with r! in the denominator. It is not by
itself a homogeneous recurrence plus singularity bound: retain and eliminate
boundary terms. The quantitative multisum coefficient-support theorem remains
a real proof obligation, rather than being supplied by the support of J alone.

### Holonomicity implementation checkpoint

The first parallel increment now compiles: Holonomic/MultiAction and ProperTerm
prove lattice E/Q actions, cleared factorial shift identities including support
walls, and finite interval support. Holonomic/CenteredSupport proves residual
Laurent bands, exact center conjugation and the symmetric centered plat band.
Ore/MinorSupport bounds determinant/minor degrees by sums of column budgets;
Ore/RecurrenceBounds proves N=max(onset,B+1)+d from existential recurrence bounds.
This last theorem does not produce those bounds from a knot presentation.

Holonomic/PlatSymbolic discharges genericity for every color at A=X in Q(X),
and proves QGeneric for q=X^-4. It identifies both the general plat source and
the inverse-Habiro source with the existing formal Jones polynomial, without
separate genericity or word-validity inputs beyond IsPlatKnot.

The next parallel round is executing: explicit inverse Habiro weight formulas;
finite-support summation and nonzero-output existence; bounded Cramer kernel
relations. Triangular inversion alone is not a closure theorem: its explicit
weights must be identified and the finite-summation closure proved. Neither
J/C holonomicity nor the presentation-derived cutoff nor Hhat membership has
yet been proved by this checkpoint. Do not label these foundations as completion.

Second increment: HabiroKernel now proves the exact inverse factorial weight
W_v(k,i)=(-1)^(k+i)*[i+1]_v*[2i+2]_v/(v-v^-1)^(2k)
          *rf_v(k-i)*rf_v(k+i+2), q=v^2.
It proves forward reconstruction, inverse_source_proper, both cleared natural
lattice shifts with the moving boundary, and invariance under v -> v^-1.
PlatHabiro instantiates the two source identities on the actual formal plat
Jones sequence at v=X^-2; hence the earlier inverse-weight identification gap
is closed. The holonomicity closure theorem itself remains open.

FiniteSummation proves lattice shift invariance and zero sum of finitely
supported divergences. PlatTerms identifies the actual tetrahedron bounded
sum with the full integer-lattice sum using proved factorial support.
GeneratingSpecialization proves a uniform nonzero specialization theorem:
choose the least surviving Taylor coefficient before specializing the color
parameter. This avoids an auxiliary generating variable erasing every output
coefficient at 1. Proper-summand relation existence is still needed.

BoundedKernel and BoundedKernelRank construct polynomial relations with a
nonzero designated output coefficient and degree bounds from column-span
rank equality. Independent columns and a nonzero pivot minor are now selected
inside the proof, not supplied as inputs. This closes the abstract bounded
linear algebra step; deriving the finite matrix and its rank condition from
the proper source remains open. No unconditional Hhat membership is claimed.

Third increment: HabiroKernelSupport extends the exact inverse kernel to Z^2,
proves both support walls and both cleared shifts there, and identifies its
integer finsum with C. PlatProperAtoms exposes actual theta/inverse-theta
factorials, twist quadratic phases, admissible half-perimeters, and the actual
plat block as a finite channel sum of double integer sums. The entire word/cup
contraction is not yet a compiled proper-multisum presentation.

GeneratingTower extends uniform nonzero specialization to any finite number
of auxiliary variables. GeneratingWindowBounds preserves a q-degree band
through those extractions and chooses the highest nonzero E coefficient.
BoundedKernelWindow proves Q=q^n specialization of nonzero p cannot vanish
when n>deg_q(p), then joins matrix/degree bounds to N=max(onset,B+1)+d.
The remaining input is a source-derived generating identity with proved bounds,
not an already computed scalar annihilator.

ClearedRelations proves nonzero dependence from a finite monomial support box
and an explicit safe rectangular shift count. ProperEnvelope supplies actual
boundary-safe common reciprocal-factorial envelopes and polynomial multipliers
whose degree grows linearly in the offset interval width. ProperEnvelopeBudget
computes those intervals for affine arguments: width=sum abs(slope_i)*bound_i.
These are ingredients of the missing source compiler; neither a supplied support
box nor a generating identity is silently treated as proved for an arbitrary
knot. General J/C holonomicity and the Hhat application remain open.

Fourth increment: ReciprocalProduct is an actual compiler for finite products
of reciprocal factorials at integer-affine indices. It constructs shifted
polynomial numerators, proves a shared envelope/clearing identity on every
integer lattice point, proves the clearing factor nonzero, and bounds each
internal degree by explicit slope/shift-box sums. It transfers polynomial
relations back to the source without cancelling a possibly zero source or
envelope. The distinguished external variable still needs separation into
the coefficient ring for the WZ count.

BoundedClearedRelations now produces bounded polynomial coefficients directly
from more shift columns than monomial rows; no supplied rank test or pivot is
needed. PlatProperSource proves the whole word/cup/path contraction expansion,
with 2b+1+word.length outer coordinates and fixed cup/block factor counts.
Distributing its nested sums into the final affine proper presentation remains.

ProperNumeratorEnvelope explicitly treats the numerator-factorial boundary
jump: factorialZ(m+offset) equals its common-lower envelope plus a finite sum
on levels m=-offset+j, 0<=j<offset-lower. Unit-slope boundary summation is proved
to eliminate that coordinate by evaluation. A clearing factor vanishing on
the boundary is never cancelled. General boundary recursion and the full mixed
proper-term closure theorem remain unproved; these source identities are not
yet J/C holonomicity or Hhat membership.

Fifth increment: ExternalVariable separates the external Q variable from the
internal monomial variables. ReciprocalRelation now derives a nonzero k-free
relation from the actual reciprocal-factorial source, with explicit shift
counts and polynomial-Q degree bounds. ShiftGenerating and MultiShiftGenerating
turn finite-support shifted source relations into nonzero relations for the
actual sums, retaining additive coefficient bands. A separating integer linear
map for the finite shift family is proved to exist internally; collisions in
the source are summed, and uniform Taylor extraction prevents specialization
from discarding the entire coefficient family.

ReciprocalMultisum.exists_multisum_recurrence composes these results: an actual
affine reciprocal-factorial presentation with finite-support slices has a
nonzero scalar recurrence for all natural indices. Its premises do not include
a recurrence, a successful guess, or a local relation. The coefficient degree
bound is in Q, NOT the q-span needed for a numerical singularity/window bound.

QuadraticPhase and PhaseReciprocalProduct compile quadratic phase factors into
the common polynomial envelope. BoxRelationCompiler derives nonzero relations
from semantic envelope identities and linear degree growth; PhaseReciprocalRelation
discharges these premises for phase times reciprocal-factorial products.
AffineBoundary extends exact numerator-defect elimination to every nonzero
integer slope, retaining the divisibility guard and exact quotient evaluation.
These modules passed the full lake build (8967 jobs); audited declarations use
only propext, Classical.choice, and Quot.sound.

FiniteContraction and the PlatFactorialZ/PlatProperFlat/PlatBlockFlat/PlatWordFlat
modules also compile. They identify the actual admissible tetrahedron kernel
with its zero-extended factorial form, flatten cups and braid blocks into
integer sums with explicit affine/parity channel guards, and combine the full
history factor into one finitely supported tuple sum. Its internal coordinate
count is top.length+bot.length+3*word.length. The outer path/history sums still
require integer-lattice reindexing; the flattening alone is not holonomicity.

Still open: the general mixed numerator-factorial/guard boundary recursion,
the full source-to-holonomicity theorem for arbitrary knot J and C, the
presentation-derived q-span bound and finite cutoff, and Hhat membership and
minimality. The genuine reciprocal-multisum theorem is progress toward those
requirements, not a replacement for them.

Sixth increment: RectangularMultisum and BoxMultisumCompiler connect the generic
computed-box relation compiler to actual finite lattice sums. GeometricFactor,
PolynomialPrefactor, and ProperMultisum extend the proved source class to a
polynomial in the exponential coordinates times nonzero geometric factors,
a quadratic phase, and a finite reciprocal-factorial product. The resulting
all-index scalar recurrence has computed E-order and Q-degree bounds; no local
or scalar recurrence is assumed. Despite its filename, ProperMultisum does not
yet cover all mixed proper terms with numerator factorials or arbitrary guards.

AffineBoundary now proves full product-lattice boundary elimination, reducing
one coordinate to finitely many lower-dimensional sums with divisibility guards.
AffineResidue proves that a residue substitution makes such a guard constant
and the eliminated quotient integer-affine. LatticeResidue partitions any
finite-support integer lattice source exactly into finitely many residue-class
sums. These are exact identities needed for the boundary induction, not an
assumption that the boundary sequences already satisfy recurrences.

FixedListSum and PlatOuterLattice remove the outer path/history enumerations:
the actual closure is an integer sum in 2b+1 path and word.length history
coordinates, with explicit affine/parity guards and proved finite support.
The guarded metric/cup/half-label factors still need compilation, as does the
general numerator-factorial boundary induction. Full lake build passed 8976
jobs; audited declarations use only the standard three axioms. General J/C
holonomicity, source-derived q-span/window bounds, and Hhat certification remain
open.

Seventh increment: BoxPolynomialRelation and MixedFactorialRelation derive a
nonzero k-free INHOMOGENEOUS relation for the actual mixed source, including
numerator factorials. NumeratorProductBoundary expands the exact correction
over nonempty subsets of numerator atoms; NumeratorFactorialProduct supplies
its polynomial envelope and computed degree bound. No boundary term is dropped.

NumeratorBoundarySupport proves every correction term inherits support from
the actual weighted shifted source under quantum genericity. It also proves
finsum_boundaryTerm_reduce: a selected atom with nonzero summation slope
eliminates one coordinate, retaining the exact residue guard and evaluating
all remaining factors there. The generalized AffineBoundary elimination needs
only finite support of the whole defect term, not of the residual weight.

OreCommonMultiple proves nonzero common left multiples over a skew polynomial
field by bounded linear dependence, then finite annihilator-sum closure and
inhomogeneous homogenization for modules. Connecting this with the actual
all-index polynomial-Q sequence action is still required; rational-Q evaluation
at singularities must not be assumed to be a total field homomorphism.

LaurentEnvelopeSupport and ReciprocalBaseSupport prove actual base-v Laurent
support bounds for the universal reciprocal numerator, specialize it exactly
to the existing compiler numerator, and give a polynomial representative of
degree at most twice the computed radius. This is a base-parameter bound,
distinct from Q-degree. Transport through minors to the resulting recurrence
and then the singularity/window bound remains under construction.

The full build passed 8984 jobs, with audited declarations using only standard
axioms. Remaining holonomicity work includes boundary induction (including
residue interlacing and zero internal slopes), guarded knot-factor assembly,
and the J/C closure bridge. No final J/C theorem or Hhat certificate is claimed.

Eighth increment: PolynomialOreAction constructs the polynomial-Q Ore action
on full natural-index sequences. PolynomialOreClosure proves nonzero common
left multiples using the polynomial coefficient matrix kernel, finite-sum
closure, and inhomogeneous homogenization for that actual all-index action.
This avoids rational-Q evaluation, germs, or assuming away singular indices.

ExternalBoundary settles the zero-internal-slope boundary cases: constant
atoms have zero defect; a nonzero external slope has defect only at indices
n <= |constant|+|lower|+|offset|. FiniteExceptionalAnnihilator constructs the
nonzero monic product of Q-q^n over the exceptional finite set. BoundaryRecurrence
connects the resulting summed boundary to the actual polynomial Ore recurrence
notion, with no recurrence premise.

PlatMixedFactors compiles actual admissible theta/reciprocal-theta, loops,
metric and recoupling factors into factorialZ/rf identities. Its all-domain
cup formulas retain inadmissible-label cases and prove finite support.
The complete guarded source still needs assembly into the compiler grammar.

BasePolynomialMatrix transposes the nested polynomial coefficient matrix and
transports bounded-minor relations back to polynomial identities.
ReciprocalBaseDegree proves coordinate support bounds before field specialization,
and constructs a deterministic polynomial clearing the universal Laurent base
numerator, retaining both base-degree and Q-coordinate support budgets.
These are not yet the final recurrence singularity bound.

Full lake build passed 8992 jobs. Principal axiom audits passed with only
propext, Classical.choice and Quot.sound. Residue interlacing and full mixed
boundary induction, knot-source assembly, J/C holonomicity, the requested
finite cutoff, and Hhat certification remain unfinished.

Ninth increment: ReciprocalBaseRelation/Semantics/Window now complete the
source-to-finite-window chain for affine reciprocal-factorial multisums at the
symbolic parameter RatFunc.X. zero_of_presentation_windows requires only the
actual presentation, finite-support slices, and zero values for
n < baseRelationBound+1+relationExternalCount; it concludes zero at every n.
Neither a recurrence nor a coefficient bound is an input. The proof derives
universal source support, bounded minors, the actual source relation, finite
summation/Taylor extraction, regularity, and propagation. This is the restricted
reciprocal-factorial class, not yet arbitrary residual G F or general J/C.

FactorialRecipe constructs actual mixed-source compiler data; PlatResidueRecipe,
TetrahedronRecipe, RecoupleRecipe, MetricRecipe and CupRecipe construct the
respective actual knot-factor atom lists. AffineGuardRecipe encodes any finite
list of integer-affine inequalities by factorialZ(a)*rf(a), and equality by
the pair a,-a. AdmissibleRecipe uses explicit label/triangle/parity atoms and
proves the compiled cup equality on the full lattice without an admissibility
premise. Whole-knot source assembly remains.

SourceFieldMap proves exact field extension of all mixed factors and finite
sums. GeneratingSourceLift absorbs an auxiliary generating monomial into the
geometric bases while preserving support. InhomogeneousGenerating transports
the complete boundary relation through lattice pushforward and Laurent
generating series, retaining the boundary on the right-hand side.

AffineSourceSubstitution/AffinePolynomialSubstitution/MixedSourceSubstitution
construct exact affine pullbacks of the mixed source, including monomial
clearing absorbed into geometric bases. ResidueRecurrence proves interlacing
from recurrences with base v^M on each F(Mn+r). The boundary induction still
needs the correct base after external residue substitution: blindly applying
the old compiler yields base v, not v^M. External exponent divisibility and
compression are being proved; this mismatch is not treated as resolved.

Full lake build passed 9010 jobs and principal axiom audits use only the
standard three axioms. Remaining: guessed-operator residual bounds, general
mixed boundary induction and base compression, global knot-source assembly,
J/C holonomicity and the requested Hhat certification.

Tenth increment: ReciprocalResidualMatrix/Semantics/Window now prove
operator_annihilates_iff_windows for an arbitrary supplied polynomial operator
G with coefficients in Q[Q][v], acting on the actual symbolic reciprocal-factorial
multisum. The presentation-derived bound includes supplied E-order and computed
Q/base-v degrees of G. The theorem requires finite-support slices but neither
a recurrence for G F nor presumed annihilation. PolynomialQShift accounts for
Q -> v^j Q in shifted coefficients; enlarged envelopes and bounded minors
produce the residual recurrence and singularity bounds. This is a finite
determination theorem for this source class; executable finite-slice enumeration
and the full phase/prefactor/mixed-factor extension remain separate work.

GeneratingDenominators proves one nonzero common x denominator for an entire
recurrence coefficient family in K(x)[Q]. LaurentRecurrenceSpecialization
clears it, shifts Laurent sources to polynomials, swaps Q/x, and extracts a
uniform Taylor coefficient to obtain a nonzero recurrence after x=1. The
proof never evaluates rational functions at a pole. Its recurrence premise is
on the generating sequence over K(x); mixed boundary induction still must
construct that premise from the source.

PlatAffineSelectors compiles actual path/history/cup label selection;
PhasedFactorialRecipe and TwistRecipe handle crossing phases with A distinct
from the factorial parameter A^2. BlockFactorRecipe combines actual crossing
recoupling/weight atom lists. RecipeSubstitution preserves concrete recipes;
the full build caught and fixed a list-composition simplification in its proof.
Global full-source assembly remains active.

The general boundary residue proof must track external exponent residue
components, since solving a boundary equation can destroy simple exponent
divisibility after external residue substitution. The compiler is being
extended with the extra finite residue row index; no base identification is
assumed. Full lake build passed 9022 jobs, and final residual criterion,
generating specialization and recipe substitution audits use only standard
axioms. General J/C holonomicity and Hhat membership/minimality remain open.

### Resumed J/C proof execution and history audit (2026-10-01)

The Git history and CHANGELOG confirm one shared SemVer tag sequence with
separate proof and solver maturity milestones: latest Lean release v1.32.0,
latest solver release v1.33.0. The ten subsequent holonomicity commits are
scoped, untagged proof checkpoints. Continue that commit cadence; do not tag
J/C q-holonomicity until the actual final theorems have been checked.

The Garoufalidis–Le proof remains the dependency chain: actual local weights,
finite multisum closure with every boundary term retained, then J, then the
explicit inverse Habiro transform for C. Existing inverse transform identities
are already proved; their rederivation is not the missing step. The constructive
mixed summation induction and actual source assembly are the remaining work.

PlatGlobalSource proves the exact whole Jones finite-lattice identity and its
finite support for arbitrary plat presentations. PlatGlobalRecipe compiles
actual outer path/history guards and the comb metric. CyclotomicSource proves
that actual C is one jointly finitely supported lattice sum of the inverse
kernel and the full Jones source. HabiroInverseRecipe supplies a concrete
entire-lattice mixed recipe for that kernel at A^2; MixedRecipe proves product,
list-product and affine-substitution closure of actual recipes.

MixedBasePowerRelation derives a nonzero inhomogeneous source relation for
every positive external base power. MixedMultisum proves the genuine
dimension-zero induction base, including finite-support boundary corrections.
BoundaryRestCompiler constructs the exact mixed grammar for the remaining
boundary weight and its affine guards. AffinePositiveResidue and
BoundaryResidueSubstitution use a positive modulus even for negative slopes,
preserve support of the actual guarded boundary, and turn the universal
lower-dimensional source induction hypothesis into its boundary recurrence.

LatticeBoundaryClosure annihilates the boundary in the generating field before
specialization, preserving a nonzero output operator. Its boundary recurrence
premise must be supplied by the lower-dimensional induction; this is not a
completed unconditional mixed summation theorem. LatticeLinearWeight supplies
the finite geometric coefficients of any additive generating weight.
RecurrenceBaseTransport proves exact inverse/base-power transports for Q.
GuardedBlockTwistRecipe compiles the full crossing factorial/twist product
with all six local admissibility guards and both residue refinements.

These results do not yet prove the full J/C q-holonomicity theorems or Hhat
membership. No recurrence for the target sequence is assumed in the source
identities or the dimension-zero theorem. New main theorem axiom audits are
propext, Classical.choice and Quot.sound only. Final mixed boundary induction,
crossing/global residue assembly and framing normalization remain active.

Checkpoint validation: full `lake build` passes 9042 jobs after root imports
were added. The new proof targets contain no sorry/admit or new axioms;
their printed dependency reports contain only the standard three axioms.


### Completed J/C all-index q-holonomicity (2026-10-01, v1.34.0)

The preceding checkpoint's unfinished mixed induction and source assembly are
now closed. `JonesHolonomicity.jones_hasRecurrence P hP` proves
`HasRecurrence (X^(-4)) ... (PlatSymbolic.jones P)` for every plat knot.
`CyclotomicHolonomicity.hasRecurrence P hP` proves the corresponding statement
for the actual `HabiroSource.habiroFromPlat X P`. Here HasRecurrence means
existence of a nonzero polynomial Ore operator whose action is zero as an
entire Nat-indexed sequence, including singular indices. The public knot
statements take only P and IsPlatKnot P, without assuming any recurrence.

The generic mixed summation theorem inducts on the number of internal lattice
coordinates and generalizes the coefficient field. It derives lower-dimensional
boundary recurrences, homogenizes in the generating field, and only then
specializes while preserving a nonzero operator. Arbitrary signed slopes use
positive-modulus residue substitution; polynomial boundary weights expand into
finite geometric modes. Finite external exceptions are kept. These are genuine
source proofs rather than zero-residual hypotheses.

The actual whole Jones source includes every crossing, path/history and metric
guard, factorial denominator, twist and framing. Fixed lattice coordinates and
two binary residue refinements give exact source equality and proved finite
slices. The entire-lattice inverse Habiro recipe supplies C, including zero
extensions for negative inner indices. Both final recurrences use Q F(n)=q^n F(n),
q=A^-4; no x operator is introduced for the cyclotomic index.

Validation: full lake build passes 9057 jobs. Final J, C and generic mixed
closure dependency reports are propext, Classical.choice and Quot.sound only.
The new route contains no sorry/admit, new axioms or native_decide/ofReduceBool.
This completes the requested Garoufalidis–Le q-holonomicity step for the existing
formal knot sequences, not the later quantitative decision step. The existence
proof does not yet provide an executable operator extractor, a computable mixed
order/singularity envelope for Ghat F, or certified guessed Hhat annihilation
and minimality. The reciprocal-only finite-window theorem remains available;
its quantitative extension to the whole mixed knot source is still required.

Versioning follows the recovered Git convention: checkpoint 344c427 records
the compiled ingredients; v1.34.0 records the completed Lean capability in the
shared tag sequence. The separate solver maturity stays at v1.33.0. Unrelated
experimental certificates and concurrent solver artifacts are excluded.

## 13. Conversation record: specialization, peripheral certificates, and reversing Habiro (2026-10-11)

This section records the mathematical milestones of the conversation through
commit `0cd4c7c2`, including corrections. Previously the recent reverse-Habiro
results were recorded in scripts, immutable JSON certificates and Git commits,
but not assembled here. Earlier sections are historical; incompatible claims
are superseded by the distinctions below. This is a status record, not a claim
that every proposed knot-theoretic identification has been proved.

### 13.1 Objects and multiplicities that must remain distinct

We discussed three different kinds of polynomial:

1. The reduced boundary equation A: after specifying the eigenvalue cover and
   localizing in the meridian, it records the reduced classical boundary image.
2. A component-counted product: multiply the boundary equation of each source
   character component, retaining repetitions when different components have
   the same image. Counting each distinct image only once, or taking the radical
   of the product ideal, discards these repetitions and recovers the reduced
   image under the specified principal-ideal hypotheses.
3. A scheme-theoretic norm/characteristic polynomial: it additionally records
   lengths and degrees of maps to the boundary. These multiplicities need not
   equal a count of source components, or the multiplicities of Riley factors.

The original proposed B-polynomial and its later norm interpretation are not
interchangeable definitions. The coefficient field matters: components over Q
and over C can differ. The proposed two-variable factor-multiplicity bounds for
minimal Jones recurrences remain a research target, not an unconditional theorem
established by the present code. A claim that boundary ideals are principal must
specify the ring; it is not automatic in the invariant coordinate ring of the
torus character quotient. Excluding a z-1 factor also requires the specified
character quotient and convention, rather than deleting a factor by name.

For 8_11 our working two-bridge convention is b(27,8); the independently checked
Riley factor degrees are 3+10. The longitude factor discussed is M^6 L+1.
Its occurrence alone does not prove a trefoil quotient, identify three source
components, or establish an AJ counterexample. See Section 11 and PLAN.md for
the corrections to earlier inferences. The stored order-13 operator is still
not identified with the minimal Jones annihilator by these computations.

### 13.2 Specialization obstruction: the actual exact sequence

Let R be a regular coefficient ring at the specialization parameter h (q-1,
or the chosen corresponding skein parameter), theta:D -> S the boundary action
on the empty skein, N=im(theta), and P=ker(theta). Assume multiplication by h
is injective on S. Reduction is denoted by a bar. Then

    ker(bar(theta)) / image(P/hP -> D/hD)  ~=  (S/N)[h].

Equivalently, tensoring 0 -> N -> S -> S/N -> 0 identifies the failure of
N/hN -> S/hS to be injective with Tor_1^R(R/(h), S/N)=(S/N)[h]. The torsion is
in the cokernel S/N; freeness of the ambient skein module S does not remove it.
The source D may be noncommutative: the proof uses its underlying R-module and
the central parameter h, not commutativity of D. In the Ore algebra the twist
means the coefficient automorphism in E f = sigma(f) E; for the standard q-shift,
sigma(Q)=qQ and sigma(q)=q, so the specialization parameter is preserved.

Specialization can create new relations: the image of the old kernel is
contained in the new kernel. Calling this merely "inclusion reversing" is
misleading. The reversal occurs when passing from ideals to zero loci, or from
principal ideal containment to divisibility. Tensoring the map onto its image
N is right exact; the failure occurs in the inclusion of that image into S.

After meridian localization, suppose N/hN ~= k[L]/(g) and its actual classical
image ~= k[L]/(A), with monic A dividing g. Their comparison kernel is then
(A)/(g) ~= k[L]/(g/A). In this particular cyclic presentation g/A is both the
minimal and characteristic polynomial of longitude on that obstruction.
Without those presentations, torsion alone does not identify a polynomial
factor or its multiplicity.

Implemented algebra: Character/SpecializationObstruction.lean proves the
quotient/tensor comparison and obstruction equivalence; SkeinBoundaryApplication.lean
applies it to an abstract boundary action under explicit hypotheses. The files
are proofs about supplied algebraic objects, not a construction of every knot
exterior or a blanket freeness theorem for all knots.

### 13.3 Bounds, and the Jones/peripheral comparison gap

For a finite free ambient regular lattice S, its actual image lattice N, a
specialized cyclic presentation with monic relation g, and a compatible
classical longitude lambda in E, the implemented algebra gives

    deg(minpoly(lambda)) <= deg(g) = rank_R(N) <= dim_k(E).

The upper endpoint can be written as the degree of the longitude norm/charpoly.
Identifying it with a proposed B requires the correct scheme and map degrees.
The corresponding generic peripheral Ore generator has order rank_R(N) under
the supplied generic presentation hypotheses. See Character/BoundaryOrder.lean,
SkeinBoundaryApplication.lean, and Ore/CyclicOrder.lean.

This is a peripheral-image theorem. The peripheral ideal P is contained in the
Jones annihilator through the skein pairing. Therefore a peripheral generator
Phat is a LEFT multiple R*Ahat of a minimal Jones annihilator after localization.
This inclusion gives a Jones upper bound, not the missing Jones lower bound.
It does not imply that Ahat belongs to P or that the two ideals are equal.
A Jones cyclic lattice comparison, or separation by Jones evaluations, is an
additional obligation. Vanishing of the peripheral specialization obstruction
alone does not discharge it. The trefoil obstruction computation was after
meridian localization; that is the relevant scope, not every exceptional
meridian fiber before localization.

The skeletal classical identification and the algebraic base-change theorem
must also not be confused with a proof of a new knot-wide AJ bound. The
conversation's claims of unconditional generality/novelty were proposals;
the repository does not establish them by naming them so. Boden-Curtis's
component-weighted Ahat is a different object from the quantum Jones recurrence.

### 13.4 Computational route: finite skein certificates rather than color probes

For a two-bridge exterior use a finite basis 1,y,...,y^(r-1), where y is the
handlebody core around both bridges and t is the Kauffman bracket parameter.
Here q=t^-4. Rank 14 for b(27,8) comes from the two-bridge skein basis theorem,
not from subtracting one from an experimentally reconstructed recurrence order.
A preferred longitude acts semilinearly after meridian eigenvalue localization.
Checking Astored*empty=0 is a finite skein identity and implies Astored*J=0
through the pairing. It does not require probing arbitrarily many colors.

The proposed acceleration changes powers y^j to the annular basis S_j(y), with
S_0=1, S_1=y, S_(j+1)=y*S_j-S_(j-1), then uses fusion/6j transitions while
retaining handlebody coordinates. Local TL/fusion rules and small-knot exact
computations exist; full colored-core compression for arbitrary high cablings
has not been implemented. The relative frontier backend still expands parallel
strands. This distinction explains why the 6_3 diagram computation grew large.
A finite smoothing algorithm terminates mathematically without being practical.

Completed work is persisted through skein_store.py: content-addressed immutable
objects and bindings, append-only attempt events, and durable contraction
checkpoints. No overwritten latest pointer, destructive migration, or loss of
completed work is an acceptable optimization. Reconstruction and verification
are separate, and repeated computation must replay idempotently.

### 13.5 Direct inverse-Habiro / Newton certificates

Set x=q^N, s=q^k, and

    B_k(x)=product_(j=1)^k (x+x^-1-q^j-q^-j),
    J(N)=sum_(k=0)^(N-1) B_k(q^N) C(k).

Inverse Habiro can be applied to the U-only trace equations before extracting
an oriented scalar Jones operator. The Newton identities give a finite vector
system. A proposed order-d H supplies a companion T_H(s), and a rational matrix
F(s), whose first row is (1,0,...,0), embeds its scalar state
(C(k),...,C(k+d-1)) into the vector system. An exact rational intertwiner identity,
zero-extension boundary equations, regularity on s=q^k, and an independently
computed ambient initial vector establish all-index annihilation. A finite
color prefix alone does not.

* 4_1: figure_eight_c_trace_solution.py independently obtains C(k)=1 and
  PChat=E_k-1. Stored H (revision 333) is 1-E_k, so equality is up to the unit -1.
* 5_2: twist52_c_trace_solution.py certifies stored H (revision 339), order two,
  by a U-only rational embedding, five boundary equations and ambient initial
  brackets. It does not assume the candidate's store-valid flag as proof.
* 6_3: H revision 382 has order four. The rank-seven U-only inputs are incomplete;
  there is no certified rational intertwiner or all-index H-annihilation proof.
  The user stopped this expensive run. U0 was subsequently completed and agrees
  with independent ordinary Jones; this does not complete U or prove H*C=0.
  Saved frontiers are retained. Do not silently restart that contraction job.

The generic checker is newton_trace_intertwiner.py. Its orbit certificate uses
finite support collisions to prove nonvanishing at ALL indices. Failure of a
bounded Laurent ansatz is not nonexistence. The reverse-Habiro procedure below
is a different task and can run without those unfinished geometric inputs.

### 13.6 "Unboiling": reconstruct certificates from a proposed stored H

This means reversing a computational recipe by solving for a certificate, not
uniquely inverting an operator map. Initial values are required. Creative
telescoping and q-holonomic summation closure are established literature:
Garoufalidis-Le, https://arxiv.org/abs/1601.07487; Koutschan,
https://arxiv.org/abs/1307.4554. Those results do not assert a canonical minimal
operator correspondence or a peripheral lift of every sequence annihilator.

For 4_1, figure_eight_unboil.py reads only H in construction. Universal kernel
ratios and a 3x3 solve give an inhomogeneous order-two relation. Shifting to the
correct positive-color domain and homogenizing gives order three. Only afterward,
the existing independent longitude matrix verifies the empty-skein identity and
the stored A comparison (revision 336). Regular coefficients and three independent
initial values identify actual J with the candidate transform. Triangular Habiro
inversion then identifies actual C=1. No new longitude matrix is computed.
Certificate: aj/data/figure_eight_unboil_b3a8844c0c058938.json; commit ae887000.

For 5_2, twist52_unboil.py starts with H and C0=1, C1=-q^2-q^4. Set
r(s)=1/(s^2*(s-x)); an adjoint kernel identity is solved by a 6x6 system over
Q(q,x). It gives an inhomogeneous relation with shifts -2,...,3; shifting and
homogenizing yields an order-SIX operator, not directly stored order-four A:

    P6 = R2 * Astored.

Exact Ore division verifies this factorization. Independently both P6*empty=0
and Astored*empty=0 in the existing geometric matrix. Consequently stored A
(revision 342) annihilates actual J_5_2; its annihilation is NOT inferred by
cancelling R2. This run does not prove Jones minimality. Reconstruction plus
verification takes about 15 seconds with cached geometry, not including the
original matrix computation or development. Guarded-input, corrupt-certificate,
corrupt-boundary, corrupt-seed and immutable-replay tests pass.
Certificate: aj/data/twist52_unboil_45b787c20f572552.json; commit 0cd4c7c2.

For arbitrary knots, separate four issues: (i) small rational ansatz completeness;
(ii) poles, endpoints and actual initial conditions; (iii) extra factors and
minimality; (iv) geometric lift versus sequence annihilation. For a specified
finite skein trace system let L_H(F) be its rational intertwiner residual, F0
have first row (1,0,...,0), and V consist of matrices with first row zero.
The class [-L_H(F0)] in coker(L_H|_V), over the constant field, is the exact
obstruction to a rational embedding of this form. Zero only solves the generic
identity: orbit regularity, boundaries and initial data are additional checks.
This cokernel criterion has been phrased mathematically in the conversation;
it has not been formalized or computed as a general knot invariant.

All new small-knot exact certificates in this subsection are Sage calculations
with written all-index arguments, not new Lean proofs. The existing Lean
q-holonomicity theorem proves existence for actual J and C; it does not certify
that the particular stored H or A is that operator. For 6_3 the next task is
H-only reverse reconstruction, maintaining that distinction until an independent
geometric or source certificate closes it.

### 13.7 Completed algebraic unboiling for 6_3 (2026-10-11)

six_three_unboil.py now reverses H revision 382 without reading a geometric
matrix or restarting the stopped contraction. Construction reads H and four
independent colored Jones initial values from the braid [1,-2,1,-2,-2,1], then
uses triangular Habiro inversion to determine

    C0 = 1,
    C1 = (-q^2+q-1)/q,
    C2 = (q^6-q^5-q^4+2q^3-q^2-q+1)/q^3,
    C3 = (-q^12+q^11+q^10-2q^8+3q^6-2q^4+q^2+q-1)/q^6.

The rational adjoint certificate is

    r(s) = 1 / [s^3 (s-x) (s-qx) (s-q^2 x)].

A 12x12 solve over Q(q,x) yields an inhomogeneous Jones relation with shifts
-4,...,7. Four lower-endpoint defects are checked exactly. Summation at generic
x through T=N+7 cancels H*c in the interior. The remaining upper terms have
indices at least N+4, so their B_j(q^N) vanish away from all three poles of r.
Internal removable poles are cancelled before specializing. Shift by four and
homogenize: the resulting P12 annihilates the forward Habiro transform Jstar
of the uniquely seeded H-solution cstar at every positive color.

Only AFTER this construction do we read stored A revision 383. Exact Ore
division proves

    P12 = R5 * Astored,    ord(Astored)=7.

There is a stronger factor-removal method than the geometric check used in the
previous examples. Set z=Astored*Jstar. We have an independently PROVED recurrence
R5*z=0, because P12*Jstar=0. All coefficients of monic R5 are regular on x=q^N,
N>=1, certified by finite-support orbit arguments. Exact calculation of the
first five z values gives zero. Forward uniqueness then proves z=0 at ALL
positive indices. This is a valid residual-propagation argument: it does not
assume Astored annihilation and does not apply Astored again to its residual.

Seven independently computed actual Jones initial values match Jstar. Since
Astored is monic order seven with coefficients regular at every positive index,
and H has nonzero leading coefficient at every nonnegative index, we obtain
an exact equivalence for these PARTICULAR stored operators:

    Astored * J_actual = 0 at all positive indices
       iff
    Hstored * C_actual = 0 at all nonnegative indices.

Proof: either actual annihilation assertion identifies its sequence with the
uniquely seeded candidate; the exact forward/inverse triangular Habiro transform
then identifies the other sequence. Astored*Jstar=0 was proved independently
above. Seven initial values by themselves do NOT identify actual J with Jstar.

Consequently algebraic unboiling is complete, including removal of the extra
order-five factor on the seeded transform. Actual 6_3 Jones/cyclotomic
annihilation remains open: we still need an independent source or geometric
certificate identifying actual C=cstar or actual J=Jstar. No complete U, new
longitude matrix, all-color knot annihilation, minimality, or Lean proof is
claimed. The stopped frontier database remains untouched by the computation
except for appending the new result objects.

Certificate: aj/data/six_three_unboil_8e74e05bc0437ba5.json. Construction and
verification take about 14 seconds, including seven independent initial Jones
evaluations. test_six_three_unboil.py guards the H-only construction, forbids
geometric reads, rejects adjoint/endpoint/operator/stored-A corruption, checks
immutable replay, and requires the actual-annihilation flags to remain false.

### 13.8 User clarification: unboiling must recover the peripheral witness

The user clarified the intended target after Section 13.7: use stored H to guide
construction of the actual peripheral-derived cyclotomic certificate PChat,
not only transport H through the abstract Habiro kernel. The descriptions
"unboiling is complete" above refer only to the operator/kernel calculation and
DO NOT mean the requested geometric reconstruction is complete. That task is
still open for 6_3. The equivalence of the two stored annihilation assertions
remains valid, but is not a peripheral certificate for either assertion.

The required witness must come from the actual skein presentation. One route is
an H-guided rational intertwiner in the full geometric trace system, with the
zero-extension, regularity and independent initial-vector checks. If the result
is an explicit peripheral-derived PChat=R*H, the peripheral argument gives
R*(H*C_actual)=0. We must additionally certify cancellation on that actual
residual (e.g. regular monic R and sufficiently many zero initial residuals).
There is no implication H*C_actual=0 from divisibility alone.

A fresh audit of the available 6_3 geometric data found U:0 of y-degree 12 and
five independently completed slide rows, with leading degrees 7,...,11. Their
leading coefficients are -t^59,-t^75,-t^91,-t^107,-t^123. The coefficient of y^12
in raw U:0 is -t^167+t^163. These are all units over the generic field Q(t),
although the last is not a unit in a regular ring at t=-1.

After replacing meridian-polynomial coefficients by Newton operators, the five
slide rows have unit pivots at auxiliary coordinates 7,...,11. The U-on-empty
trace equation has a sixth unit pivot at coordinate 12; the framing correction
is a nonzero t-only scalar and preserves this conclusion. Thus THESE SIX
GENERIC RELATIONS present a free left Ore module on coordinates 0,...,6.
Consequently no nonzero scalar Ore operator on coordinate zero can lie in their
left row span. This is an exact limitation of the currently cached subset,
not a nonexistence theorem for the full peripheral certificate and not an
exhaustive search over diagrams. Boundaries also remain separate.

The audit is reproducible in six_three_partial_geometry.py. H is retained as a
candidate, not installed as a new geometric relation. Missing insertions or an
alternative geometric presentation must supply new relations. The audit does
not resume the stopped full frontier contraction and does not compute PChat.

### 13.9 Fusion closure and finite coordinate reconstruction (October 11)

The old relative_fusion evaluator retains local 6j coefficients but immediately
expands colored vertices into TL matchings. It therefore does not supply the
global fusion compression requested for 6_3. The bottleneck is that expansion
and relative closure, not an unavailable numerical 6j formula.

mixed_fusion_tree.py now implements mixed-color F R F^-1 crossings, cups and
caps directly on fusion labels. Its crossings agree with 34 independent
explicit TL morphisms, including inverse and braid checks. Cup normalization
was checked against JW-projected colored objects (identity on individual
cable strands would be the wrong reference). punctured_fusion.py gives an
exact Morse sweep with two fixed open puncture strands, closing only moving
components. It retains fusion channels throughout. Simultaneous perturbations
are certified in three dimensions against both puncture strands and all other
components. Essential color-j loops give S_j(lambda_d), where
lambda_d=-(A^(2d+2)+A^(-2d-2)). Here A is the bracket parameter, not Ahat.

This permits genuine finite coordinate extraction. The relative skein polynomial
P(A,x,xprime,y), specialized to xprime=x, has even x parity in the present
diagrams. Set u=x^2. If two disjoint cuts from the punctures to the outside
meet the fundamental curve n_left,n_right times, the colored core of color j
adds at most j intersections to each. Every smoothing monomial therefore
satisfies deg_x+2*deg_y <= n_left+n_right+2*j. Consequently
P belongs to Q(A)[u,y] of total degree <= D=(n_left+n_right)/2+j.
This is an upper bound from the diagram, not a fitted observed support.

An exact dual pairing with puncture colors a,a and channel 2*b evaluates
P at (u_a,y_b), where u_a=lambda_a^2 and y_b=lambda_(2*b).
The triangular grid 0<=b<=a<=D is unisolvent over Q(A). To prove this,
interpolate P(u,y_0) at a=0,...,D and subtract it; the difference is divisible
by y-y_0. Repeat at y_1 using a=1,...,D, and continue. At stage b the
remaining univariate degree is at most D-b. All u_a and all y_b are distinct
Laurent functions of the indeterminate A. Thus (D+1)(D+2)/2 exact pairings
determine the WHOLE bounded skein polynomial. These are skein-coordinate
dual pairings, not checks of a finite prefix of colored Jones values. No
specialization of A is made in this reconstruction.

The 6_3 U-on-empty Morse diagram has 278 events and at most 20 open objects.
Three exact pairings (a,a,2*b)=(0,0,0),(1,1,0),(1,1,2) agree with the old
independently computed full relative polynomial, after the framing change
from -9 in the old projection to -8 in the new one. The corresponding peak
fusion-state counts are 3554,13707,35510. These validate the implementation
at those pairings; they alone do not reconstruct U or prove PChat.

six_three_fused_slide.py runs full coordinate reconstruction for the
missing right fifth slide insertion and an independent recalculation of the
already completed left fifth slide. The cut counts are (6,6) and
(7,7), respectively. With color five this requires 78 and 91 pairings.
The ordinary basis row is recovered from S5=y^5-4*y^3+3*y. The annulus
between the colored core and the specified parallel basis copies is checked
to be disjoint from the slide curve. Every pairing and its entire fusion
frontier is immutable and idempotent; no old stopped frontier is resumed.
At this entry's creation the new fused rows, the full trace system, and PChat
for 6_3 remain unfinished. Successful coordinate reconstruction must additionally
cancel all projector/interpolation denominators to integer Laurent coefficients.

### 13.10 Stored 8_11 H to a left multiple of stored A: ongoing exact run

The best stored inputs are H revision 397 (order 16, 548943 terms) and A
revision 401 (order 13, 457100 terms). kernel_pole_unboil.py replaces the
dense adjoint solve by triangular simple-pole elimination. For these inputs
r(s)=s^-9 / product_(b=0)^7(s-q^b*x), with x=q^N, yields shifts -16,...,24.
The adjoint is regular at zero and bounded at infinity by the input support.
Matching all its simple residues and one regular value proves the rational
identity. Each coefficient is durably saved before the next is computed.
Tests independently compare this method with the direct generic 6_3 adjoint,
check immutable replay, and reject changes to both a pole and the constant.

eight_eleven_unboil.py constructs the order-40 inhomogeneous operator from H,
computes every lower endpoint using 16 cached Jones initials and the inverse
Habiro transform, and homogenizes to P41. Only then does it read stored A.
Over F_1000003(x), with q=2, exact Ore division gives P41=R28*Astored with
zero remainder; the product is checked. Receipt:
aj/data/eight_eleven_unboil_fa619380277464d8.json.
The independent Q(q,x) run is still computing its coefficients. The finite-field
identity does not establish the generic identity. Neither this calculation nor
the cached initial values independently establish actual knot annihilation,
minimality, a peripheral certificate, or a Lean proof.

### 13.11 Complete fused fifth slides and the 6_3 trace-on-empty column

The exact, indeterminate-A coordinate calculations finished: left fifth
insertion used 78 pairings in about 1292 seconds; right fifth used 91 pairings
in about 1851 seconds. All projector and interpolation denominators canceled
to integer Laurent coefficients. The colored S5 rows have 1091 and 1320 terms;
conversion to ordinary y^5 gives 1099 and 1329 terms. The left ordinary row
equals the independently completed TL result in every coefficient. Its old
immutable binding was preserved. An attempted publication to that occupied
binding was rejected by the store; the equality check and fused certificate
were subsequently appended under the new task. The right fifth row fills the
previously missing binding without resuming its stopped TL frontier.

Receipts: six_three_fused_slide_fbe0a51e80b34c88.json (left),
six_three_fused_slide_26a307250f422e16.json (right). Their difference has
y-degree 12 and leading coefficient -t^139, the expected next unit pivot.
Together with the five earlier independent slide rows it reduces the full
raw U-on-empty polynomial to seven exact coordinates over Q(t,x), normalized
for surface framing -9. six_three_fused_column_094b07c713fe4deb.json stores
this longitude TRACE column. It is not an oriented-longitude matrix, the full
seven-column trace action, or a cyclotomic peripheral certificate.

The next U*y insertion is being reconstructed from 105 exact dual pairings.
Its new global-fusion frontier reached 212669 states at node (2,1), layer 68,
and the 200000-state guard saved the entire frontier before stopping. Resuming
that NEW task with a 500000-state guard completed the node with peak 251790;
the old stopped TL frontier remains untouched. The task is
5a3f927418137b6a84074b33d1da640c0310fde8e8ca6d694aaf55b6d9b492bb.
A certified triangle-removal simplification relative to both punctures and
the core reduced 108 polygon vertices to 81, but the maximum Morse boundary
remained 22 objects; this did not remove the remaining width bottleneck.
The requested peripheral PChat unboiling for 6_3 remains unproved.

For 8_11, all 41 Laurent-shift coefficients (shifts -16 through 24) are now
saved over Q(q,x). The complete rational adjoint identity is being checked.
The generic homogenization and division by stored A are still pending;
the finite-field factorization from Section 13.10 is the only completed
8_11 factorization at this milestone.

### 13.12 Modular quotient reconstruction can replace generic Ore division

Wang reconstruction is already implemented in aj/qhsolve.py (ratrec), with
the mirror and soundness/completeness statements in
lean/JonesRec/Recon/Wang.lean. These existing declarations were inspected;
no new Lean build or new factorization proof is claimed here. For rational
coefficients of numerator/denominator height at most H, a good CRT modulus
M>2*H^2 suffices for the symmetric Wang algorithm. Its returning a small
fraction does not by itself certify that the unknown true coefficient has
that height. See Michael Monagan, "Maximal Quotient Rational Reconstruction",
https://www.cecm.sfu.ca/~mmonagan/teaching/TopicsinCA21/MQIRR.pdf.

The correct Ore target is the UNIQUE right-division pair (R,S):

    P41 = R28 * Astored13 + S,  ord(S)<13.

For good coefficient-field specializations, right division commutes with
specialization, since its finite arithmetic operations and the nonzero
shifted leading coefficients remain defined. Thus modular division computes
images of this fixed pair; there is no arbitrary factor-choice ambiguity.
Reducing only the prime preserves q,x as indeterminates and Ex=q*xE.
Specializing q=alpha instead gives Ex=alpha*xE. The current program uses
the latter field F_p(x), so lifting its quotients to Q(q,x) additionally
requires rational-function interpolation in q. CRT at q=2 alone recovers
only a q=2 fiber. Evaluating x to a scalar is not an Ore-algebra homomorphism;
if scalar x probes are used, the coefficient shifts must be applied BEFORE
evaluating the product identities.

Normalize polynomial representatives consistently, reject exceptional
images, reconstruct their rational coefficients using CRT/Wang, and then
verify P=R*A+S by multiplication with the correct shifts. Clearing
coefficient denominators turns this last check into polynomial identities,
with no generic Ore division. A zero reconstructed S with an exact identity
proves the requested generic factorization. The final identity check also
allows adaptive reconstruction without first computing a coefficient-height
bound; stabilization or a Wang success alone is not the final certificate.
Alternatively, polynomial degree and integer-height bounds can certify the
cleared identities from enough modular evaluations and CRT. Neither that
deterministic bounded verifier nor the multivariate quotient lifting has
yet been implemented for these particular 8_11 data.

A second full modular run, at p=1000033 and q=3, independently gives
P41=R28*Astored13, with exact zero remainder and a checked product. Receipt:
eight_eleven_unboil_05b186cc500bc00e.json. The first run was p=1000003,q=2.
These are two exact specialized identities, not a generic factorization.
The normalized quotient x-degree profiles differ in all 28 nonconstant
coefficients: maximum numerator/denominator degrees are (200,194) in the
first image and (202,197) in the second. The complete profiles are saved in
eight_eleven_modular_quotient_profile_18759f69d853f197.json. This is concrete
evidence that one cannot just align the reduced numerator/denominator arrays
from these two images and CRT them. Both the prime and q changed, so these
data alone do not identify which parameter caused the degree drop. A third
run keeps p=1000033 and sets q=2 to distinguish those effects.
That third run also passed exact division and product verification:
eight_eleven_unboil_3a5ff9c6fc274e0f.json. Its full quotient degree profile
matches the FIRST q=2 image, including maxima (200,194), while q=3 at the
SAME prime has maxima (202,197). Thus the observed drop is reproduced on
the q=2 fiber across two primes; it is not explained just by changing the
prime. The three-image audit is
eight_eleven_modular_quotient_profile_f0200648eab608b3.json. In particular,
monic-in-x numerator/denominator coefficient interpolation must not assume
that this lower-degree q=2 representation has the generic support. Such
normalization can itself be singular at a degree-dropping q value.

The independent generic run has now checked every adjoint residue and the
regular value over Q(q,x), and stored its completed adjoint check. It is
computing the lower endpoint forcing; generic Ore division remains pending.

For peripheral PChat unboiling, the current geometric objective is an
explicit left Ore row combination of actual transformed skein relations
whose result is (R*Hstored,0,...,0). Stored H guides that certificate search;
it is not supplied as an additional geometric relation. The completed
trace-on-empty column still has a nonzero y^6 coefficient,
-t^54*x^2+t^54-t^50. Its single reduced equation therefore does not isolate
the empty coordinate. Additional geometric equations are needed; this does
not require assuming that the whole longitude matrix must first be computed.
The H-guided row multipliers themselves remain unconstructed. If they give
R*H*C_actual=0, cancellation on the actual residual still needs its own
regularity/initial-data argument.

### 2026-10-11: symbolic-q CRT race and fixed-H peripheral unboiling

The generic 8_11 task 597a24279642dbfc29ddf7eb905dd99e864b8c9c47215e6605703d618451d20d
has finished all 41 adjoint coefficients, its generic adjoint check, and
the endpoint forcing. It remains running; generic homogenization/division
had not finished when this entry was written. Log: out/eight_eleven_unboil_exact.log.

twobridge/eight_eleven_symbolic_crt.py now performs division over F_p(q,x),
with q genuinely symbolic, and stores each complete division layer. The
new bulk parser avoids Sage's expression parser on expanded multi-megabyte
fractions. The two initial primes are 2147483647 and 2147483629. Their
homogenize-first tasks are 9a16553ea8942197e52724e65d7878b922efea4c91c4b5ddb2becd00d149d564
and 8e17c033f8caebf003bee2691a3d1919165a2e4198580b86aebbfb8dbabf07c7.
These workers were launched after the generic run had already been going
for about ninety minutes, so report both elapsed runtime and the actual
finish order when comparing them. Neither symbolic worker had yet finished
division at this checkpoint. The earlier q=2 and q=3 results remain fibers.

An alternative avoids first forming all 42 homogenized coefficients. Write
D=R0*A+S with A monic, ord(D)=40, ord(A)=13, ord(S)<13, and h=sigma(f)/f
for the forward-shifted endpoint forcing f. Then

    (E-h)D = ((E-h)R0+c)A  if and only if  (E-h)S=c*A,

where c=sigma(S_12), with missing remainder coefficients interpreted as zero.
The last check has just fourteen coefficients. Divide the resulting quotient
by sigma(D_40) to obtain the quotient for the MONIC homogenized operator.
This identity was tested over Q(q,x) with a nonzero remainder. New workers
reuse the immutable coefficient images but have independent division tasks:
6e142e9c3f029fde0f84d32d98b89cd9d397a5826f4bcc976634056050093f39
and e506b909ca8eecd5262002d2765fa4c3c91d083ba18f6ae143a2d0fba2d2628c.

twobridge/eight_eleven_crt_race.py watches these tasks, selects one image
per prime, reconstructs new quotient milestones, adds primes if necessary,
and performs the final exact generic Ore product check. It need not wait
for the generic run to store its expanded P: the check can use the adjoint
coefficients and forcing directly. Log: out/eight_eleven_crt_race.log.
Wang reconstruction is only a candidate until that final exact identity
passes. The tests cover noncommutative shifts, full checkpoint replay,
nonzero remainder, the inhomogeneous-first identity, coefficient CRT/Wang,
denominator-profile rejection, and rejection of unsafe parser syntax.

For 6_3, twobridge/six_three_classical_intertwiner.py fixes H revision 382
and solves for a classical embedding instead of rediscovering the scalar
operator. The independently evaluated trace-on-empty column and classical
slide relation determine the classical U action by multiplication in the
character ring. All five further specialized slide rows reduce to zero
modulo the degree-seven classical relation. This use of multiplication is
restricted to t=-1; it is not a quantum multiplication rule.

The resulting 28-by-24 fixed-H linear system over Q(s) has rank 20 and
augmented rank 20. An exact rational embedding exists and its generic-in-s
classical intertwining identity was checked. Receipt:
six_three_classical_intertwiner_e73f723f3cb3a27b.json. Bounded searches for
Laurent embeddings with exponents [-4,0], then [-4,4], both failed; see
receipts 2e2da2a8f16004d6 and 5296180f283b8d95. This rules out only those
ansatz spaces, not quantum unboiling. No quantum lift, zero-extension
boundary certificate, or actual C annihilation follows from this result.

The new fused U*y computation (task 5a3f927418137b6a84074b33d1da640c0310fde8e8ca6d694aaf55b6d9b492bb)
continues with immutable frontier checkpoints. It has completed pairings
through node 4:1 (peak 445833 fusion states). It is not a completed PChat.
The old stopped TL computation was not restarted.

The first symbolic-q prime choices exposed a backend limitation: Sage's
multivariate polynomial GCD over GF(p) is not implemented for p>2^29.
Ordinary fraction arithmetic catches this and can silently retain a/a
instead of 1. Consequently those 31-bit tasks are retained as historical
attempts, not canonical CRT images. They were stopped without touching the
generic job. The worker now rejects unsupported primes before doing work,
and serialization explicitly reduces fractions or fails. This restriction
is specific to this multivariate backend; it does not invalidate the earlier
univariate F_p(x) computations at q=2 or q=3.

A separate profiling improvement transports Ore shifts by the monomial map
(i,b)->(i+j*b,b), clearing a common q-power, instead of using Singular's
general polynomial-substitution routine. Replaying and shifting all 41
previously stored images took about nine seconds instead of about twelve
minutes. Positive and negative shifts and inverse transport were checked.

The supported-prime symbolic workers are now:
536870909: 67c5d5c72f838a15326cb99ce8ab69f49d8cd521ab50af8965a5c86ce4031bf5;
536870879: fb1fc2e3167d25e0bc167790fcdb129fd4b38007ff813d3bb7d7dee23e041b9b.
Logs: out/eight_eleven_symbolic_q_536870909.log and
out/eight_eleven_symbolic_q_536870879.log. The active coordinator log is
out/eight_eleven_crt_race_supported.log. It can stream final quotient
coefficients R_j, j>0, from completed inhomogeneous division steps:

    R_j=(sigma(R0_(j-1))-h*R0_j)/sigma(D_40).

R_0 waits for the final remainder. A separate streaming task records those
images and does not claim a verified result until its source worker has
checked the whole identity. A synthetic order-13/nonzero-remainder example
checks every descending suffix against the complete quotient, immutable
replay, and the final certificate requirement.

For the peripheral tangle, twenty-one certified projection candidates did
not reduce the peak number of open objects below 22. Exact triangle-removal
isotopies respecting the punctures and seven basis collars reduced the
selected diagram from 320 to 305 Morse events, but still left peak width 22.
Three independently completed Q(A) dual pairings agree exactly before and
after the isotopies. Receipts: six_three_morse_search_13fb64878ac01c43.json
and six_three_morse_search_b10ea598830b2354.json. This modest simplification
does not solve the fusion-width bottleneck or supply PChat unboiling.

### Four-object diagonal-core compression (same session)

There is a stronger replacement for carrying a j-colored y-core through
the entire peripheral tangle. At physical height z=1/2, the 6_3 longitude
meets the interior of the core in just two fundamental strands, together
with the two puncture objects. Every other slice point lies near y=0 or
y=2, outside the core's strip 1/4<y<7/4. The horizontal shear
x'=x+10(y-1) fixes the punctures and puts the four enclosed objects in one
consecutive block. Linear straightening of the sheared rectangular core
avoids every slice point; compile_morse records the exact rational checks.

Recouple that four-object block to its total channel d by three F moves.
The j-colored annular core then acts by

    S_j(lambda_d),  lambda_d=-(A^(2d+2)+A^(-2d-2)).

Undo the F moves. Inserting w^d instead of that eigenvalue during ONE
contraction produces a moment polynomial sum_d W_d*w^d. Consequently

    pairing(U S_j(y)) = sum_d W_d S_j(lambda_d)

for all j. For a prospective peripheral certificate, the needed weighted
COLUMN COMBINATION is evaluated as

    sum_j c_j pairing(U S_j(y))
      = sum_d W_d (sum_j c_j S_j(lambda_d)).

The meridian-dependent coefficients c_j are outside the peripheral action;
this formula does NOT identify U(sum_j c_j S_j(y)) with that column
combination. If stored-H unboiling finds weights annihilating some channels,
they can be discarded before undoing the F moves. The fixed-H quantum
certificate weights have not yet been found.

Implementation: fusion_block_loop.py and six_three_core_moments.py.
All mixed-color basis vectors in four test families pass exact forward /
inverse F checks. Polynomial moments agree with direct weighted F action.
An independently evaluated explicit COLOR-TWO core at punctures (0,0,0)
agrees with the diagonal-core answer. At points (a,b)=(0,0),(1,0),(1,1),(2,1),
the resulting color-zero answer agrees with the independently computed
generic U-on-empty polynomial, and color one agrees with the old explicit
colored-core contraction. These are exact Q(A) identities at dual pairing
points, not finite-color tests of a Jones recurrence.

Measured times for ALL SEVEN colored insertions in one contraction:
(0,0):4.26s; (1,0):25.26s; (1,1):71.68s; (2,1):212.75s.
The previous explicit COLOR-ONE contraction alone took approximately
53.10s at (1,0) and 118.69s at (1,1), from consecutive immutable pairing
completion timestamps. Different concurrent load is a timing limitation.
The new moment diagram has 236 events and peak 20 objects, versus 320
events / 22 objects previously. A larger exact comparison at (4,3) remains
running. Its completed reference color-one calculation took 840.90s.
Receipts: six_three_core_moments_b351cee37afe7ce7.json,
b9696d3518e5bfc5.json, 12b0159f1d183616.json, 2177891868b458bd.json.

The same certified four-object construction compiles for the stored 8_11
presentation b(27,17): 486 events, peak 24 objects, enclosed indices
[10,11,12,13]. No 8_11 quantum moment contraction or peripheral certificate
is claimed from that compilation alone. The construction provides a
concrete compressed evaluator for the H-guided weighted insertion; it has
not yet constructed PChat or established actual C/J annihilation.

The original running 6_3 fusion job is preserved. Its three exact source
files were recovered from Git by their recorded SHA256 values and pinned
under out/skein_sources/5a3f927418137b6a84074b33d1da640c0310fde8e8ca6d694aaf55b6d9b492bb.
This prevents the new optional loop marker from invalidating checkpoint
resumption. To resume that original task, run its pinned
six_three_fused_slide.py with PYTHONPATH pointing to the repo's twobridge
directory and the same side/color options; do not recompile its input with
the newer source hashes.

The supported-prime division workers have completed descending steps 27
and 26 (first prime also step 25). Streaming two primes reconstructs the
unit leading quotient coefficient, but the next coefficient reports MORE
PRIMES. A third supported-prime worker, p=536870869, is running under task
804295ecadf5f73b2d6d9580d11822e8b85ba7bd921982e778f1a34815fa5baa.
The coordinator now includes all three tasks; active log:
out/eight_eleven_crt_race_three_primes.log. The generic run still has not
stored its homogenized operator, and neither race participant has yet
completed generic factorization.

The larger moment comparison at (4,3) has now passed BOTH independent exact
pairing checks. Computing ALL SEVEN insertions together took 1238.33s
(20.64min), peak 157654 states. The old COLOR-ONE calculation alone took
840.90s (14.02min), peak 445833 states. Thus the larger moment run is not
faster in wall time than one old column; it computes seven columns' pairing
values in that time. A timing of all seven old colors was not performed.
Receipt: six_three_core_moments_38cdf5752548132a.json.

### A concrete H-guided order-six quantum candidate for 6_3

The classical Green search was changed to enforce the RIGHT factor H while
allowing a monic LEFT multiplier, rather than insisting that H itself have
a Laurent-polynomial current. With u=M^2, Z=u+u^-1-s-s^-1 and
lambda=(1-su)/(u-s)+(u-s)/(1-su), it checks

    (lambda I-U) * (Z R_vector)
      = (u-u^-1) [sum_i r_i Z^(ell-i)] [sum_j H_j Z^(4-j)] e0.

A support-eight odd Laurent current was found and verified EXACTLY over
Q(s,u), with left order ell=2 and monic left multiplier

    E^2 + 2s(s^2+1)/(s^2-1)^2 E + s^2/(s^2-1)^2.

This took 20.10s with finite-field rank filters followed by exact solving.
The filters exclude a support only when an augmented (n+1)-minor is nonzero
after a defined specialization; no existence claim is inferred from an
image. Receipt: six_three_classical_green_73c52db962847de5.json.
The earlier fixed-H/no-left-multiplier Laurent-current ansatz failed through
support 12; this is not a nonexistence theorem for unrestricted currents.

The multiplier has a UNIVERSAL quantum lift derived from the Newton kernel,
not obtained by replacing classical coefficients with guesses. Define

    a(s)=q*s+q^-1*s^-1,  Zop=a(s)+E^-1,  E*s=q*s*E.
    Rraw = E^2*(Zop^2-4)
         = 1 + [a(q*s)+a(q^2*s)] E + [a(q^2*s)^2-4] E^2.

Its monic q=1 specialization is exactly the classical multiplier above.
The quantum identity is checked with Ore multiplication. The kernel check
uses g(k)/g(k+2)=(z-a(q*s))(z-a(q^2*s)) and
g(k+1)/g(k+2)=z-a(q^2*s); the Rraw-weighted sum is exactly z^2-4.
Thus this multiplier implements clearing the meridian discriminant through
the inverse Newton transform. At q=1 its reversed polynomial is
(u-u^-1)^2/(s-s^-1)^2.

six_three_unboiling_candidate.py now stores the explicit order-six operator

    PChat_candidate = Rraw * Hstored

with the correct Ore shifts and H revision 382. Receipt:
six_three_PChat_unboiling_candidate_fcea76fa3538d7ba.json.
This is a CONCRETE TARGET for quantum peripheral unboiling, not an assertion
that it already belongs to the peripheral ideal. The quantum Green current
and its boundary verification remain unconstructed. The order-six candidate,
its exact universal multiplier, the classical support-eight current, and
the diagonal-core evaluator now provide specific inputs for that search.
Neither actual C nor actual Jones annihilation is claimed yet.

### 6_3: the proposed quantum multiplier fails the Laurent Green lift test

The request to prove peripheral membership of the explicit order-six
candidate was tested against the actual quantum diagrams. All six existing
long-running jobs were left running. No old stopped frontier was restarted.

`six_three_green_first_jet.py` computes the longitude matrix modulo
`(t+1)^2` from the nonabelian trace-word diagram evaluator, including the
surface framing and independently computed slide jets. Parallel-core
first-derivative identities produce the other columns at this order only;
this is not a replacement for their untruncated quantum evaluations.
The classical matrix agrees with the previously independently reconstructed
classical U. The first quantum derivative of the empty column agrees with
the independently reconstructed GENERIC quantum empty column. Direct
two-core longitude and slide evaluations also check the parallel-core
formula. Generic kernel-ratio differentiation independently checks the
forward/backward ratios and the meridian shift term.

For h=t+1, q=1+4h and v=1+2h, multiply the Green identity by v-v^-1.
Write its scaled current as S=Z_d R, with
Z_d=u+u^-1-q^(d+1)s-q^(-d-1)/s and d=6. The classical current R0 is the
stored classical monic-factor current multiplied by (s-s^-1)^2, matching
the RAW multiplier Rraw rather than its monic normalization. The verified
zeroth-order identity fixes R0. Let

    D = (kappa_minus_0+kappa_plus_0) I - U0,
    Z0 = u+u^-1-s-s^-1,
    Z1 = -4(d+1)(s-s^-1).

The unknown first derivative R1 must satisfy the explicit linear equation

    Z0 D R1 = T1 e0 - D Z1 R0
              - (kappa_minus_1+kappa_plus_1) Z0 R0
              - 4u(kappa_plus_0-kappa_minus_0) d_u(Z0 R0)
              + U1 Z0 R0.

Here T1 is the exact derivative of
(u-u^-1) sum_i P_i prod_(j=i+1)^d
(u+u^-1-q^(j+1)s-q^(-j-1)/s), with P=Rraw*Hstored. No annihilation flag,
Jones residual propagation, or sampled Jones values enter this equation.

The odd Laurent ansatz for R1 fails EXACTLY over Q(s) at supports 8 through
12. Receipt: `six_three_Green_first_jet_12648925fc019a03.json`.
Allowing arbitrary first-order corrections over Q(s) to the constant and
E coefficients of the LEFT order-two multiplier, fixing its leading
coefficient, also fails at supports 8 through 12. That second search is
bounded, not an unrestricted nonexistence result. Receipt:
`six_three_Green_first_jet_474601a158f33404.json`.

For the FIXED candidate, a stronger exact diagnostic avoids any support
cutoff. Specialize s=2 in the displayed linear equation and solve its 7x7
system over Q(u). The matrix has nonzero determinant and the unique
solution has nonmonomial reduced denominators in ALL SEVEN coordinates.
They contain u-1, u+1 and the reciprocal degree-eight factor

    u^8-10u^7+(167/4)u^6-(375/4)u^5+(985/8)u^4
       -(375/4)u^3+(167/4)u^2-10u+1.

Since the matrix is invertible at s=2 over Q(u), the generic unique
rational solution is regular in s there. If it were a finite Laurent
polynomial in u over Q(s), each of its coefficients would be regular at
s=2 and its specialization would be Laurent too. Thus NO increase of
Laurent support can repair this first derivative for the fixed candidate.
The self-contained receipt stores the specialized matrix, target, unique
solution and determinant:
`six_three_Green_first_jet_1d76b100efe2163f.json`. Its predecessor
`six_three_Green_first_jet_e52bc7d696683bd7.json` is retained unchanged.
Exact replay verifies the linear identity, invertibility, all seven
denominators, and rejection of a corrupted current. Command:

    sage -python twobridge/test_six_three_green_first_jet.py \
      aj/data/six_three_Green_first_jet_1d76b100efe2163f.json

This is an obstruction to a REGULAR LAURENT GREEN CURRENT of the proposed
form. It does NOT prove nonmembership in an unrestricted peripheral ideal,
does not exclude rational-meridian currents or other certificates, and
does not disprove annihilation of actual C. It does show that the earlier
universal Newton multiplier identity and classical Green certificate do
not supply the missing quantum Laurent current for this fixed candidate.
Peripheral membership and actual all-index C/J annihilation remain unproved.

### Continuing unboiling: pole clearing and genuine quantum finite-field data

The fixed order-six obstruction does not stop H-guided unboiling. Construct
P0=Rraw*Hstored and take its ORE square P0^2, of order twelve. Its right
factor is still the same immutable stored H (revision 382), since
P0^2=(P0*Rraw)*H. The reciprocal classical multiplier of P0 contains both
the meridian discriminant and the degree-eight factor found in the rational
first-derivative denominator. Thus left multiplication, rather than a
larger Laurent ansatz for the fixed P0, is the appropriate next test.

`six_three_green_pole_clear.py` constructs the Ore square and solves its
current over Q(s). Dividing odd expressions by u-u^-1 and descending the
remaining reciprocal Laurent polynomials to z=u+u^-1 reduces the system
to 182 equations in 105 unknowns. It FOUND and verified an exact first
quantum derivative of the current, of reciprocal degree 13, for ALL s,u.
Runtime was 152.75 seconds. Receipt:
`six_three_Green_pole_clear_6b5957243b2e14de.json`.
`test_six_three_green_pole_clear.py` replays the complete rational identity,
rejects a corrupted current, and checks the literal Ore coefficient identity
P0^2=(P0 Rraw)H against the stored H and immutable candidate inputs.
This repairs the FIRST-ORDER obstruction; it is not an untruncated proof.

For untruncated quantum data, `six_three_modular_moments.py` specializes the
KL recoupling rules in its OWN process to GF(1000003), A=2. It uses the same
certified four-object core diagram and computes all seven insertions together.
The (a,b)=(4,3) benchmark took 10.68 seconds and agreed with ALL SEVEN
independent Q(A) pairing values after specialization. The corresponding
exact run had taken 1238.33 seconds. This is a timing at one parameter,
not a claim of a generic identity. Each field/parameter/node/source design,
full frontier, and completion is a distinct immutable task; exact-worker
globals and checkpoints are unaffected. Projector denominator guards are
checked explicitly before each contraction.

`six_three_modular_trace.py` is computing the full 190-node triangular grid
for total degree at most 18, with the smaller certified bound 12+j for
colored column j. It then converts colored insertions to ordinary ones,
reduces using the twelve independent left/right slide inputs, and restores
the longitude surface framing. Task:
`ccb8d10e4ec92b7f47be1016e38b6c4384b2651abc603d7524f5393f0f1f0dcc`.
Log: `out/six_three_modular_trace.log`. Whole degree-18 coordinate
interpolation and the colored/ordinary change of basis pass independent
synthetic polynomial checks with input corruption rejection. A separate
whole-empty-column check compares the first 91 geometric nodes with the
independently computed GENERIC unreduced U-on-empty polynomial.

Two H-guided consumers wait for the complete geometric trace:

* `six_three_modular_green.py` fixes H and solves simultaneously for a LEFT
  multiplier and a finite-support Green current, using q=A^-4 genuinely
  different from 1. The whole rational identity is checked over GF(p)(s,u),
  all scalar denominators are cleared, and both upper support edge zeros
  are checked. Its coefficient equations descend to z=u+u^-1; defined
  finite-field rank filters reject only via nonzero augmented minors.
  The engine recovers and independently replays the known figure-eight
  quantum Green certificate and rejects a changed operator.
  Log: `out/six_three_modular_green.log`.
* `six_three_modular_newton.py` instead seeks a rational embedding into the
  U-only Newton system with stored H fixed, checks the complete rational s
  equation, and verifies zero-extension boundaries against independent
  scalar and ambient initial data. Its boundary checker reproduces the
  previously certified 5_2 example and rejects corrupted initial data.
  Log: `out/six_three_modular_newton.log`.

Neither one field value, a Taylor jet, nor a stabilized reconstruction is
being treated as a generic quantum peripheral certificate. A successful
modular certificate will still need exact generic reconstruction and
geometric identity verification before an all-q or actual-C claim.

The five 8_11 jobs were left running. The original 6_3 exact U*y job stopped
itself at its 500000-state guard, saving node 6:1, layer 70, with 504035
states. After checking the checkpoint and host memory, it was resumed from
the PINNED original source under the SAME task with a 600000-state guard.
The guard change and reason are recorded as an append-only event. New log:
`out/six_three_fused_U1_guard600k.log`. No old stopped TL task was resumed.

### Complete quantum slide reduction for the modular unboiling route

The genuine quantum U insertion has total degree 12 before adding its
annular core color. The seven colors therefore reach degree 18. The six
previous generic slide rows only cover y-degrees 7 through 12; reducing
all seven columns requires slide insertions 0 through 11. The original
modular trace driver had omitted these higher rows. Its geometric node
work remains valid and is reused by the corrected completion driver.

`six_three_modular_slides.py` evaluates the two-object annular slide core
by one F move, its channel eigenvalue, and the inverse F move. Both
slide diagrams have peak width 12. At A=2 in GF(1000003), all twelve
insertions on both sides were reconstructed from their cut bounds. The
first six on each side agree as WHOLE polynomials with the independently
computed generic exact slide data. All twelve difference rows have the
required scalar unit pivot in degrees 7 through 18. The constant-loop
F/inverse-F identity also passes exhaustive small-channel checks.

Receipt: `aj/data/six_three_modular_slides_053f257fd90c57dd.json`.
Test: `twobridge/test_modular_slides.py`.

`six_three_modular_complete_trace.py` binds this full slide certificate,
reuses the 190 immutable U moment tasks, and performs the complete
reduction. A waiting completion process starts after the original grid
worker exits, avoiding duplicate node contractions. A separate dispatcher
then starts both H-guided certificate searches on the completed trace.
Logs: `out/six_three_modular_complete_trace.log`,
`out/six_three_modular_certificate_dispatch.log`, and
`out/six_three_modular_{green,newton}_complete.log`.
The earlier idle consumers tied to the incomplete trace are allowed to
exit with its missing-row error; the original 8_11 jobs and exact 6_3
frontier continue unchanged. No generic identity follows from this single
finite-field parameter.

`verify_modular_green.py` independently replays the literal left multiple
of stored H, the full rational current equation, and its support zeros.
Its test uses the independent 4_1 quantum geometry and rejects changes to
each of the operator, left multiplier, and current coefficient lists.
This verifier does not call the search engine. It does not upgrade a
finite-field parameter identity to a generic proof.

The full modular geometric U trace completed successfully with all 190
coordinate nodes, seven columns, and the twelve independent slide rows:
`aj/data/six_three_modular_complete_trace_ec7fb0c89dcc7b2d.json`, task
`788559283baf37a21fe419ad3f7108ef5bd8f0d8087529646df02f4af93b64b4`.
Its entries have maximum z-degree 10. All geometric moments are reused
without rerunning contractions by the corrected trace reduction.

The first full-quantum Green search found no certificate for left
multiplier orders 0..8 and reciprocal current basis degrees 0..15
(search parameter max_degree=16). Receipt:
`aj/data/six_three_modular_Green_1ce142f9d34b52ce.json`. Each tested family
was excluded by the defined-specialization augmented-minor criterion;
this is not an unrestricted nonexistence result. A new immutable search
extends left order to 16 and the current basis to degree 31, log
`out/six_three_modular_green_extended.log`. This varies the left multiple
as well as the current; it does not retry the obstructed fixed candidate
by merely increasing Laurent support. The rational Newton embedding
search continues separately.

The modular Newton embedding search also completed without an embedding
in its six selected denominator families and Laurent s supports [-12,0].
Receipt: `aj/data/six_three_modular_Newton_b423465a4f4a7ec4.json`.
This does not exclude other rational denominator/support families.
At this reporting point the extended full-quantum Green search remains
active, together with all five original 8_11 jobs and the resumed exact
6_3 U*y job. The order-12 square remains a certified first-jet seed only;
generic peripheral membership remains unproved.

### Directly certify the H-unboiled Jones operator on empty for 6_3

The target is the fixed order-12 operator in
`aj/data/six_three_unboil_8e74e05bc0437ba5.json`, constructed from stored H.
It must annihilate the actual empty skein under the normalized oriented
longitude action. A recurrence-defined Jstar is not used as geometric input.
No equality PChat=H or minimality claim is needed for this membership target.

New `six_three_direct_unboiled.py` performs skew Horner on combined weighted
S_j(y) insertions and independently computed slide rows. It does not read
or assemble a longitude matrix. The previous modular U receipt supplies
ONLY hashes of its geometric moment tasks, never its matrix entries.
Missing second-slope V moments are computed by `six_three_V_moments.py`.
The U and V diagrams share their first 60 instructions; the saved layer-40
U frontier is reused after verifying literal instruction prefix, field,
puncture labels and all contraction-rule source hashes. This is reuse of
geometric fusion work, not reuse of a Jones recurrence or color prefix.
The V curve has odd meridian parity, so divide pairings by the meridian
trace before reconstructing a polynomial in x^2,y, then restore that trace.
Normalizations are q=t^-4 and the unboiled operator variable x=M^2 (no
extra q^-1, which applies only to the stored-A database convention).

`six_three_exact_direct.py` separately runs the same prescribed-expression
reduction over Q(t,M), evaluating only requested colored kernels with local
6j/JW fusion and formal relative outputs. Existing exact U0 and slide rows
are reused. Missing slide insertions are computed independently as colored
kernels and converted by the triangular annular basis; they are not formed
by multiplying a quotient relation by y. Every Horner step and kernel is
stored append-only. The first generic V0 frontier reached its state guard
and saved its complete frontier. `six_three_exact_V0.py` supplies the same
uncolored kernel with the existing integer-polynomial contraction engine,
including Reidemeister simplification. This avoids rational coefficient
normalization overhead for the uncolored kernel.

The initial generic operator transport was replaced by whole-polynomial
substitution, reducing all thirteen coefficient transports to 5.02 seconds.
The old unproductive transport attempt is preserved as task 57724e... with
an append-only optimization event and source commit 4944976a. The continuing
exact task is f60061ed983d36beb0b5d0b06367e04f949ebea17419eb33d6c004efef41e8ed.
The guard change to `relative_fusion.evaluate` preserves a complete frontier
before stopping and is optional; existing callers retain their behavior.

Tests passed: direct Horner reproduces the independent 4_1 fusion receipt
and detects coefficient corruption; a guarded generic fusion contraction
resumes to exactly the unguarded polynomial and statistics. Rational
substitution tests cover inverse q/x powers and all actual P12 coefficients.
Logs: `out/six_three_direct_unboiled.log`,
`out/six_three_exact_direct_bulk.log`, `out/six_three_exact_V0.log`,
`out/test_six_three_direct_horner.log`, `out/test_relative_fusion_guard.log`.
No generic 6_3 empty-skein identity or actual-J annihilation has yet been
claimed. The original six long-running jobs remain untouched.

For V0 the integer engine saved its complete frontier at layer 97 with
369020 states and 18910296 terms, and at layer 99 with 592246 states and
30101398 terms. Resumes preserve the native task and its immutable chunks.
The production term allowance is now 500000000 with an independent 4 GiB
memory guard, after checking host memory; this avoids treating a term cap
as a mathematical obstruction. Log: `out/six_three_exact_V0_guard4g.log`.
A waiting exact-Horner consumer resumes automatically when V0 is published.
A connected-complement order search reproduced the existing native order
exactly (task b7faf859...), so its duplicate consumer was stopped with an
append-only event; it did not restart or replace the native calculation.

The optional two-sided fusion optimization has also been implemented:
`fusion_bilinear.py` uses the exact pivotal Gram factor
prod theta(previous,color,total)/Delta(total). Scalar forward and backward
contractions meet at the annular core; only there is the core polynomial
inserted and paired. Local mixed-color cup/cap and braid transpose equations
pass, and all seven V insertions at punctures (4,4,6) agree exactly with the
independent one-direction finite-field contraction. Benchmark 9.15 seconds
versus 10.64 seconds: a modest gain, so the main run remains unchanged.
Receipt: `aj/data/six_three_bilinear_moments_edee08423980ff76.json`.
A separate fresh contraction also verifies that the reused U layer-40
checkpoint gives all seven V outputs exactly, not just a scalar closure.

The first actual prescribed Horner step is now computed from the 91 completed
color-zero coordinate nodes and independent slides:
`aj/data/six_three_direct_first_step_65c0962ab2434ea3.json`.
It has all seven output coordinates nonzero. Thus the next step genuinely
requires all seven core colors; direct Horner avoids matrix assembly, but
for this operator does not avoid those geometric inputs. The fused moment
contraction computes all seven colors together. No conclusion about the
final twelve-step residual follows from this intermediate nonzero vector.

The exact V0 frontier progressed to layer 115, 1409912 states and 90570892
terms, where its 4 GiB guard saved the complete checkpoint and stopped.
After checking roughly 12.15 GiB baseline process RSS and 9 GiB free plus
inactive memory, it resumed under a bounded 6 GiB guard. The append-only
native-task event records the change. Log: `out/six_three_exact_V0_guard6g.log`.

`verify_six_three_direct.py` will independently compute the forward orbit
E^i empty and sum the literal prescribed coefficients, then compare with
the producer's reverse Horner result and the independently computed early
first step. It constructs no matrix and binds its own source and prepared
geometric inputs. Its waiting consumer starts when the full modular
receipt appears. Scope remains one finite-field parameter, not all q.


### 2026-10-11: retain symbolic t for prime CRT; completed direct diagnostics

The user corrected the reconstruction strategy: the t=2 calculation is a
fiber diagnostic and cannot supply a symbolic-t certificate by prime CRT
alone. The certificate target is stored H acting on the inverse-Habiro
cyclic object, with t symbolic. H must not be applied to the ordinary Jones
longitude action as though these were the same action.

New symbolic_prime_fusion.py base-changes the EXISTING local 6j/JW relative
fusion evaluator to GF(p)(A)[x,xprime,y], with A indeterminate. It separates
immutable tasks by prime, geometry and source hashes; guards save complete
frontiers. A single-threaded coefficient-parent context restores QQ parents
and clears affected caches on success or error. The test compares the WHOLE
mixed-color (1,2) trefoil relative polynomial against exact QQ(A) base change,
checks guarded resumption and idempotence, and checks A^p != A. This is a
working symbolic-parameter geometric kernel backend, NOT yet the transformed
H-empty reduction or its certificate. No symbolic-prime H worker is claimed.

Our existing Recon/Wang.lean proves bounded rational reconstruction and
uniqueness: for numerator height N and denominator height D, 2*N*D < modulus
suffices. For the final identity, use a justified support/height bound after
clearing denominators, or reconstruct a certificate and verify it exactly.
A small Wang reconstruction or stabilized zero residue by itself is not a
proof that an unbounded characteristic-zero residual vanishes. Preserve the
Ore twist q=t^-4 in every image; do not evaluate t or the meridian variable.

The prior fixed P12 direct calculation did complete over GF(1000003)(M)
at t=2: all seven residual coordinates are zero, receipt
six_three_direct_unboiled_8c5db0485250204f.json. Independent forward-orbit
replay agrees with skew Horner and the literal source operator. The exact
QQ(M) classical
identity also vanishes, receipt
six_three_direct_classical_check_09c774075ef92d4a.json. Its first quantum
jet vanishes modulo (t+1)^2 over QQ(M), receipt
six_three_direct_jet_cf2753f759ea092c.json. None proves all-q membership.
The first auxiliary classical attempt accidentally used Python negative
powers of -1, producing floats; it was interrupted and replaced by exact
QQ(-1) powers and grouped substitution before the successful exact check.

The exact V0 worker saved layer 120/174 with 2639185 states and 187868692
terms, then stopped at its 6 GiB memory guard. Its complete frontier remains
in the append-only store. No further memory increase was made. At this turn's
process audit the six earlier long-running workers were absent; all six
were relaunched detached from their original checkpoints with the same
source identities (including the pinned U1 worker), and the three original
symbolic-q prime task source hashes were checked before resumption. Their
launch PIDs/logs are recorded in out/symbolic_prime_resume_*.json. Do not
misreport the guarded V0 worker as currently running.


### 2026-10-12: stored H certificates for the small knots, symbolic t

The user explicitly stopped the exact 6_3 U1 fusion worker. PID 32114
received SIGINT, exited, and an append-only user_stop event records the
67 saved pairings. It must remain stopped without a new user instruction.

For the new request (4_1, 5_1, 5_2), the existing exact U-only Newton
certificates for 4_1 and 5_2 were replayed with guarded inputs. Both pass.
New check_small_stored_H.py also reads the actual stored operators (revisions
333 and 339), checks coefficient equality up to the leading unit, rebuilds
U from the independent diagram inputs, and applies NewtonTraceSystem.certify
with the exact rational embedding, orbit regularity and zero-extension
boundaries. Corrupting the stored constant coefficient fails the identity.
Receipts: stored_H_4_1_symbolic_854f512a4fb57b81.json and
stored_H_5_2_symbolic_6b4869dd587b2900.json. These are exact over QQ(t,s),
with q=t^-4; no t=2 specialization or numerical color prefix is used.
They establish H in Ann(actual C) by the unique inverse-Habiro trace-system
solution, NOT literal H membership in the ordinary boundary quantum torus.

New cinquefoil_c_trace_solution.py computes 5_1's independent geometric U
inputs with colored JW/6j relative fusion, independent slide insertions,
and surface framing. Its planned final verification fixes handedness by
an independently computed torus Jones polynomial, then checks stored H
revision 331 with a rational Newton embedding, support regularity, finite
boundary equations and ambient initial vector. This worker is currently
running; its result is not yet claimed. Its source is committed before any
subsequent change so the immutable computation can be replayed faithfully.


### 2026-10-12: enforce the actual initial vector during intertwiner search

The first 5_1 algebraic intertwiner satisfied the generic rational equation
but its specialization at s=1 could not carry the independently determined
scalar seed to (1,delta,delta^2). It was rejected, not exported as a proof.
The independent positive two-strand torus diagram gives
C0=1 and C1=-q^5-q^3-q^2. Checking a few additional colored Jones values
was a diagnostic only; it was NOT used as an all-index annihilation argument.

NewtonTraceSystem.find now accepts an independently supplied ambient initial
vector and scalar seed. It appends F(1)*seed=initial AND every required
zero-extension boundary equation to the SAME exact linear system as the
symbolic intertwining identity. It validates dimensions/first coordinates
and independently checks the returned constraints. The new production
find_certified entry point REQUIRES initial and seed, then additionally
runs certify for orbit regularity, all boundaries and initial-state recovery.
The old unconstrained find remains an explicitly documented algebraic
candidate search. cinquefoil_c_trace_solution.py uses find_certified.

The new constrained-search test reproduces the known exact 4_1 and 5_2
embeddings, checks their initial vectors and all boundary indices, and rejects
wrong ambient vectors despite the generic intertwiner equation being unchanged.
Log: out/test_newton_initial_constraints.log. Existing generic Ore-power,
5_2 intertwiner and orbit-singularity tests also passed after the extension.

The 5_1 constrained Laurent search with supports [-d,0], d=0,...,6, found no
compatible embedding (log out/cinquefoil_C_trace_solution_seeded.log).
This is a bounded search failure, not a theorem that no rational certificate
exists and not a disproof of stored H. Its fusion kernels are complete and
saved. No 5_1 H-annihilation certificate is claimed at this stage. Automating
initial-state compatibility guarantees acceptance is checked; it cannot force
an admissible embedding to exist in an insufficient search family.


### 2026-10-12: exact left-multiple certificate for stored H of 5_1

The user requested recording the stronger-embedding mistake in MISTAKES.md
and checking H*empty=0 OR R*H*empty=0. The correction is recorded in section 7
of MISTAKES.md. The direct geometric Green search was preserved, including
its bounded exclusions for left orders 0..8 and current degrees 1..14. It
was not treated as a nonexistence theorem. The correct finite-state route
now constructs R directly, without first constructing a scalar P_C.

From the independently fused trace U(z), write the exact inverse-Habiro
system beta(s) Cvec(k+1)+lambda(s) Cvec(k)=sum_j U_j^T Z^j Cvec(k), where
Z=a(s)+E^-1 and a=q*s+q^-1/s. Let m=deg_z(U). Use this equation at k+m to
express Cvec(k+m+1) in terms of Cvec(k),...,Cvec(k+m). This gives a FORWARD
state W(k+1)=T(q^k)W(k) of dimension r*(m+1); no negative index or initial
embedding appears. For 5_1, r=3, m=6, so the state rank is 21.

Let e observe the first coordinate of Cvec(k). Form h=sum_i H_i E^i e.
Then h W(k)=(H C)(k). The d+1 rows h,E h,...,E^d h must be dependent for
d<=21, because E acts on rows by row -> sigma(row)*T. This directly
produces a nonzero R with R H e=0. It is valid for ALL solutions of the
geometric trace system, hence the actual empty-skein vector, irrespective
of whether H alone has a compatible rational embedding.

cinquefoil_H_cyclic.py completed the characteristic-zero calculation and
verified an order-15 multiplier R, giving the order-17 operator R*Hstored
(revision 331). Receipt: cinquefoil_H_cyclic_d4eb593f5516afdd.json. Both t
and s remain indeterminate over QQ(t,s), q=t^-4. All scalar coefficients
of R were cleared of denominators. The final operator was independently
applied to the observation row and its exact residual is zero. The raw H
row is nonzero in this larger forward-state module; that does NOT disprove
H annihilation on the particular actual empty-skein solution.

The normalized Krylov rows and scales are saved immutably at task
6609c35f19214df958dac55cbcf810b0ac247dee64fda8727d5232d1acf7acfa.
Defined finite-field images were used only to prove independence of earlier
rows. The dependence and final identity were checked over QQ(t,s).
The exact generic solve won the auxiliary symbolic-prime/Bareiss race;
those two NEW redundant workers were interrupted after preserving sources
and saved input/orbit work. Original 8_11 workers were not stopped; the
user-stopped exact 6_3 worker remains stopped.

verify_cinquefoil_H_cyclic.py is replaying the certificate: rebuild U from
its saved independent geometric inputs, expand the ORIGINAL Newton equation
at k+m directly on free vector coordinates to check T, verify the Ore
product R*H and final row identity, and prove every coefficient denominator
is nonzero on s=t^(-4k), k>=0, using finite support collision certificates.
The producer's exact identity has completed; this independent replay is
still running at the time of this entry. No minimality or Lean proof is
claimed, and no cancellation of R is used.

Independent replay completed successfully on 2026-10-12. Receipt:
cinquefoil_H_cyclic_verified_d94fbbb618c5322f.json. It rebuilt the geometric
inputs, matched the transition against the original Newton equation, checked
the exact Ore product and zero observation row, proved all-index orbit
regularity, and rejected a deliberately corrupted operator. Thus the
order-15 left multiplier gives R Hstored empty=0 (product order 17) over
QQ(t,s), with t symbolic. Hstored empty=0 alone remains unproved.

2026-10-12 follow-up: the leading coefficient of the order-15 multiplier
R is nonzero at every s=t^(-4k), k>=0. Applied orbit_nonzero to its numerator
over QQ(t)[s]; fixed monomial [1552,6], candidate collision indices 0..32,
all checked exactly and nonzero. Its denominator is 1. Thus if
d(k)=(Hstored C)(k), the certified relation R d=0 and the exact initial
checks d(0)=...=d(14)=0 establish Hstored in Ann C by forward induction.
The user reports that the existing exact checks extend well beyond this
prefix; this follow-up did not independently replay those checks.

### 2026-10-12: automate geometric residual certification through stored A

The user requested one reusable procedure and regressions on 3_1, 4_1,
5_1, and 5_2, ending with stored A in Ann J. New annihilation_trace.py
implements the knot-independent finite forward trace system and exact
residual orbit dependence. annihilation_inputs.py replays small-knot
geometric U data and provides generic symbolic relative-fusion input
generation for supplied two-bridge presentations. General knots can supply
a finite trace manifest; identification of external geometry remains an
explicit input assumption, not an automatically proved all-knot theorem.

certify_stored_annihilation.py checks R H on the full forward module,
proves all-index regularity, and computes the actual required H C initials
from the original zero-extended trace equation without using H. It then
constructs and independently checks a generic Habiro adjoint, keeps lower
endpoints and justifies upper endpoint cancellation, and transports to P
in Ann(actual J). Exact Ore division by the stored A is followed by a
second residual recurrence and independently computed finite initial
residuals. Database A uses F(n)=J(n+1), so its Q is x/q.

The 3_1 and 4_1 regressions and independent replays have completed.
Their H multipliers have orders 7 and 8, and Jones left quotients have
orders 1 and 0. The 5_1 producer also completed: H multiplier order 15,
Jones left quotient order 3, and the actual initials of both residuals
are exactly zero. Its independent replay is in progress. The 5_2 run
saved all orbits through a candidate dependence at order 14. Its generic
field kernel is expensive, so annihilation_saved_orbits.py also tries a
polynomial Bareiss solve on coordinate rows selected by a defined image;
the answer must satisfy every original exact coordinate.

The initial mutation test accidentally replaced an already-zero multiplier
coefficient by zero, making no mutation. Corrected tests add 1 instead.
The corrected independent replay rejects altered multiplier coefficients,
initial residuals, Habiro endpoint data, and Jones quotient coefficients.
No production certificate depended on that test setup mistake.

regress_stored_annihilation.py runs all producers and independent replays
and exports a combined immutable regression receipt. ANNIHILATION.md records
the algorithm, exact mathematical obligations, input interface, supported
geometric generation, and current limitations. All source versions are
committed; saved tasks are content-addressed and append-only. No stopped
6_3 worker was restarted and the original 8_11 jobs remain running.

### 2026-10-12: reconstruct residual multipliers from saved orbits by CRT

The user pointed out that the saved H-empty orbit allows CRT recovery of R.
The generic 5_2 field kernel was killed during its dependence solve; all
rows 0..14 remain immutable. Alternative exact Bareiss workers reuse them.
An exact basis gauge c_i=t^(2i)c'_i descends every detected orbit monomial
to u=t^4, with explicit row scale corrections. This is checked from the
monomials, not presumed.

annihilation_orbit_crt.py solves the dependence over GF(p)(u,s), with both
variables symbolic, normalizes the last kernel coefficient to 1, verifies
all coordinates, and persists coefficient images. It uses the existing
ore_crt_division.py CRT/Wang routines, including reduced monic denominator
normalization and invertible-denominator checks. Characteristic-zero
candidates must satisfy the exact descended polynomial identity and the
original QQ(t,s) orbit identity. A height bound is not needed to ACCEPT
a candidate that passes those exact identities.

The trefoil CRT regression passed using two primes, including immutable
reuse, duplicate-prime rejection, and rejection of consistently corrupted
modular candidates by exact replay. For 5_2 the symbolic field solves
finished at primes 536870909, 536870879 and 536870849. All fifteen
coefficient candidates have reconstructed; the exact final replay is
currently running. No generic 5_2 success is claimed at this entry.

### 2026-10-12: exact 5_2 reconstruction and independent software audit

The three symbolic prime images yielded an exact order-14 residual multiplier
for 5_2. The original final producer completed and emitted
stored_A_5_2_geometric_e3e2eee9c59c6654.json, with Jones quotient order 2.
The user requested an independent computer-science audit against git history,
CRT development standards, immutable persistence and performance. The audit
found: exceptional-first-prime poisoning of CRT normalization, ignored built-in
presentation overrides, pre-verification singleton witness bindings, replay
using the current preferred operator instead of pinned historical revisions,
redundant rational-orbit rebuilding, generic known-divisor division despite
existing symbolic CRT/Wang machinery, an unused terminal observation shift,
incomplete stage resumption, and incomplete provenance/source bindings.

The fixes introduce polynomial orbit-chain verification (initial observation,
every semilinear transition, and exact dependence), symbolic CRT/Wang Ore
division with exact quotient-plus-remainder identity, compatible modular-image
cohorts, witness-specific task identities and checked bindings, pinned operator
revision replay, and a conservative full local-source/backend manifest with
preserved source bytes. Existing historical work is reused only as untrusted
witness input and checked again. Completed verification stages and modular
division steps are immutable resumable milestones.

Geometric scope is now explicit: cached diagram kernel identification remains
an input assumption, while slide reduction and downstream algebra are replayed.
The upper-endpoint lemma now checks the Newton factorization and center root
and every required index/pole-separation inequality. These are Sage algebraic
certificates; no Lean minimality claim is added.

A fresh complete trefoil automatic run passed without stubbing the final
certifier, including independent replay, an invalid witness followed by a
separate valid witness, another valid scalar multiple, pinned-revision replay,
and idempotent restarts. Targeted tests reject corrupted orbit initial rows,
links and dependence, conflicting presentations, and incorrect endpoint bounds;
they cover exceptional-first-prime cohorts, nonzero CRT remainders, checkpoints,
and pinned historical operator loading. The four-knot v2 regression and a
follow-up independent audit are running at this entry.

The follow-up audit found no new certificate-acceptance bug. Its remaining
restart-efficiency findings were also repaired: fallback orbit rows resume
from their own namespace, source preservation skips existing snapshots, and
historical witnesses are iterated after rejection. Integration tests now force
an exceptional first normalization through the complete automatic driver and
simulate interruption within orbit construction and modular division.

The 5_2 polynomial orbit binding, all fourteen links, and dependence checked
in approximately 38 seconds. Its subsequent leading-coefficient regularity
check exposed expensive rational-function additions at collision indices.
orbit_nonzero now accumulates coefficients by Laurent exponent instead; this
is the same exact support proof, avoiding repeated gcds. A direct-arithmetic
reference test passed for positive/negative shifts, negative exponents, rational
coefficients, known zeros and a 500-monomial collision. Full source bindings
correctly rejected replay of a producer from an earlier intermediate source
version; those receipts and completed rows remain preserved for reuse as hints.

All four producers and independent replays completed on the sparse-regularity
version (aggregate ecc6ef0f1641d9f9); the 5_2 producer took about 34 seconds
from task creation, with regularity completed about two seconds after orbit
dependence. The old intermediate-source regression was interrupted after its
checkpoints were saved; the two original 8_11 workers remain untouched.

A final termination review found that changing primes cannot fix fixed
parameter probes lying identically on rank-drop loci. The modular worker now
selects pivots symbolically in GF(p)(u,s) when probes have insufficient rank.
If a rank-order selected subsystem's one-dimensional kernel has a nonzero
full residual, the full columns are independent and the driver advances the
orbit instead of retrying primes forever. Undefined modular coefficients are
rejected as bad primes and undefined diagnostic probes certify nothing.
Tests passed with all fixed probes singular, order-zero independence,
underestimated sampled rank and non-t^4 descent. These discovery-stage changes
require one final source-bound replay; earlier receipts remain preserved.

### 2026-10-12: audited fixes completed and all four final regressions passed

Final-source aggregate receipt:
aj/data/four_knot_stored_A_regression_2f379dcf97d33387.json.
All four producers and independent algebraic replays passed:

- 3_1: stored A revision 335, H multiplier order 7, Jones quotient order 1.
- 4_1: stored A revision 336, H multiplier order 8, Jones quotient order 0.
- 5_1: stored A revision 334, H multiplier order 15, Jones quotient order 3.
- 5_2: stored A revision 342, H multiplier order 14, Jones quotient order 2.

The independent audit reviewed the primary fixes, resumption refinements,
sparse regularity proof and modular rank-termination repair, and found no
additional correctness concern. Audit findings and corrective lessons are
recorded above and in MISTAKES.md. The final tests cover complete fresh
automatic CRT certification without a final-checker stub, independent replay,
mutation rejection, alternate valid and invalid witness isolation, exceptional
normalization cohorts, undefined primes, singular probes, non-t^4 fallback,
interrupted orbit/division resumption, historical revisions and source binding.

The conclusion remains an exact all-index algebraic certificate relative to
the identified cached geometric kernel inputs; independent diagram evaluation
and Lean formalization are not newly established by this software repair.
The original 8_11 generic and CRT workers were left running throughout.

An immediate repeated four-knot run reused checked results and emitted the
identical aggregate receipt 2f379dcf97d33387, confirming idempotent resumption
without repeating modular reconstruction or certificate replay.


### 2026-10-12: stop 6_3; launch audited 8_11 pipeline

At the user's instruction, all 6_3 work is stopped. Process and scheduler
inspection found no active 6_3 worker or matching scheduled run; none was
restarted. Existing 8_11 generic and symbolic CRT workers remain running.

Launched the audited automatic stored-annihilation pipeline for 8_11 using
verified geometric presentation b(27,17), at 2026-10-12 07:08:32 UTC.
The mirror of the standard SnapPy braid matches the independently cached
ordinary Jones polynomial J_2 exactly; the standard braid does not. This
fixes handedness without consulting stored H or A. Stored operator inputs
are H revision 397 (order 16) and A revision 401 (order 13).

Launch receipt: out/stored_annihilation_811_launch_20261012T070832Z.json.
Log: out/stored_annihilation_811_audited_20261012T070832Z.log.
Wrapper PID 25394, initial worker PID 25396. The worker has begun U-only
relative fusion at U_0, task
759fb42ee1495ee5516b9f582ec1345fb383f8d286065a9234c7c0f477646976.
No complete generic trace input was cached. Geometry must finish before
residual-orbit CRT, Habiro transport and stored-A division/certification.
This launch is not a completed certificate. Immutable kernel/frontier
checkpoints use the existing append-only skein database.


### 2026-10-12: soundness review — residual singularities and clarified assumptions

The independent mathematical soundness reviewer confirmed that the current
algebraic certificate chain is sound given correct geometric U inputs. In
particular, it does not cancel left factors. The reviewer accepted the following
correction to review item 6: nonvanishing of the leading coefficient of stored
H is unnecessary. The current extra check is an algorithmic rejection condition,
not a false-acceptance flaw. The extension below is mathematically justified;
it has NOT yet been implemented by this notes update.

Let D(k) = (H C)(k), and let the certified residual-orbit identity give R D = 0,
where R = sum_{i=0}^r a_i(t,s) E^i, a_r != 0, E s = q s E,
q = t^(-4), and s acts at index k by t^(-4k). Work over Q(t,s), with t
transcendental. Assume nonnegative shifts and that D is defined for all k >= 0
(as for stored Laurent-polynomial H). It is the leading coefficient of R,
not that of H, that is needed for forward uniqueness.

For each reduced coefficient of R, find the nonnegative indices where its
denominator vanishes, and find the indices where the numerator of a_r vanishes.
These exceptional sets are finite and constructively computable. For a nonzero
Laurent polynomial P(t,s) = sum c_ab t^a s^b, choose a supported monomial
(a0,b0). If P(t,t^(-4k)) = 0, its exponent a0-4k*b0 must collide with that of
another supported monomial. Solve the finite equations
  a0 - 4k*b0 = a - 4k*b
for nonnegative integral k, then group all specialized exponents and check exact
coefficient cancellation at each candidate. Distinct supported monomials with
the same b cannot collide unless their a also agrees, so every nontrivial
candidate equation has b != b0. A singleton support has no exceptional index.
Use this test on every relevant nonzero numerator and denominator.

Let N be the largest exceptional index, or N = -1 if there are none.
Independently check D(0), ..., D(N+r) are zero. The recurrence at k = N+1
then proves D(N+r+1) = 0, and induction proves every later value is zero.
When N = -1 this is exactly r initial residuals, with an empty initial window
for r = 0. For order zero with exceptions, checking through N covers them.
An identically zero leading coefficient must first be removed to determine
the actual order. Negative shifts require rebasing and boundary bookkeeping.
Any additional specialization of t requires rechecking order and exceptions.

Thus constructing H from sufficiently many actual C values supplies the
necessary zero residuals only when the verified window reaches this separately
certified order/cutoff bound. Finite fitting alone does not supply the bound,
and does not imply nonvanishing of H's leading coefficient. Coefficient
specialization is distinct from the full action H C or action on the empty
skein. A valid annihilator such as (s-1)(E-1) of the constant sequence can
have a leading zero at k = 0; that does not invalidate annihilation.

Clarifications accepted by the reviewer and user:

- SnapPy is an accepted trusted geometric foundation. Separate conversion
  obligations concern whether implemented polygons, slide closures,
  perturbations and framings represent that trusted input faithfully.
- Handedness calibration is required to match the specific Jones sequence
  underlying stored A. Here ordinary Jones comparison selects handedness;
  it is not a general proof that arbitrary presentations represent one knot.
- There is no mathematical hierarchy in which algebraic source provenance
  is stronger than geometric source provenance. The concrete reproducibility
  issue is that omitted evaluator dependencies can allow old geometric
  checkpoints to be reused after relevant source changes. Source hashes
  identify bytes; identification of the represented mathematical objects
  is a separate premise.

Implementation follow-up: remove the unnecessary H-leading nonvanishing
requirement and replace blanket rejection of R's finitely many singular
indices with the exact exceptional-index computation and longer independent
residual-prefix check above. Preserve immutable task/checkpoint history and
source binding when making that change. This entry authorizes no restart of
6_3 work; all 6_3 computations remain stopped at the user's instruction.


### 2026-10-12: U optimization baseline and release candidate

Frozen the original evaluator as Git tag u-evaluator-v1.0.0, commit dc7541b2,
with a complete 243-file local Python snapshot under
out/skein_sources/u-evaluator-v1.0.0 and tracked manifest
aj/data/u_evaluator_baseline_v1.json. All original checkpoints remain intact.
The 8_11 U0 attempt is stopped at its state guard, layer 54, 124350 states.
No 6_3 work was resumed. The earlier 8_11 algebraic workers remain active.

Candidate commit 41c2cdae, tag u-evaluator-v2.0.0-rc1, adds separate modules:
u_laurent_engine (durable exact Laurent arithmetic and checked legacy frontier
migration), u_laurent_crt (symbolic-A modular contraction with a cancellation-free
integer height bound), u_moment_engine (shared two/four-object moments,
pivotal two-sided contraction, optional fraction-free layer arithmetic),
u_support (exact cut witnesses and triangular admissible interpolation),
u_optimized_pipeline (coordinate reconstruction and independent slide adapter),
and benchmark_u_versions. The original evaluator is unchanged.

The sign of the original xy writhe was checked against the existing first-jet
derivative/6 for all four small knots; it is opposite det(over,under) in our
bracket convention. Moment framing transports the actual diagram's writhe;
no knot-specific -9 constant is copied. Exact tests pass for 3_1,4_1,5_1,5_2:
full U0 equality, peripheral/slide pairings at three admissible symbolic nodes,
all three moment methods, two-object F inverses, support bounds, triangular
interpolation, rejected non-Laurent migration, interruption/resumption, and
deterministic CRT reconstruction. Log: out/test_u_optimization_v2.log.

Fresh full-column benchmarks and full moment-coordinate reconstruction are
running in out/benchmark_u_versions_v2.log. Early development attempts were
interrupted while sources were being finalized; their logs and immutable
measurements are retained and are not release evidence. Only the final frozen
candidate benchmark receipt is to authorize promotion. Arithmetic-only and
fraction-free methods must not be promoted solely on theoretical appeal;
compare exact outputs and total timings against v1. Cut search is currently
an exact-witness search over simple rational cuts, not globally shortest
planar-dual paths. H-guided invariant-space compression remains research.


### 2026-10-12: promote U evaluator v2 after exact four-knot benchmarks

Promotion receipt: aj/data/u_evaluator_release_v2.json; full fresh benchmark
receipt: aj/data/U_versions_benchmark_33a9abfb3aa64e0b.json. Both all-column
Laurent comparisons and full shared-moment coordinate reconstructions pass
for 3_1,4_1,5_1,5_2. The final release also passes full independent slide
reduction against the four existing trace inputs (not merely selected
pairings); release check outputs and hashes are retained in the receipt.

Total times for all required colored U columns, original -> promoted:
3_1: 1.076 -> 0.120 seconds (8.95x).
4_1: 0.880 -> 0.242 seconds (3.64x).
5_1: 46.347 -> 2.941 seconds (15.76x).
5_2: 4.325 -> 1.104 seconds (3.92x).
These are fresh single-process measurements under concurrent workstation
load, not universal runtime predictions. The promoted combination is exact
integer Laurent arithmetic + 200 R3 search steps + beam width 50. Arithmetic
alone was not generally faster once geometry/order construction was counted.

Shared moment reconstruction is correct but takes 0.918,1.169,124.886,8.446
seconds respectively for these four knots; keep it optional rather than
claiming a uniform speedup. Fraction-free moment arithmetic also remains
optional because it is slower at measured labels. Symbolic-A CRT is tested
with an explicit coefficient bound, not acceptance by Wang guessing alone.
The new exact planar-arrangement dual cut implementation finds the same
bounds as the cheaper rational-cut witnesses on these inputs, so it is not
selected by default. H-guided quotients and a compact rational-tangle
peripheral presentation remain unproved research proposals, not implemented
optimizations. The existing 6_3 runner was never started.

Frozen full v2 Python sources are under out/skein_sources/u-evaluator-v2.0.0.
The original 8_11 U0 frontier remains at layer54/124350states. The promoted
R3/order attempt uses a new task because a changed diagram or order cannot
reuse that intermediate connectivity frontier. Exact conversion into a
Laurent task with unchanged diagram/order is separately implemented/tested.

Promoted 8_11 full-trace attempt launched 20261012T082254Z UTC, wrapper PID 34010. Log: out/U_v2_811_20261012T082254Z.log. It resumes all versioned Laurent columns/slides and invokes the existing certificate pipeline only after a complete calibrated trace is available. Original algebraic workers and v1 checkpoints are preserved.


### 2026-10-12: four isolated U optimization investigations completed

Decision: retain u-evaluator-v2.0.0 (Laurent, R3=200, beam=50). None of
these experiments justifies a default change or resolves the 8_11 state
explosion. Three specialist agents plus root investigated four topics in
parallel, with separate files/stores and no production-source changes.
Reports and exact receipts are now preserved in Git under
aj/data/u_research_20261012/; manifest.json records original locations and
SHA-256 hashes. Original prototypes and append-only stores remain under
out/u_research/. The archived reports retain their original path references;
use manifest.json to locate the corresponding archived receipts.

1. Weighted fusion ordering: full U and complete core/slide comparisons
   pass for 3_1,4_1,5_1,5_2; checkpoint guard/resume/idempotence also pass.
   Fresh total U seconds (v2 -> incremental candidate): 0.124->0.125,
   0.259->0.286, 3.149->3.203, 1.167->1.200. Plain channel weighting raises
   the 4_1 peak from 262 to 958 states; winding weighting raises 5_1 from
   3058 to 10229 and 5_2 from 1351 to 3877. One mixed-color trefoil case
   improves but figure-eight regresses. Finite contraction reassociation is
   valid; arbitrary Morse-event permutation is not. No default promotion.

2. Symbolic-A CRT moments: both routes work on the tested exact outputs.
   Rational coefficient CRT/Wang generates candidates, accepted only after
   exact QQ(A) moment replay; full U and actual required left/right slides
   match all four knots. A second route reconstructs final integral Laurent
   coordinates with smoothing/Chebyshev height H and modulus M>2H, without
   QQ moment replay. It matches every required U column. Complete wall
   seconds (v2 -> deterministic modular): 3_1 0.113443->2.924531 (2 primes),
   4_1 0.224637->8.445770 (4), 5_1 2.941967->1352.190891 (10),
   5_2 1.138125->103.838449 (6). Conservative bounds and support-node
   contractions dominate. CRT does not reduce connectivity growth. Prime
   validation, cache/parent restoration on exceptions, durable idempotent
   fibers and exceptional-prime recording were tested. Generic validity
   still rests on the geometric identification, support and height lemmas;
   finite regressions alone do not prove those lemmas.

3. Compact peripheral geometry: certified projection selection and
   replayable relative PL triangle deletions preserve punctures, explicit
   cores and transported framing. Full U/core/independent-slide comparisons
   pass all four knots. Triangle tests keep x,xp independent; moment
   reconstruction uses xp=x. All 12 movies replay and mutated vertices are
   rejected. Selected projections reduce moment times, but even excluding
   search overhead Laurent v2 is faster. Triangle search plus evaluation
   also loses to v2. Bounded geometry-only 8_11 trial: vertices 215->190;
   changing original shear 10 to -5 reduces events 486->251, width stays24.
   Triangle simplification at shear -5 gives269 events, also width24. No
   contraction was restarted. A compact four-plat replacement is still
   missing a relative marked ribbon isotopy carrying both punctures,
   longitude, core and slide closures; ordinary knot/Jones equivalence
   does not provide it.

4. H-guided compression: exact lazy column closure is a valid sufficient
   restriction criterion for the specified dual Newton equations. Start
   at coordinate0, query each required U column, and add its nonzero target
   coordinates. A closed subset restricts every coefficient of U^T and
   retains the projected actual initial state; forward uniqueness gives
   all-index agreement. On all four cached diagnostic matrices this closure
   is the FULL basis (ranks2,3,3,4), so this criterion saves no U columns.
   Defined modular probes give residual-orbit rank lower bounds7,8,15,14,
   matching the orders of existing exact residual relations. The probes
   alone are not exact recurrence certificates. Prefix comparisons pass.
   These measurements use already computed matrices and do not constitute
   pre-U compression. A weighted-moment oracle can combine core weights
   before contraction, but a sufficient H-specific family closed under
   semilinear update and respecting actual initial state is not yet known.
   Deriving it from the unavailable full U would be circular.

All research workers finished. No 6_3 computation was restarted. The promoted
8_11 v2 U attempt had stopped at its Laurent state guard with frontier saved;
these investigations did not restart it. Original algebraic workers were
left untouched (their later status must be checked rather than inferred).
Retain negative benchmark results: do not retry these proposals as presumed
speedups without a concrete change addressing width, support-node cost,
proved height bounds, or independently specified H-guided observations.


### 2026-10-12: durable certification stage reporting and 8_11 restart

`run_u_versioned.py --verbose` and `automate_stored_annihilation.py --verbose`
print structured progress; stage/checkpoint events are also appended to
skein_events, separately from mathematical result bindings. Each attempt has
its own certification-run UUID. Stages include U columns, independent slides,
slide reduction, handedness calibration, automatic residual certification,
H verification/initials, Habiro transport/endpoints, and A division/residual
initials. Exact verifier milestones, orbit rows and CRT primes are reported.
Laurent events give kernel task, resumed layer, total layers, state/term counts
and saved guard status. A completed stage is distinct from a completed proof;
exceptions produce failed-stage/failed-run records. Reused checks are explicit.

Read partial progress without writing the database:
`python3 twobridge/certification_progress.py --db out/skein_longitude.sqlite --run RUN_ID`
Omit --run for the latest20 events. Abrupt process termination can leave the
last durable event as started/in-progress; inspect the recorded PID to check
liveness rather than treating silence as success. No estimated percentage
for the entire proof is claimed.

Verification: standard-library live-read/nesting/failure/read-only tests pass;
a fresh 3_1 complete geometric trace and stored-A certificate run passes with
verbose stage reporting (out/test_certification_progress_31_final.log).
An initial reporting argument-name collision was exposed and repaired before
the final check; failed diagnostic attempts are retained.

User requested stopping the slower 8_11 method: verified generic worker32110
received SIGINT and exited; CRT worker32115 was retained. Saved data was not
erased. Stop receipt: out/eight_eleven_generic_stop_20261012T110710Z.json.
The optimized Laurent full trace is relaunched with --verbose and a1,000,000
state guard. This raises the prior100,000 guard; it is not a newly established
speedup or a guarantee to finish. Source manifests bind new instrumentation,
so new tasks are created and historical frontiers remain intact. Launch and
live-progress receipts are under out/U_verbose_811_*. No6_3 work is resumed.


### 2026-10-12: new branching U backend, small-knot iterations complete

Implemented u-tree-v0.4.0 in twobridge/u_tree_engine.py with isolated
run_u_tree.py, immutable chunked node checkpoints, durable progress, guards
and exact signed-winding gluing. Detailed correctness argument, failed
iterations, usage and limitations: aj/data/U_tree_backend_report.md.
Concise numbers and evidence hashes: aj/data/U_tree_backend_summary.json.

Default window planner (eight-crossing adaptive blocks) passes full symbolic
U/core/independent-slide comparisons and full reduced trace/handedness driver
regressions for3_1,4_1,5_1,5_2. Peak U table states v2->window:
51->33,262->76,3058->2860,1351->342. Python allocation profiles of the largest
required U powers also decrease, but exclude native allocations. Runtime is
worse on every tested knot; production v2 stays unchanged. Larger planning
windows did not further lower peaks. Unrestricted trees suffer expensive
Cartesian-product joins and hit guards on larger5_1 core powers.

The current adaptive planner enumerates coefficient-free sweep states with
a100000-state guard; do not call it ready for8_11. No8_11/6_3 run was started.
A calibrated U input is not by itself an Ann J certificate. Standard-library
source provenance and geometric input assumptions are retained. Tests pass
signed gluing, all small planners, exact compiled multiplication, chunked
guard/resume/idempotence and altered-input rejection. Preserve this negative
runtime evidence before proposing tree contraction as a speedup.


### 2026-10-12: retain faster v2; fix oversized frontier checkpoints

User decision: keep v2's larger state frontier because it computes faster.
The branching backend's lower state count is not sufficient grounds for
promotion. For5_2, fresh U contraction totals were0.518s forv2 versus4.433s
for adaptive blocks. Keep the branching work as experimental evidence;
prioritize v2 throughput and repair its persistence rather than trading away
speed solely to lower reported states or memory.

The latest8_11 v2 attempt failed with SQLite "string or blob too big" while
saving one monolithic frontier. Its last completed checkpoint was layer60:
664086 states,23859118 coefficient terms. Existing rows/history are retained.
This is a storage-format limit, distinct from mathematical state explosion.

Fix: twobridge/skein_checkpoints.py writes frontier fragments in byte-bounded
objects (4MiB default), splitting even one state's polynomial when necessary.
An immutable hierarchical hash index prevents the piece list itself from
becoming one oversized row. The completion manifest is published last;
incomplete writes remain harmless history and never replace the last complete
checkpoint. Retry order is deterministic, objects/bindings remain append-only,
and every piece/index is hash-checked. Counts and duplicate terms are checked
on load. Legacy monolithic and early flat-chunk formats remain readable.
The Laurent evaluator and legacy migration now use this storage path.
Store.put hashes the already serialized payload rather than serializing twice;
its logical hashes and immutability rules do not change.

Tests deliberately lower SQLite's row limit to8KiB, reproduce monolithic-save
failure, then complete exact full5_1 Laurent evaluation with chunking and
resume both legacy and new checkpoints. They also cover interrupted writes,
idempotent retry, missing/duplicate chunks, count mismatch, rejected rewrites
and shard merge. This tests the failure mechanism without allocating a1GiB
fixture. Existing four-knot arithmetic/framing/migration/CRT checks also run.
Report: aj/data/large_frontier_checkpoint_storage.md. No old data is deleted
or rewritten, and the frontier arithmetic/contraction order is unchanged.

### Exact process backend: all planned independent stages and 5_2 validation

Implemented `twobridge/parallel_backend.py`, a bounded Sage fork-process backend
with private per-job SQLite shards and read-only fallback to parent data. It
covers U core columns, independent slide families, Laurent state batches within
a layer, moment nodes and pivotal halves, interpolation, CRT primes,
reconstruction coefficients, Ore product/subtraction coefficients, semilinear
orbit coordinates, and exact verification coefficients. Dependent layer/orbit/
division steps retain barriers. Nested maps use the existing process budget.
`run_u_versioned.py` and `automate_stored_annihilation.py` expose `--workers`,
`--parallel-stages`, and consistent `--db` overrides.

The timestamp-free Datomic-inspired persistence model is an immutable fact set:
`Store.transact` hashes sorted assertion addresses/content hashes. Equal replay
is idempotent; conflicting transactions/imports fail atomically. Worker shard
objects, bindings, source records, and completion manifests publish together.
New legacy `created` fields are zero placeholders; append-only local event
sequences preserve attempt history. Timings are separate observations. Existing
history is preserved. Source snapshots already present in a read-only parent
need not be copied into every shard. Progress includes live/imported shard
events, deduplicated by origin/sequence and filtered to the selected database.

Testing found and repaired two genuine reusable-worker bugs: nested local maps
cleared the outer worker function, and reused inherited stores could keep the
previous job's shard and omit it from the returned import list. Dedicated tests
cover both, plus worker death, conflicting transaction rollback, atomic shard
union, retries, DB override, progress deduplication, and unrelated-DB filtering.
A historical orbit test depended on missing local cache rows; it now uses the
archived full orbit witness and independently checks its exact dependence.

Fresh-process 5_2 cold timings (1 -> 4 workers): full U/slides including
compilation 2.037 -> 1.304 s; including fresh checkpoint writes 2.849 -> 2.103 s;
symbolic CRT 2.838 -> 1.097 s; moment reconstruction 17.426 -> 8.013 s. Exact
hashes match. Frontier batching is implemented but slower here, 0.458 -> 0.560 s;
tiny Ore tasks are likewise dominated by process startup. Warm timings and
per-process memory high-water marks are in the receipts; do not claim aggregate
RAM or universal speedup. Numerical source hashes are bound to each receipt.

The parallel end-to-end 5_2 certificate completed with H residual multiplier
order 14 and Jones residual multiplier order 2. Independent replay recomputes
initials, Habiro transport, regularity, and exact quotient identities; no left
factor is canceled. The geometric identification remains an input assumption,
and no Lean certification is claimed. See `aj/data/parallel_backend.md` and
`aj/data/parallel_backend_validation.json` for the final artifacts and tests.
This is a local backend, not a distributed lease scheduler or automatic memory
admission controller. No 6_3 work was launched; existing 8_11 work was preserved.


## 2026-10-13: 6_3 parallel regression and unlimited continuation

For b(13,5), all seven saved U column frontiers agree coefficient by
coefficient with independent sequential evaluation. U0 reached crossing
34/199 with 20,818 states and 118,816 terms. Symbolic-prime frontiers agree
with the exact integer reductions. Four symbolic moment pairings agree for
1/2/4 workers (225.126/161.473/127.250 seconds); parallel pivotal halves and
stored-A known-quotient/nonzero-remainder Wang arithmetic tests also pass.
These are prefix/node/arithmetic regressions, not a completed 6_3 U matrix or
an annihilation proof. See `aj/data/parallel_63_backend.md` and its receipts.

The user explicitly instructed: "Just always set the state guard to infinity,
the user decides if the process should be stopped instead. Finish 6_3."
Production state-limit defaults are therefore `None`, including downstream
certificate routines. Do not stop a job merely because its state count is
large. Finite limits are reserved for explicitly requested bounded tests.
The new unlimited 6_3 driver reuses all seven verified checkpoints only after
exact diagram/order/domain comparison, retains both provenance records, and
continues through trace construction and stored-A certification. Its DB is
`out/parallel_63/unbounded.sqlite`; log `out/six_three_unbounded.log`.
The original 8_11 CRT race is preserved. No finished 6_3 certificate is claimed.

## 2026-10-13: exact 4_1 U versus full longitude comparison

The user requested a direct small-knot test of the cost saved by retaining only
U. A fresh-process, fresh-DB benchmark of b(5,3) uses the same optimized Laurent
backend for both variants. Both matrices are 3 x 3. U alone requires three
peripheral diagrams and eight slide diagrams; full oriented longitude requires
six peripheral diagrams and the same eight slide diagrams. Both have maximum
unreduced y-degree six, requiring four independent slide rows per side.

Two runs each, reversed ordering: construction wall means 1.054 s (U) and
1.511 s (full), a factor 1.43. CPU means are 0.929/1.446 s. All reduced matrices
match the archived exact figure-eight receipt, and the full matrix passes both
quantum semilinear inverse identities. Verification is separately timed and
excluded from these construction totals. Existing 6_3/8_11 jobs stayed active;
the machine was under memory pressure, so this is not a quiet-machine timing
or an extrapolation to 8_11. No stored A/H is used and no new all-index Jones
annihilation theorem is claimed.

See `aj/data/benchmark_41_U_longitude.md`, summary receipt
`aj/data/benchmark_41_U_longitude_45363f849378cce6.json`, and the reusable driver
`aj/bench/benchmark_41_U_longitude.sage`. Timings are observation events, while
mathematical result bindings contain no timing data. The benchmark's full
source is separately hashed and archived without changing the transitive
Python source manifests of the unrelated running producers.

## 2026-10-13: exact 5_2 U versus full longitude comparison

Repeated the fresh-process U/full comparison on b(7,5), rank four. Both produce
4 x 4 matrices. U needs four peripheral and twelve slide diagrams (16 total);
full longitude needs eight peripheral and the same twelve slide diagrams
(20 total). Both reach unreduced degree nine, requiring six independent slide
rows per side. Two runs each in reversed order give construction wall means
2.866/4.526 seconds, factor 1.58, and CPU means 2.776/4.391 seconds.

All U,V and longitude matrices match the archived exact 5_2 receipt; both
semilinear inverse identities pass. Compare the geometric pre-mirror D and
inverse keys, not the receipt's separate mirror-transported Jones conventions.
Exact verification is outside construction timings (means 0.0122/2.1969 s).
No stored H/A is read. These tests add no actual-J annihilation assertion.
Concurrent 6_3/8_11 jobs and memory pressure limit timing generalization.

See `aj/data/benchmark_52_U_longitude.md`, the reusable .sage driver, and
summary `aj/data/benchmark_52_U_longitude_92dbeed4998c5795.json`. Full source,
dependency manifests, and case receipts are archived; timings remain separate
append-only observations. Existing producer source manifests were unchanged.

## Certification after loading U or the longitude matrix (4_1 and 5_2)

Fresh one-worker processes and certificate databases, with no matrix
recalculation or historical orbit witnesses, gave the following wall times:
4_1 U -> stored A: 3.445 s; longitude -> stored A: 0.410 s (8.40 times).
5_2 U -> stored A: 391.393 s; longitude -> stored A: 1.847 s (211.91 times).
All four actual stored-A annihilation certificates passed their exact checks.
The supplied matrices' geometric identification remains an input assumption.

The U path discovers R for the H residual by symbolic CRT/Wang, checks
all-index regularity and actual initials, transports through Habiro with
endpoints, and checks P=R_A A plus the final residual induction. H multiplier
orders are 8/14, Jones multiplier orders 0/2; 5_2 needs three prime images.
The longitude path checks stored A directly on the normalized semilinear
empty-skein orbit, including regularity at every positive color. Thus the
U-only saving in geometric construction does not imply cheaper subsequent
certification with the current algorithms. These timings do not rule out
a better U-based procedure and do not extrapolate to 8_11.

All post-loaded-matrix exact checks are timed; imports/source archival are
excluded. Matrix-generation entry points raise if called (zero calls), and
the existing 6_3/8_11 jobs remain untouched. These are single observations
under concurrent load. See `aj/data/benchmark_matrix_to_A.md`, the .sage
driver, and full summary `benchmark_matrix_to_A_3eafc7219f929849.json` for
complete immutable receipts, pinned inputs, source snapshots, and timings.

## 2026-10-13 — automatic full-longitude certification

`twobridge/certify_knot.sage --route longitude --knot NAME` now obtains
two-bridge parameters, diagrams, braids and peripheral words from SnapPy.
For nonhyperbolic two-strand torus diagrams it recognizes the torus braid.
Le's rectangular construction supplies both peripheral slopes U and V;
the optimized symbolic Laurent evaluator computes their full actions and
all independently needed slide insertions. Surface framing, independent
honest J(2) handedness calibration, both semilinear inverse identities,
exact stored A(empty)=0 and all-positive-color coefficient regularity are
checked. No H operator or cancellation of a left multiple is needed.

The regression rebuilt matrices for 3_1, 4_1, 5_1, 5_2 and 6_1, verified
every stored A certificate, rejected A+1 on each knot and replayed the
same immutable certificates. The rebuilt U,V matrices for 3_1, 4_1 and
5_2 equal their archived references exactly. Ranks are 2,3,3,4,5 and stored
operator orders are 2,3,2,4,5. See the full regression receipt
`aj/data/automatic_longitude_regression_418c1d28c07e37ad.json` and
`aj/data/automatic_longitude_certification.md`. Each exported certificate
includes the complete matrix source and the normalized forward action.

Automatic geometry currently covers two-bridge knots and the recognized
two-strand torus diagrams, not arbitrary knot complements. Unsupported
inputs fail explicitly. SnapPy and the diagram-to-skein interpretation are
trusted geometric inputs; the result is exact algebraic certification,
not Lean certification or a minimality proof. The .sage sources are bound
separately, leaving the live 6_3/8_11 Python manifests unchanged.

Replay caught an integer-keyed metadata serialization problem: numeric
key sorting before JSON differs from lexical sorting after JSON reload.
Honest J(2) metadata now uses sorted exponent/coefficient pairs. Failed
bindings were retained with rejection events, not overwritten.

## 2026-10-13 — implement the longitude reviews; stop 6_2

Stopped the 6_2 launcher/worker (1541/1543) at the user's request and appended
a stop event to its run. Its committed checkpoints and history remain intact.
No 6_3 or 8_11 job was restarted.

Implemented the concrete fixes from both reviews: validate actual stored
operator shifts/order, resolve relative DB paths, pin A and honest J(2) before
geometry, snapshot the entry source and check publication barriers, require
independent justification for ambiguous mirror matches, expose column/slide
parallel scheduling, terminate busy pool workers on interruption, retain
external exit/signal/checkpoint receipts, and independently re-execute exported
certificates. The supervisor executes a frozen entry script without any
automatic timeout or state cap.

New `longitude-laurent-v3.0.0` retains connectivity/winding while applying the
exact coefficient quotient xprime=x earlier. Historical v2 remains selectable.
The serial fast path avoids the old-frontier item list and copied coefficient
polynomials. Bounded checkpoint batches encode fragments once and publish
completion last. Resume remains immutable; explicit v2-to-v3 migration records
both source and target identities. The frontier still resides in memory.

All five knots 3_1,4_1,5_1,5_2,6_1 passed fresh serial and two-worker full
regressions, negative A+1 controls, independent replay and cached idempotence.
U,V, slides, framings, dependencies and certificate arithmetic match exactly
between serial and parallel runs. SnapPy returned different peripheral group
words for 6_1; these metadata differences are retained, not normalized away.
Regression receipts are `automatic_longitude_regression_18c4d9a96634c4b8.json`
and `automatic_longitude_regression_9d3469992538adde.json`. Twelve storage/pool
tests and six upgrade/failure-path tests pass, including a busy-pool interrupt.
A supervised cold 5_2 run succeeded and retained all 20 kernel checkpoints.

Three cold 5_2 runs per variant, including startup through exact certification,
gave median times: old baseline 10.06 s; revised infrastructure/v2 9.97 s;
v3 unmerged 9.77 s; v3 merged 9.71 s; merged with two workers 8.44 s (about
16% faster overall). Early merging alone is only a noise-scale improvement
here. Separate aggregate RSS samples were about 368,362,777 MiB for revised
v2 serial, merged serial, merged two-worker respectively; shared pages count
multiple times. These results establish neither large-knot feasibility nor
an ETA. Full observations, pinned source manifests, certificate references,
regression comparisons and measurement limitations are in
`aj/data/longitude_review_upgrade_benchmark_66d13d811acdcade.json`.

### Requested 16-worker follow-up

Cold 5_2 certification with `--workers 16 --backend merged
--rebuild-longitude` and default column/slide stages passed three fresh-DB
runs in 7.48,7.28,7.32 s (median 7.32 s), approximately 13% faster than two
workers and 27% faster than the pre-review baseline. A separate RSS-sampled
run passed in 7.34 s and measured 1796 MiB aggregate RSS, counting shared
pages more than once. All four outputs match the previously tested full
algebraic data and certificate exactly. Independent export verification
passed. The U/V stage has only eight tasks on 5_2; sixteen available workers
therefore do not imply sixteen occupied cores. No stopped larger-knot run
was restarted and the default worker count was not changed.
Immutable observations and source identities:
`aj/data/longitude_16_worker_benchmark_2e7f73a69efcfa1d.json`.

## 2026-10-13 — launch 8_11 full longitude with 16 workers for the week

User requested the full longitude route for 8_11 with 16 workers, leaving it
running this week and considering AWS continuation if unfinished. Launched
the merged backend under the external supervisor, detached from the terminal,
with caffeinate preventing idle sleep. No timeout, finite state cap or automatic
stop was added. This is full U,V construction, not the earlier CRT run.

Pinned stored A revision 401 (order 13,457100 coefficient rows); independent
honest J(2) and SnapPy geometry passed preflight. SnapPy supplied the odd
two-bridge convention [27,19]. Full skein rank is 14:28 U/V columns plus
subsequently required slide insertions. Default parallel stages are columns
and slides, with 16 workers and checkpoints every five crossing layers.

Launch receipt: `aj/data/longitude_811_week_launch_225d0bd3bae93c54.json`.
Supervisor PID 19953, Sage coordinator PID 19960; verified all16 pool workers
were present and initial frontier checkpoints were committed. Progress run
`certification-run-4272eb16c6d1449c89863c053c398186` uses
`out/longitude_811_week/0/facts.sqlite`. Supervisor log is
`out/longitude_811_week/0/supervisor.log`; its launch item names the full
worker log and frozen entry source in `out/longitude_launches`.

For progress, use `twobridge/certification_progress.py --db
out/longitude_811_week/0/facts.sqlite --run
certification-run-4272eb16c6d1449c89863c053c398186`. It includes live shard
events, which may not yet be imported into the coordinator's database.

Potential AWS handoff must preserve the master and ALL worker shard databases
beside it, logs/frozen source, pinned inputs and source snapshots. Use consistent
SQLite backups or stop writers before copying; do not copy just the master or
omit WAL data. Match recorded Sage/Python/source identities for direct reuse,
or explicitly validate a migration. No AWS resources were provisioned. Keep
the producer's Python sources unchanged during this run; publication checks
bind their hashes. The earlier 6_2 and 6_3 runs remain stopped.

### 8_11 post-crash inventory

User reported a machine OOM. The supervisor and workers are no longer alive;
the supervisor itself did not retain an exit receipt. Last committed progress
was 16886.264 seconds (4h41m) into the run. No complete column, full matrix or
stored-A certificate was produced. All14 U columns and V columns0,1 have
committed layer60 checkpoints; V2..13 had not started. Total crossing counts
are U0..13:430,458,490,526,556,588,622,654,686,718,750,782,814,846;
V0:425 and V1:457. Crossing counts are not a percentage of runtime.

Each U checkpoint has 670998 connectivity states and 21281877 coefficient
terms; each V checkpoint has 674217 states and 18410611 terms. The latest
frontiers total 10742406 states and 334767500 terms. Master plus16 worker
shards occupy approximately13 GiB including retained earlier checkpoints.
All latest manifest chunk/index bindings were found; full coefficient hash
replay was not performed. The small-knot16-worker memory benchmark did not
establish that16 simultaneous large frontiers would fit this machine.

Inventory: `aj/data/longitude_811_post_crash_progress_7343070763816a44.json`.
No computation was restarted, and no checkpoint history was removed.

## 2026-10-13 — resume 6_2 using eight frontier workers

User requested 6_2 with eight cores. Launched full longitude certification
with `--workers 8 --parallel-stages frontier --backend merged`, keeping
column/slide construction sequential to limit simultaneous large frontiers.
The old U0 checkpoint105/170 has 692487 states and32476180 coefficient terms;
eight independent frontiers of this size would multiply memory requirements.
No automatic timeout or state cap was introduced.

Verified the old U0 diagram's edges, crossing order, loops and simplification
factor against the current compilation. Explicit v2-to-v3 migration preserved
the original checkpoint and recorded source/target provenance; this particular
checkpoint retains the same state and term counts after xprime=x. The launched
worker confirmed `resumed_layer:105` instead of restarting U0 from zero.

Pinned A revision343, order6; honest J(2) and SnapPy [11,3] geometry passed
preflight. Supervisor PID4348, Sage coordinator4353, progress run
`certification-run-c494c54d643c4b58b12c340a86ed936b`. Existing immutable master
`out/skein_longitude.sqlite` is reused; new worker shards remain alongside it.
Launch log: `out/longitude_62_eight/0/supervisor.log`. Source/command/inputs:
`aj/data/longitude_62_eight_worker_launch_9530136f37b500a0.json`.
The detached supervisor retains exit diagnostics and caffeinate inhibits idle
sleep. 8_11 and6_3 were not restarted. No producer Python source was edited.

## 2026-10-13 — independent U-first H and rented-hardware reviews

At the user's request, reactivated the Mathematician/Computer Scientist and
Software Architect reviewers. Both confirm that reduced/framed/calibrated U
and its independent slides can support stored-H certification before V.
The existing exact H checker uses RH residual recurrence, R regularity and
independently calculated initial zeros; it does not cancel R. Integration
needs an operator-independent U artifact and H-only discovery/checker entry
point, because existing automation continues directly to Habiro/A work.

Both recommend a serial high-memory pilot and benchmarking the same resumed
checkpoint on X8aedz.3xlarge384GiB versus X8i.8xlarge512GiB. Primary Oregon
Linux On-Demand compute prices checked today are respectively$3.4518/h
($579.90/168h) and$3.50128/h ($588.22/168h), excluding storage/transfer/tax.
X8i.16xlarge1TiB costs$7.00256/h ($1176.43/week) if later measurements justify
more headroom. Unknown eventual frontier peak prevents a fit guarantee.

Detailed separate reviewer conclusions, minimal integration/interfaces,
regressions, migration caveats and primary provider links are retained in
`aj/data/u_first_H_and_rental_reviews.md`; original filtered AWS rate rows in
`aj/data/longitude_rental_primary_rates_22d96d6a21e27209.json`.
No implementation changes, machine rental or job restart were made.
The eight-worker6_2 run was user-stopped; its supervisor retained exit-15
and checkpoint115/170. Its stop and all older checkpoints remain preserved.

## 2026-10-13 — mathematical shortcut audit and rejected finite-parameter pilot

Copied all19 PDFs from ~/Documents/AJ Conjecture into literature/ using the
ClusterSchemes YEAR[-MONTH] Authors - Title convention; verified every copy
byte for byte. Added three primary-source papers: Murakami–van der Veen's
quantum fundamental group, Detcherry–Garoufalidis's diagrammatic AJ approach,
and Brown–Jordan's parabolic skein modules. literature/MANIFEST.tsv records
all22 hashes, source paths/URLs and date evidence; literature/README.md is
the index. Originals remain untouched.

The audit found no new proof of membership for stored Hhat/Ahat. Existing
U-only H certification and checked Habiro transport remain valid routes
without V. AJ specialization theorems, finite prefixes and finite jets do
not identify a proposed quantum lift. Bottom-tangle word matrices with
Laurent entries are a further research lead, but our framed peripheral map
and relation certificates are unconstructed. The recent parabolic approach
computes a localized boundary ideal and explicitly defers its connection
to colored Jones recurrences; it supplies no present Jones certificate.

An isolated pilot specialized A before finite-field moment contraction and
reconstructed final integral coordinates using proved smoothing support and
height bounds. All required U columns matched the independent Laurent route
on3_1 and4_1. Full times were5.792s vs0.121s and25.194s vs0.229s respectively.
The4_1 loss (110x) rejects this implementation as an optimization. Starting
5_2 afterward was a judgment error; the user required stopping it, and it
terminated with exit143 before completing reconstruction. Do not restart
that trial. MISTAKES sections9–10 record the local3_1-through6_1 benchmark
limit and stopping after a decisive negative comparison.

Full arguments, literature distinctions, exact bounds, receipts and limits:
research/annihilator_shortcuts_20261013/REPORT.md. No production evaluator
source or existing checkpoint was changed; no new large-knot contraction
or new stored-H/A annihilation certificate is claimed.

## 2026-10-13 — implemented review fixes; triangulation speedup rejected

At the user's request, fixed recursive snapshot-path normalization in worker
code fingerprints (parallel-item-v2), released consumed Future/result
references before queue refill, and passed pinned H/A revision IDs from
automatic discovery to every subsequent certifier path. Also corrected
producer and independent verifier to permit zeros of H-leading while
retaining R-leading nonvanishing and all denominator/initial/orbit checks;
the shared certificate schema is now version 3.

All19 unit tests and five Sage regression scripts passed, including exact
trefoil certification/replay after both preferred revisions change and
for a valid H multiplied by(s-1). Existing checkpoints are untouched; new
test facts/exports are temporary. Pre-edit sources are preserved under
out/skein_sources/before-review-fixes-879bc1ca30f1db4c/. Old source-bound
tasks/shards still require explicit compatible migration or original-source
replay; no stopped job was restarted. Details:aj/data/review_fixes_20261013.md.

Checked the user's Dimofte objection against primary sources: Dimofte§5.2
requires noncommutative elimination; Brown–Jordan Remark1.7/§1.4 explicitly
identify that elimination as expensive. Their11-tetrahedra timing covers
input-ideal construction, not the completed elimination. No speedup for
our task is established; the route was not implemented or benchmarked.

## Configurable disk frontier and memory guard — 2026-10-13

Added optional disk-backed live Laurent contraction for v2 and merged/unmerged
v3, with bounded input-term batches, arbitrary-precision coefficient addition,
atomic cursor/contribution commits, streaming checkpoints, and partial-layer
resume. Resource limits are independent of mathematical identities. A separate
watchdog monitors the complete process tree and interrupts/terminates it on a
configurable RSS limit. The default in-memory route remains available.

Synthetic 50k -> 200k term growth raised ordinary peak RSS from 48.4 to 121.4
MiB while disk mode stayed about 27 MiB. The small 4_1 U-with-one-core case
matched exactly but took 0.058s disk versus 0.016s memory. This is a memory/time
tradeoff, not a speedup claim. Full trefoil longitude construction and stored-A
certification passed with disk mode and a 2 GiB guard. No 6_2 or larger case
was started. Final polynomial/matrix phases remain in RAM and the sampled
watchdog is not a hard allocation ceiling.

Details: `aj/data/configurable_frontier_memory.md`; measurements:
`aj/data/disk_frontier_memory_20261013.json`. Historical source bytes and all
existing checkpoints were preserved. Old task identities still need explicit,
compatible migration across source changes.

## Fast local default and external watchdog — 2026-10-13

The user prefers speed on this machine: keep in-memory contraction as the
default, retain disk mode only as an explicit option, and use an external
watchdog to kill and resume on excessive system memory pressure. Implemented
in `twobridge/supervise_longitude.py`, whose CLI now enables pressure watching
by default. It uses native macOS pressure reads, waits for sustained recovery,
and restarts the same checkpoint-aware command. It never changes storage mode,
worker count or checkpoint cadence automatically. User stops are final.

Automatic retries stop when no durable progress is made or a configured retry
cap is reached. Restarting cannot make an intrinsically oversized frontier fit
in RAM; it can only clear transient allocations or wait out external pressure.
Unsaved work must be repeated. An actual 4_1 interruption/resume matched the
complete baseline output, and full trefoil certification passed with the
default supervised in-memory route. No 6_2 or larger run was launched.

Details: `aj/data/external_memory_watchdog.md`. The pressure query alone cost
about 1.8 microseconds per read in the local measurement; total restart cost
is not zero. Existing large-knot checkpoints and pre-change sources remain
preserved.

## v1.35.0 integration into newplan — 2026-10-13

The requested integration was already in the `newplan` working tree, with no
separate feature branch or worktree to merge. This session's code, tests,
literature and research receipts are consolidated on `newplan`, tagged
`v1.35.0`. This is a minor capability release in the shared Git tag sequence;
engine/domain identifiers retain their mathematical meaning. Existing source
hashes still distinguish changed implementations. The earlier unreleased
character-variety and Lean development retains its separate scope.

The complete change inventory is:

| Area | Changes and evidence |
|---|---|
| Worker execution | `parallel_backend.py` normalizes nested code paths for snapshot resume and drops consumed Future/result references before queue refill. Real worker-death/resume and payload-lifetime regressions are in `test_parallel_backend.py`. |
| Certification | `automate_stored_annihilation.py` pins H/A revisions; producer and independent verifier permit H-leading zeros while preserving denominator and residual-leading checks. The shared residual schema is version 3. New regressions are `test_stored_annihilation_revision_pin.py` and `test_h_leading_regularity.py`; existing CRT/cohort stubs follow the new interface. See [review fixes](aj/data/review_fixes_20261013.md). |
| Optional resource controls | `computation_resources.py` supplies common CLI/context settings and an optional process-tree RSS guard. `disk_frontier.py` provides exact SQLite term batches, atomic cursors, locks and partial-layer resume. `skein_checkpoints.py` streams immutable checkpoints and permits cross-mode resume; both Laurent engines and the certification/U drivers expose the settings. `skein_store.py` closes parent reads. See [configuration and measurements](aj/data/configurable_frontier_memory.md), [raw receipt](aj/data/disk_frontier_memory_20261013.json), `benchmark_disk_frontier.py`, `test_computation_resources.py`, `test_disk_frontier.py` and `test_disk_laurent.py`. |
| External supervision | `external_memory_watchdog.py` and `supervise_longitude.py` monitor native macOS pressure (Linux available memory elsewhere), terminate owned workers, wait for recovery and restart the same command/database/settings. Durable progress includes committed manifests and worker shards even without a progress event. Retry budgets, stalled progress, source changes and user stops are handled explicitly. `certification_progress.py` closes read connections. See [watchdog guide](aj/data/external_memory_watchdog.md), [sensor receipt](aj/data/external_watchdog_sensor_20261013.json), `test_external_memory_watchdog.py` and `test_watchdog_laurent.py`. |
| Literature and mathematical audit | [The literature index](literature/README.md) and manifest cover 19 byte-identical local copies plus three supplemental primary papers. [The audit](research/annihilator_shortcuts_20261013/REPORT.md) retains arguments, exact reconstruction bounds, pilot sources and hashed snapshots, 3_1/4_1 receipts and the stopped 5_2 record. No new proof bypasses the needed certificate computation; Dimofte/Brown–Jordan elimination provides no demonstrated speedup. |
| Operating lessons | `MISTAKES.md` sections 9–11 record the local 3_1-through-6_1 limit, stopping after the decisive negative 4_1 comparison, and distinguishing relation construction from expensive noncommutative elimination. |

For this machine, **in-memory contraction remains the default**. The supervisor
CLI enables its external watchdog by default; `--no-watchdog` restores one-shot
supervision. Direct evaluator commands do not acquire automatic restart, and
programmatic supervisor callers opt in with `WatchdogPolicy`. Native pressure
is sampled every second, recovery must last 15 seconds, termination grace is
3 seconds, and the default budget is three restarts with one unchanged-progress
retry. RSS monitoring is optional. Disk mode must be requested with
`--frontier-storage disk`; it defaults to 4096 input terms per batch and a
32 MiB SQLite cache. Nothing automatically reduces workers, enables disk mode
or changes checkpoint frequency. Use the external supervisor instead of also
enabling the older child RSS guard when automatic restart is wanted.

Validation is recorded separately for each completed stage: review fixes passed
19 unit tests and five Sage scripts; disk frontiers passed 27 standard-library,
three Sage integration and two existing longitude tests; external supervision
passed 24 standard-library, one real 4_1 kill/resume and two existing lifecycle
tests. These totals overlap. Full trefoil certification passed in both disk
mode and the default supervised in-memory mode. The disk certificate also
passed independent algebraic replay. Their retained exports are
[disk trefoil](aj/data/stored_A_longitude_3_1_7270ea1d5de303c0.json) and
[supervised trefoil](aj/data/stored_A_longitude_3_1_9d09b17d097ba4f7.json).
Logs remain under `out/memory_chunking_20261013/` and
`out/external_watchdog_20261013/`; the reports give reproducible test commands.

The measured disk tradeoff on 4_1 was 0.058 s versus 0.016 s in memory. The
separate finite-parameter pilot lost by about 110 times on 4_1 and remains
rejected. Native pressure queries measured about 1.8 microseconds each; this
is not a total-overhead or zero-replay-cost claim. Sampled protection can miss
a rapid allocation, and repeated restarts cannot shrink an inherently oversized
frontier. Final algebra still needs RAM. No large-knot experiment or stopped
production job was launched for this integration. Existing checkpoints, saved
pre-change sources and unrelated local experiments are preserved.

Release packaging rechecked all 22 PDF hashes and the 19 original local copies,
both archived pilot source hashes, syntax of the 29 staged Python files, the
nine staged JSON files and Git whitespace checks. The literature manifest's
line endings were normalized to LF and its verification hash refreshed without
changing any PDF. Only the 71 scoped release files are included; unrelated
untracked experiments, databases and saved process logs remain local.

## Minimality certification routine — 2026-10-14

The implementation is in the separate top-level `minimality/` package. Keeping
it outside `aj/`, `skein/`, and `twobridge/` preserves existing production source
manifests and computation checkpoints. It follows the append-only fact store,
revision-pinned input, source barrier, independently replayed annihilation,
and explicit unresolved-result standards used by the recent Git history.
Operator notation is E for forward shift, Q for index q-power multiplication,
and E Q = q Q E.

Run `python3 -m minimality certify 3_1 4_1 5_1 5_2 6_1`; the launcher uses the
installed Sage Python runtime and one persistent Mathematica kernel per
invocation. `python3 -m minimality verify PATH` independently repeats the
annihilation replay and qHyper searches, avoiding cached negative answers.
Inputs pin the five existing full-longitude receipts. Results live in the
separate `out/minimality/` store. Optional `--timeout` and `--max-degree` are
bounded diagnostics; default production runs have no fixed guards.

The routine first normalizes any initial E valuation, tracks the certified
starting index, and checks the q=1 endpoint hypotheses before using classical
irreducibility or factor-degree subset sums. qHyper searches right factors;
left factors are recovered through the correctly shifted adjoint. Complete
first-order solution classes are merged by rational coboundaries and tested
as families against the actual sequence, with quotient recurrences and
regularity bounds certifying residual germs. Universal Casoratian minors,
independent modular q,Q grids, rational interpolation, adaptive CRT and
rational reconstruction supply exterior operators. Only a final exact
identity on every universal coordinate certifies reconstruction. Cyclic
singleton classes admit exact lifting, all Plücker checks and right division;
dual factors are translated back and tested on the original sequence.
Noncyclic observations and unresolved exterior parameter families remain open.

The apoly notebooks `AJ_3_1.nb`, `AJ_5_1.nb` and
`Garoufalidis_CharDeform_Verification.nb` use RISC `ToqHyper` to convert
recurrences to multiplicative coordinates. That conversion is distinct from
the rational-solution finder. The adapter uses the author's public, unmodified
qHyper distribution, with package/runtime-hook hashes recorded. It requests
all solutions for negative certificates, treats incomplete-output warnings
conservatively, and verifies returned ratios through exact Ore division.
Negative completeness remains a trusted Mathematica step, not a Lean theorem.

Independent mathematical review identified and corrected a false-positive in
an early cofactor shortcut. Sequence-specific absence of first-order
annihilators does not establish structural absence of first-order factors.
The shortcut now requires a complete empty factor search or a valid classical
cofactor exclusion. The counterexample regression prevents confusing these
claims. See `research/minimality_literature_20261014/IMPLEMENTATION_REVIEW.md`
for the audit, reviewed hashes, correction and remaining obligations.

Validation passed 17 Sage tests, including noncommutative adjoints, delayed
singularities, multidimensional first-order families, bivariate Casoratians,
large coefficient heights, an exceptional first prime, dual translation,
certified starting indices, immutable replay and the shortcut counterexample.
The independent reviewer separately passed the two targeted regressions.
Actual trefoil and 5_1 minimality certificates passed fresh verifier runs;
a tampered trefoil status was rejected. Their final exports are
`out/minimality/3_1_f7cf3a67a90f9f71.json` and
`out/minimality/5_1_2c164f3b8c203c71.json`.

All five annihilation inputs replayed successfully. Bounded 30-to-45-second-per-CAS
search diagnostics on 4_1, 5_2 and 6_1 returned open, not minimal. An earlier
unbounded figure-eight adjoint search spent several minutes in Mathematica
before its owned process was stopped for implementation corrections. Thus
this implementation does not yet demonstrate fast completion on all five
knots. Higher Casoratian powers are unnecessary for their saved classical
factor-degree schedules; the remaining bottleneck is first-order qHyper
search. No larger-knot job or unrelated saved computation was restarted.

The content-addressed validation receipt is
`out/minimality/validation_ab5c54e7ad0c04cd.json`. It binds the five outcomes
and byte-verified final source archive. Earlier diagnostic source snapshots
are retained separately. The independently reviewed early q=1 shape filter
pruned 273 of 2304 figure-eight direct candidate pairs before polynomial-system
construction. Preliminary positive searches omit quadratic extensions; an
actual warning-bearing first-order factor was accepted only after exact
division, while its result remained open. Three live Mathematica family
checks passed. Negative searches retain the complete configuration. No existing
exports or immutable facts were overwritten, and no release/tag was created.

## Independent minimality improvements review — 2026-10-14

The requested mathematics/computer-science/architecture review and small
benchmarks are under `research/minimality_improvements_20261014/`. Production
implementation files were unchanged; the stopped 4_1 search and larger-knot
jobs were not restarted. The reviewed production source hashes are retained.

The audit confirmed a completion bug: `casoratian.build` starts just below
2^29, then uses increasing primes. Its second prime exceeds Sage's
multivariate-GCD characteristic limit. A nonconstant-denominator interpolation
reproducer succeeds at 536870909 and raises NotImplementedError at 536870923.
The certifier's descending-prime policy is the correct reuse target. Constant
high-height tests missed this failure. Other completion issues are open
order entries suppressing alternative proof routes, and a timed-out shared
Mathematica worker disabling subsequent inputs.

Matched synthetic known-divisor division benchmarks favor the annihilation
certifier's monomial-shift/denominator-cleared exact arithmetic: medians
0.26–0.62 ms versus current minimality arithmetic 15.61–16.17 ms, durable
CRT 13.06–54.12 ms, and memory-only CRT 0.74–4.31 ms. Startup/input construction
are excluded; exact candidate checks are included. Durable CRT also includes
immutable SQLite work, isolated explicitly by the memory controls. This is
known-divisor reconstruction, not unknown factor discovery or a knot timing.

For a genuine q-dependent order-three, second-exterior example, evaluated
square-box CRT took 2.33 s in one trial. The separate three-trial symbolic-prime
comparison, keeping both q and Q symbolic, took 15.05 ms durable /13.15 ms
in memory; optimized exact dependence took 12.94 ms and the current exact
baseline 24.94 ms. All modular coordinates and the characteristic-zero
universal identity were checked. These symbolic tests needed only one prime,
so they do not establish a large-height CRT crossover. They do support reusing
`annihilation_orbit_crt`-style symbolic kernels rather than assuming the current
dense interpolation is the best modular approach.

The review recommends checked numeric-q specialization at 2, 3, 5 using the
version/source-bound Ore patch and current annihilation receipts; specialized
minimality transfers under endpoint and sequence hypotheses, but specialized
positive factors alone cannot establish a generic reduction. Further reusable
ideas are primitive polynomial orbit rows/shared gauges, exact checked
milestones/source snapshots, sparse/anisotropic support, cached observability,
and the top-exterior determinant shortcut. Complete unknown-factor lifting
would still require a modular oracle, consistent factor classes, and an
exhaustive exclusion argument; quotient CRT supplies none automatically.

Authoritative raw receipts are `benchmark_receipt_e45dc61ed746d82c.json` and
`symbolic_crt_receipt_af556ffbc867e7b4.json` in the review directory. Detailed
boundaries, inputs, hashes, reproduction scripts and implementation priorities
are linked from its README. Earlier development receipts remain separate.

## Patched arithmetic, 4_1 completion and bottleneck diagnosis — 2026-10-14

Implemented shared monomial coefficient shifts and denominator-cleared exact
product/remainder checks in `aj/ore_arithmetic.py`, used by minimality and the
version-bound Ore patch. The patch accelerates multiplicative univariate sigma
maps and preserves original handling for identity, translation, multivariate
and unsupported actions. Factor-completeness fixes and the q=2,3,5 restriction
remain intact. CRT primes now descend below Sage's multivariate-GCD limit;
open boundary routes permit the alternative orientation and failed Mathematica
workers restart for later attempts. Proof manifests bind the arithmetic sources.

The certified driver now first tries numeric q=2 (`--backend ore-specialized`
selects that route alone; `--backend qhyper` forces generic Mathematica).
Numeric endpoint valuations, the actual specialized nonzero sequence germ,
exact factors, and regular residual windows are checked. Only specialized
minimality transfers to the generic operator; specialized killing factors
produce an open result, not a generic reduction. The old conditional script
is not used as a certificate. Current annihilation is independently replayed.

Validation passed 22 targeted tests, the existing Ore regression/doctest and
80-operator stress sample (no missed known factors, no returned nonfactors),
and an actual Mathematica worker death/restart test. The unbounded 4_1 run
completed and its final export `out/minimality/4_1_d17e3e0682af4175.json` passed
fresh independent replay. Its proof excludes order one through complete empty
numeric factor search and order two through a checked nonzero cofactor plus
structural absence of first-order factors. No time or degree guard was used.
This is exact algebra with a trusted complete patched factor finder, retaining
the original geometric input scope; no Lean proof is claimed.

A profiled fresh run took 3.09 s; its arithmetic/import profile is retained in
`out/minimality/profile_41.pstats` and
`out/minimality/profile_receipt_d966182a38e0998c.json`. A final unprofiled run
took 2.47 s and final fresh replay 2.50 s. Profiled costs were roughly 1.36 s
for initial Sage loading, 1.15 s for annihilation replay, 0.16 s for the complete
numeric proof, including 0.11 s for factor searches. Cumulative timings nest
and cProfile adds overhead. The earlier delay was in symbolic-q Mathematica
search; Python-side arithmetic was not its dominant cost.

The remaining arithmetic hotspot is longitude replay: 21 semilinear vector
applications and 5633 univariate fraction-GCD calls. The inverse check's matrix
entry callback redundantly recomputes a whole column once per row. A read-only
matched three-trial comparison on the pinned rank-three matrices reduced the
inverse-check median from 0.532 s to 0.178 s by computing each column once;
both inverse identities passed. This checker optimization has been measured,
not applied. Raw evidence: `out/minimality/longitude_profile_f518576d8b8f9f75.json`.

## Longitude optimization and remaining minimality cases — 2026-10-14

Applied the measured column reuse in `twobridge/certify_knot.sage`: each
semilinear application computes a whole column once, rather than once per row.
Both inverse identities remain checked. The minimality source manifest now
also binds the replay checker, quantum longitude and annihilation arithmetic
sources. All 23 targeted tests and the quantum-longitude regression suite pass;
the new regression checks the pinned 4_1 matrix and 2*rank column applications.

The remaining 5_2 and 6_1 operators are certified minimal of E-orders 4 and 5.
Both use the checked q=2 specialization transfer, complete direct searches and
exact adjoint/cofactor residual arguments. Their q=1 constraints leave only
orders {1,3} and {1,4}, so no intermediate exterior-power search is needed.
No time or degree guards were imposed. New immutable exports:
`out/minimality/5_2_8d9fa187f6043c43.json` and
`out/minimality/6_1_2ee96b986beaf133.json`. Both passed fresh independent replay
in `out/minimality/remaining_knots_optimized_replay.sqlite`, 11.70 s for the pair
including startup and annihilation replay, with no cached factor answers.
The trust boundary remains exact Sage algebra plus the version/source-bound
complete patched factor finder and the inherited geometric input scope.

Previously checked 3_1, 4_1 and 5_1 certificates are retained. The five-input
batch launched before the user's clarification had already finished (12.61 s);
its duplicate exports are preserved as historical immutable facts. After the
clarification, only 5_2 and 6_1 were independently replayed; no earlier checked
case was run again.

## Conditional serial continuation — 2026-10-14

The user authorized assuming the later stored A operators annihilate J and
continuing serially from 6_2. Added an explicit `--assume-annihilation` path:
stored operators are pinned in immutable snapshots, `annihilation.verified`
remains false, and a successful exclusion result is `conditional-minimal`,
with `minimality_verified=false`. The verifier retains the same hypothesis.
This assumes all-index annihilation from zero on f(n)=J(n+1); finite-window
producer validation does not establish that hypothesis. All 24 tests pass.

6_2 completed at q=2 and passed fresh independent replay:
`out/minimality/6_2_0f89e8b69a6f06a1.json`, conditional minimal E-order 6.
The q=1 constraints leave orders {1,5}; complete direct and adjoint searches
exclude them under the hypothesis. Its generation took 4.85 s including
startup. Continuing with 6_3; no earlier checked knot was rerun.

6_3, 7_1, 7_2 and 7_3 subsequently passed generation and fresh replay under
the same hypothesis, with minimal E-orders 7, 2, 6 and 7. 7_4 has admissible
orders {1,2,3,4,5}; the boundary-only numeric route correctly stayed open at
q=2,3,5. Its generic qHyper search was superseded after a complete independent
modular certificate passed, not after a search limit. The existing
`aj/mincert.py` generated curvature/degree-bound witnesses in about 16 s, and
`aj/mincert_check.py` independently passed every order (about 0.1 s reported
checker time). The operator was compared coefficient-for-coefficient with
the pinned input and store revision 350. Its conditional minimal E-order is 6.
Immutable copy: `out/minimality/7_4_modular_0a8a74563ddce23a.json`.

The owned serial runner now continues from 7_5 through the available stored
operators in numerical crossing order. It tries complete patched numeric
factor searches, then independently checked modular witnesses for unresolved
intermediate orders, then unbounded generic qHyper/Casoratian search if needed.
Legacy finite witness-discovery limits never prove absence; only a complete
positive proof checked independently advances as conditionally minimal.
Missing legacy JSON inputs are snapshotted from read-only operator-store
revisions. Each knot is completed and checked before the next starts.
Progress is append-only in `out/minimality/serial_assumed_progress.jsonl`.
Source archives are `serial_assumed_sources_93673ab5afc01677.zip` and the modular
source manifest `serial_modular_sources_cc93879f2a18e94f.json` in that directory.

7_5 subsequently passed fresh replay at q=2, conditional minimal E-order 9:
`out/minimality/7_5_5e54a42effb9fcbc.json`. Generation plus fresh replay took
113.72 s. The serial runner advanced to 7_6. The superseded owned 7_4 Wolfram
kernel required SIGKILL after SIGTERM was ignored; it was cleaned up, so no
orphaned symbolic search consumes resources alongside the serial continuation.

## v1.36.0: one discovery pass by default; serial run stopped — 2026-10-14

The user requested stopping the run and making full repeated discovery optional.
The owned runner and active 8_13 worker were terminated. 8_12 had completed
fresh replay before the stop (conditional minimal E-order 15, packet
`out/minimality/8_12_58669d41a9fa6b5e.json`); no result is claimed for the stopped
8_13 search. No batch has been restarted.

The supported `python3 -m minimality serial` command now skips completed pinned
results, retains exact factor/residual checks performed during discovery, and
accepts one complete checked search. `--replay-discovery` opts into a second
full run; the explicit `verify` command still repeats discovery. That repeated
run uses the same backend and is a reproducibility check, not an independent
completeness argument. Separate `aj/mincert_check.py` witness checking remains
mandatory for modular certificates in either mode. Conditional annihilation
status and source-bound immutable exports remain explicit.

Validation was deliberately small: the targeted 25-test suite took 1.47 s,
including the default/opt-in policy and mandatory checker dispatch test. On the
user's instruction, the only integration knot test was 5_2: one complete q=2
search with exact identities and residual checks, minimal E-order 4 in 4.29 s.
Packet `out/minimality/5_2_726df061e3ca1cf1.json`; no repeated discovery or large
knot test was run for this change. Repository release version is v1.36.0.

## Peripheral diagrams, U/V, and oriented longitude — 2026-10-20

Discussion retained for the later geometric audit of the 8_11 computation.
This records the construction and proposed checks; it does not claim that the
PLink/SnapPy audit below has already been performed.

### Mathematical roles and the two meanings of reduction

Our Temperley–Lieb/Jones–Wenzl and normalized quantum 6j implementation evaluates
framed diagrams. Fusion mapping groups contributions by their destination
recoupling group; fusion reducers combine them and perform exact 6j arithmetic.
These reducers are part of fusion, not the later quotient reduction. After
joining completed left/right frontiers, the runtime forms insertion moments,
applies framing corrections, and reduces columns using handle-slide relations
to construct U and V. Lê's two-bridge handlebody and slide-quotient construction
provides the geometric/module framework; it does not itself supply our explicit
8_11 matrix entries. This presentation has localized rank 14. The subsequent
stored-operator certificate must still check exact annihilation.

### The meridian is essential to U/V

The geometric construction in `twobridge/le_geometry.py` builds a parallel
push-off and adjusts meridional turns. U is intended to represent the preferred
longitude slope (linking number zero); V represents longitude plus one meridian
(linking number one). Thus V is not a second copy of the longitude alone.
The meridian also enters through the trace variable x and its eigenvalue
extension. With intermediate oriented longitude action \(\mathcal L\) and
meridian eigenvalue \(m\), the outward-boundary convention in
`quantum_longitude.oriented_longitude` reads, after coefficient extension,

\[
 U=\mathcal L+\mathcal L^{-1},\qquad
 V=t^{-1}(m\mathcal L+m^{-1}\mathcal L^{-1}),\qquad
 \mathcal L=\frac{tV-m^{-1}U}{m-m^{-1}}.
\]

These are action matrices with semilinear coefficient shifts; the inverse is
not an ordinary matrix inverse over fixed coefficients. The implementation
uses explicit trace/boundary signs and later transports/normalizes this action
to the sequence convention \(E f(n)=f(n+1)\), \(Q f(n)=q^n f(n)\),
\(EQ=qQE\). Internal names L/M must not be mistaken for our E/Q convention.

### What handedness calibration checks

`twobridge/certify_knot.sage:calibrate` tries the original and t-inverted U
coefficients. For each, `ForwardTrace` derives a predicted color-two Jones
polynomial and compares it exactly with independently stored honest J(2), using
q=t^-4. A unique match selects handedness; no match fails. An ambiguous match
requires compatible explicit handedness or the implemented two-bridge
amphichirality criterion. The candidate recurrence is not used to select the
mirror. This fixes handedness relative to the stored Jones convention; it does
not by itself prove peripheral marking, longitude orientation, or framing.
Exact semilinear inverse tests likewise do not alone identify the geometric
longitude.

### User's diagram-first PLink/SnapPy proposal

Literal correspondence with the longitude word in SnapPy's pre-existing census
presentation is NOT a requirement. Different generators, basepoints, and
simplification can yield different words for the same curve. Instead, retain
our own oriented knot diagram, longitude push-off, meridian and framing; draw
or import that geometry into PLink and send it to SnapPy. Use the resulting
manifold and record its marking relative to those same geometric curves.
The relevant target is that U and V encode our chosen lambda and lambda+mu
with the signs/framing assumed by the algebra, not equality with census words.

PLink documents “send to SnapPy” and blackboard framing coordinates. SnapPy's
`M.fundamental_group(simplify_presentation=False)` provides an unsimplified
triangulation presentation; `G.longitude()` gives the current marked longitude
word up to conjugacy. This option does not promise the original diagram's
Wirtinger generator names, nor does disabling presentation simplification
necessarily prevent every free reduction of a word.

Implementation detail to resolve in that audit: drawing the push-off as an
extra closed link component produces another cusp, rather than automatically
setting the original component's longitude marking. Carry the curve as
framing/peripheral data, or explicitly track the auxiliary component and its
filling. Record orientation and framing transport. The inspected construction
checks knot-complement identification and linking numbers 0/1, but no explicit
peripheral-marking transport certificate was found. Linking numbers support
the intended slopes within a valid parallel-push-off construction; they alone
are not a complete certificate of that construction or its marked orientation.

References: Lê, math/0407521, §§4.4 and 5.2–5.7
(https://arxiv.org/html/math/0407521v4);
PLink (https://snappy.computop.org/plink.html);
SnapPy group/peripheral APIs
(https://snappy.computop.org/manifold.html#snappy.Manifold.fundamental_group,
https://snappy.computop.org/additional_classes.html).

## Planned feature: tangle simplification relative to a fixed wall — 2026-10-22

Add a simplifier for a marked tangle in a polygonal region, relative to its
boundary and any fixed punctures or strands. A region can be cut out of a
production diagram, simplified with every boundary attachment fixed, and
glued back into the unchanged exterior. Closed peripheral and γ-components
must be retained. The objective is to reduce crossings and contraction cost
beyond the current bounded Reidemeister search.

Spherogram supplies useful algorithms: `Link.simplify('basic')` uses R-I/R-II,
`'level'` adds R-III exploration, `'pickup'` reroutes overpassing or underpassing
strands, and `'global'` combines these strategies. Its current `Tangle` API
represents general boundary data but does not expose a tangle simplifier.
The link simplifiers have no fixed-wall or protected-puncture argument, so
they cannot be applied unrestricted to our marked diagrams.

Regina's current `Tangle` class supports exactly two arcs with four boundary
endpoints and no closed components. Its `simplifyToLocalMinimum()` uses
crossing-reducing R-I/R-II moves; the stronger link simplification searches
are not exposed for tangles. It can therefore serve selected local pieces,
but does not directly represent the whole U/V input with its γ-components.

Implementation plan:

1. Represent the movable region with ordered, labelled boundary ports and
   a fixed exterior; retain puncture faces, component identities, edge
   winding data, and the recorded framing factor.
2. Adapt or wrap local Reidemeister moves so that their support is contained
   in the movable region. Extend this to region-constrained strand pickup
   and R-III exploration, with bounded temporary crossing increases.
3. Record the accepted moves and their boundary identifications. Replaying
   the record must preserve the marked relative tangle and transport the
   framing factor through each R-I move.
4. Glue the result into the original graph, check the port pairing and
   component labels, and compare exact evaluations on small regressions.
   Render before/after diagrams with punctures visible.

Acceptance means a verified reduction with the prescribed exterior fixed;
it does not assert globally minimal crossing number. Start with all six
4_1 peripheral diagrams, including zero, one, and two γ-insertions.

References:
https://snappy.computop.org/spherogram.html#spherogram.Link.simplify
https://regina-normal.github.io/engine-docs/classregina_1_1Tangle.html


## Completed 8_11 annihilation and peripheral operator: evidence index (2026-10-23)

The 20 October 2026 x8aedz run completed the exact U/V annihilation check
and the minimal peripheral relation. The later unfinished H/P_C work is
separate. Do not infer missing A/P_J certification from that later status.

Canonical local records are under `research/x8aedz_finish_811_20261019/`:

* `A_S3_independent_checks.json` and `A_backup_verified_receipt.json`: all
  14 exact residual coordinates are zero, all 210 regularity checks pass,
  and all 15 archived proof files were restored with matching SHA256 hashes.
* `P_J_completion_receipt.json`: order 13, equality with monic stored A,
  and independence of the first 13 empty-skein orbit vectors. At prime
  1000003, t=2 and M=3, a denominator-safe 13-by-13 minor is 596534.
* `P_J_backup_manifest.json` and `predeletion_completed_proof_recheck.json`:
  immutable archive identities and restoration checks for both proofs.

The S3 bucket is `jonesrec-037997917226-usw2`. The exact A certificate is
`benchmarks/x8aedz-finish811-20261019/A-verification-v1/files/A_certificate.json`,
SHA256 `dc38a7cf4eb41272c5bfc12f966bd8288d51509c3642ec1ccb05b6b88e5797f9`.
The peripheral certificate is
`benchmarks/x8aedz-finish811-20261019/P-J-verification-v1/files/results/P_J.json`,
SHA256 `2e72d5c62fb42562e95b9d803904b0bb51d0a6ceaf1657f15415ea2cc1fc1ab7`.
The first archive also retains the exact U/V matrices, input operator,
checker source and certificate database.

The local `research/symbolic_fusion_811_20261018/inputs.json` is byte-identical
to the archived input: SHA256
`6afd7b6a3199cddf26869b75fd3fd982ec6f25fbdcabcc066a270a5f760cf6b6`.
It identifies stored A revision 401, order 13. All 457100 coefficients were
compared exactly with the current database on 23 October; the paper retains
that receipt as `AJ/build/astra/evidence/8_11_current_operator_binding.json`.
The scalar minimality packet
`out/minimality/8_11_modular_2f15183fa93b1f00.json` was freshly replayed
against revision 401 on 23 October; its annihilation premise is supplied by
the completed A certificate above. The geometric input and adopted literature
are those already specified by the production formalization.

## Relative tangle enhancement implementation — 2026-10-24

The bounded relative search is implemented in `twobridge/relative_tangle.py`
and exposed as `D.enhance(method='tangle', movable=None, max_states=2000,
max_extra_crossings=2)`. It has its own durable diagram cache, leaving the
existing production enhancement and stored diagrams intact. `movable` selects
crossing labels; omitted means the whole marked diagram. The fixed exterior
crossings and edges are retained, with labelled cut ports and boundary cycles
in the move receipt. Results retain γ-components even when their last crossing
is removed, and R-I framing changes remain explicit.

The search explores marked R-I/R-II reductions, R-III moves across plateaux,
and bounded R-II births in empty disk faces. A raised diagram is explored
before its new bigon is immediately reduced. At most eight birth candidates
are considered per state. The explicit state cap bounds both search work and
queued states. Every returned move sequence is replayed against the source;
replay checks local admissibility, the fixed exterior, component inventory,
framing changes and the exact result hash. It does not claim a global minimum.

A segment joining the punctures can be used as a slit: a thin neighbourhood
of it gives the inner boundary of an annular working region. One further cut
to the outer boundary produces a disk if desired. All strand intersections
with a cut become paired labelled ports. The implementation currently selects
the region combinatorially; automatic extraction from a user-drawn PL wall remains a future extension.
The subsequent strand-pickup implementation is recorded below.

`examples/tangle_enhancement.ipynb` demonstrates all six 4_1 inputs and fixed
exteriors. `twobridge/test_relative_tangle.py` exercises the moves, exact
framed evaluation, puncture protection, component retention and rejected
receipts; `tests/geometry/test_tangle_api.py` checks dispatch and caching. The first
2,000-state searches of the six already production-enhanced inputs found no
additional crossing reductions; this is a search result, not a minimality
claim. Exact checks and move receipts are under `out/relative_tangle_4_1/`.

## Spherogram strand pickup for marked tangles — 2026-10-24

`twobridge/marked_pickup.py` now adapts Spherogram's over/under-strand
enumeration, dual graph, strand removal and crossing insertion. It is enabled
by default in `D.enhance(method='tangle')`; `pickup=False` selects only the
Reidemeister search. Version-three cache keys distinguish these results from
the earlier implementation and invalidate older R-II-birth results. Automatic
extraction from a drawn PL wall remains separate from this operation.

Each puncture is represented temporarily by a fixed collar, with alternative
collar locations tried to avoid pinning a useful strand unnecessarily. Routes
cannot cross its fixed edges. The old arc and proposed replacement must lie
in the regular neighbourhood of a connected face complex with Euler
characteristic one and zero puncture charges. The edge cochains are checked to
be exact there. Fixed exterior crossings and edges remain fixed. These
conditions allow the usual over/under-strand isotopy inside the disk.

The route record retains the actual primal edge for every dual step, since
parallel dual edges are not interchangeable. Replay checks the strand,
endpoint attachment, supporting disk, component identities, old and new
straightened connections, and coefficient transport. Exterior tails retain
their original cochain contributions. Any blackboard writhe change contributes
the corresponding framing correction. The temporary collars are removed
exactly, and no unlink component is silently discarded.

The bounded search tries up to sixteen collar placements and 128 shortest
simple routes per candidate arc, including subarcs of maximal over/under
strands. Pickup descent runs before and after the bounded Reidemeister search.
The tests include multi-crossing and writhe-changing pickups, a punctured
example with a retained γ-component, exact collar removal, fixed-wall
and puncture negative controls, and tampered-route rejection. The first
2,000-state searches still found no further reductions on the six already
production-enhanced 4_1 inputs; this does not assert that those diagrams have
minimal crossing number.

Validation also corrected the earlier temporary R-II insertion: both cut
edges now use a single potential on the empty face, so the new faces cannot
acquire spurious puncture winding. A dedicated regression checks the face
charges and the exact evaluation. Version-three caches replace the earlier
relative-search caches, and old receipts containing an R-II birth require
recomputation. This change does not alter the existing production enhancer.

## Relative enhancement budget — 2026-10-24

The public `D.enhance(method='tangle', max_states=...)` option now defaults
to 111 stored Reidemeister-search states. The worker fallback and the core
engine use the same default. An explicit `max_states=2000` requests the
larger search. Pickup descent runs before and after this search, so this
parameter is not a wall-clock bound.

Budget comparisons start independently from the unenhanced original
`Knot('3_1')` U/V diagrams, requested with `diagram(enhanced=False)`.
Inputs, replayable move receipts, and exact two-puncture skein comparisons
are saved under `out/relative_tangle_3_1/budget_comparison/`. Testing these
raw inputs also exposed proposed pickup routes whose reconnections were
not reciprocal. The pickup adapter now rejects these candidates before
native splicing; accepted results still pass replay and exact evaluation.

| Input | Original crossings | 111 states | 2,000 states |
| --- | ---: | ---: | ---: |
| Longitude | 43 | 10 | 10 |
| Longitude with one γ | 51 | 20 | 18 |
| Longitude + meridian | 28 | 9 | 9 |
| Longitude + meridian with one γ | 36 | 19 | 17 |

For longitude + meridian without γ, the larger budget also reduces the
maximum frontier from 10 to 8. All eight results passed move replay and
exact two-puncture skein evaluation against their original inputs. Both
budgets reached their state limits; these are best-found results, not
proofs of minimal crossing number. The three API tests and five marked
pickup tests pass.

### Additional trefoil budgets: 1,111 and 3,113 states

Both budgets were run independently on the same four saved unenhanced
originals. Crossing counts for (U0, U1, V0, V1) are (10, 18, 9, 17)
at both budgets, matching 2,000 states. At 3,113, V0 improves its total
frontier from 52 to 48, with maximum frontier 8 unchanged. All eight
additional results pass replay and exact two-puncture skein evaluation.
All searches reach their state limits. Full results are in
`out/relative_tangle_3_1/budget_comparison/summary_all.json`.

### Default 3,113 and the paper trefoil example

The public tangle enhancement default, worker fallback, and core default
are now 3,113 states; explicit budgets remain supported. The API default
dispatch regression passes. The trefoil section of `../AJ/aj_sol.tex` now
uses the saved 3,113-state diagrams. It displays the trefoil box, original
and enhanced U/V diagrams with zero or one γ, labelled enhanced Morse
words, and the genuine production U-left/U-right and V-left/V-right cuts.
The planar enhanced sweep and production geometric sweep are identified
separately. Literal instruction lists are exported from both records.

The example describes the two half contractions, common-channel pairing,
and moments of the γ eigenvalue for j=0,1, followed by independent slide
reduction, matrix assembly, extraction of the oriented longitude, Jones
normalization, semilinear action, and the t-to-q/index conversions. The
empty link and its coordinate vector are defined. Exact checks identify
all four enhanced evaluations with the existing raw column polynomials;
the existing trefoil checker verifies the matrix entries and recurrence.
The paper's source and figure data are under `../AJ/sol_sections/trefoil.tex`,
`../AJ/sol_figures/trefoil_construction.py`, and `../AJ/build/sol/`.

## Shared peripheral tangles and insertion cutouts — 2026-10-24

The missing connection between diagram simplification and symbolic U/V
production is now implemented. `jonesrec.Tangle.simplify()` is the relative
simplifier; `Diagram.enhance()` on a peripheral source constructs and simplifies
the shared U/V family. Named peripheral diagrams and `.split()` use that same
family. `fusion_certification.prepared_design` supplies its words to the existing
symbolic runtime. The old source route remains available with `enhance=False`.

`peripheral_cutouts.py` confines all common closing-strand turns to a lower
window and the optional positive meridian to a second window, both below the
fixed gamma slice. It checks complete-segment radial clearance of the closing
cylinder. U has an identity in the meridian slot; V has one full twist. Both
have the same left part, gamma block and right part. The meridional winding
and all boundary attachments are retained. The gamma block has no internal
Morse events and acts by its existing fused-channel eigenvalue to power j.

`tangle_words.py` marks each open boundary port with a fixed artificial curl
in the auxiliary closed graph. These markers never occur in the emitted
word. It invokes the existing marked R-I/R-II/R-III/pickup engine, then peels
the resulting open graph into a typed Morse word. The round-trip checker
verifies every boundary wire, crossing, overpass and strand colour. The two
symbolic puncture colours are retained; their R-I moves and births crossing
two nonconstant colours are excluded. Graph framing factors are transported
by t -> t^-1 to match the native F/R convention. Crossing-free components
are assigned to their own piece and preserved. The gamma slot is protected,
and a simplification interval that contains it is rejected.

Family caches include source hashes and all simplification options. U/V and
all gamma powers share them. The symbolic runtime enables exact prefix reuse
by default for cutout designs. This reuses the common right contraction and
the U-left prefix when constructing V-left. Completed historical matrix and
operator receipts are retained rather than forcibly recomputed.

### Exact benchmark

The same original and enhanced designs were run with one worker and fresh
contraction checkpoints, first using the central backend and then the default
worker-owned backend. All U/V entries agreed exactly in both runs. The
benchmark inputs, receipts, matrices and scripts are under
`out/peripheral_cutouts_benchmark/` and `out/peripheral_cutouts_benchmark_4_1/`.
The combined table is `out/peripheral_cutouts_benchmark/comparison.json`.

| Knot | Default backend, original | Default backend, shared enhanced | Peak states |
| --- | ---: | ---: | ---: |
| 3_1 | 6.28 s | 2.80 s | 944 → 64 |
| 4_1 | 108.24 s | 4.24 s | 7,216 → 220 |

Central-backend times were 1.30 → 0.52 s and 16.88 → 0.96 s. On the same
simplified designs, disabling common-piece reuse gave 0.57 s and 1.24 s,
so these tests separately measure the benefit of simplification and sharing.
One-time preparation took 18.67 s and 28.91 s; it is cached. In particular,
the first trefoil computation is slower overall, while the first 4_1
computation is already faster. These measurements do not quantify historical
financial waste or establish a speedup for 8_11.

Validation: 35 focused graph/tangle/API tests pass, together with 7 runtime
prefix/tuple-index tests. Complete central and worker-owned production runs
reproduced every U/V matrix entry for 3_1 and 4_1. A direct API check confirmed
that notebook enhancement and prepared_design supply identical Morse words.
The 8_11 geometry was also passed through the shared-cutout construction and
open-word round-trip checks with max_states=1 and pickup=False (14.46 s).
It produced supported U/V words with 368/370 instructions. This is a geometry
and interface check, not an 8_11 matrix benchmark or a default-budget timing.


## 2026-10-24 — trefoil whole-half enhancement comparison

At the user’s request, stopped the 6_1 benchmark and did not start 6_2. Then tested only 3_1 with the original gamma cut fixed, retaining both puncture strands. The ordinary left/right evaluator is unchanged.

| Variant | Preparation (s) | U/V evaluation (s) | Peak states | Measurement |
|---|---:|---:|---:|---|
| Original, no enhancement | — | 6.28 | 944 | archived |
| Original halves, independently enhanced | 47.47 | 3.44 | 64 | new |
| Localized meridian, whole halves enhanced | 36.21 | 2.94 | 64 | new |
| Meridian isolated during enhancement | 18.67 | 2.80 | 64 | archived |

All U/V entries agree exactly with the stored trefoil matrices. Old timings were read from receipts, not rerun. Preparation is cached. Whole-half enhancement uses no extra meridian boundary; the localized version moves the meridian first but still enhances the whole halves. The 2.80 versus 2.94 second difference does not establish a meaningful speed advantage from isolating the meridian. The driver, source-bound inputs, move certificates and result receipts are under `research/trefoil_half_enhancement_20261024/`. Production defaults remain unchanged.


## 2026-10-24 — whole halves versus isolated meridian through 6_2

The two methods use the same single-worker resident left/right evaluator. Completed historical cases were reused; no unenhanced implementation was rerun. All completed new U/V matrices match their independent saved references entry by entry. Original cut endpoints and puncture strands are retained by the relative simplifier.

| Knot | Whole-half evaluation (s) | Isolated-meridian evaluation (s) | Peak states: whole / isolated | Exact U/V: whole / isolated |
|---|---:|---:|---:|---|
| 3_1 | 3.44 | 2.80 | 64 / 64 | yes / yes |
| 4_1 | 6.19 | 4.24 | 248 / 220 | yes / yes |
| 5_1 | 58.06 | 48.39 | 976 / 976 | yes / yes |
| 5_2 | 3.45 | 49.64 | 64 / 3288 | yes / yes |
| 6_1 | 3.71 | ∞ | 64 / ∞ | yes / stopped |
| 6_2 | 55.81 | ∞ | 1024 / ∞ | yes / stopped |

The user changed the stopping rule to first-to-finish: the unfinished option is marked infinity, which denotes a stopped run, not nontermination. The 6_1 isolated-meridian run was stopped; its whole-half run took 3.71 seconds. Both 6_2 options were raced concurrently; whole halves won after 168.37 seconds including 110.82 seconds preparation and 55.81 seconds evaluation. The other process group was terminated.

The source-bound drivers, checkpoints, exact checks and race receipt are in `research/half_vs_meridian_20261024/`; `BASELINE_COMPARISON.md` compares the winning choices with the saved unenhanced timings and records differences in timing scope. Enhancement is not a uniform improvement over the earlier best implementations. Production defaults are unchanged.


## 2026-10-24 — 8_11 presentation and projection crossing counts

Counted exact unreduced diagrams for the Schubert residue classes 8,17 and mirror classes 10,19, with p=27. The existing constructor only accepts odd m, so q=8 is constructed by z-reflecting m=19, and q=10 by z-reflecting m=17; reflected V uses source slope -1. The planar and Morse projections are distinguished in `research/presentation_811_20261024/RESULTS.md`. Every Morse projection passed exact genericity and perturbation checks; no fusion evaluation or simplification was run.

At Morse shear +10, q=17 has U/V crossing counts 493/495, while q=8 has 411/413. At shear -10, these are 254/256 and 220/222. The paper’s planar one-gamma pictures have 680/681 crossings at q=17 and 554/555 at q=8. This shows that the selected box presentation and projection were not crossing-optimal. All four ordinary rational continued-fraction diagrams have eight crossings. No claim of global minimality, timing speedup, or an independently implemented even-q box constructor is made. The paper was not changed in this measurement.

### Planned feature: choose the two-bridge presentation and projection before evaluation

For a supplied b(p,q), enumerate the equivalent residues q and q^{-1} modulo
p. Offer the mirror residues -q and -q^{-1} as explicitly marked alternatives,
transporting the peripheral slopes, handedness and framing conventions when
reflection is used. Support even q explicitly; the current odd-parameter box
constructor must not silently truncate the shift (p-q)/2. The current
reflection construction is a valid route for the measured even-q cases, but
an independent even-q box construction remains to be implemented.

Screen candidate presentations and generic projections before expensive U/V
contraction. Record planar crossing counts separately from Morse crossing
counts, together with peak active strands and the shared gamma cut. Use these
as screening measures, then compare actual evaluation costs for promising
candidates: crossing count alone does not determine fusion support or runtime.
Preserve the punctures, cut-boundary data, peripheral slopes and framing
corrections throughout. Expose presentation/projection overrides in the API
and retain the selected construction and its certificates in the cache.

Motivating example: for 8_11, the same-handed residues are 8 and 17; residues
10 and 19 give the mirror. The measured q=8 representative at shear -10 has
220/222 U/V Morse crossings, versus 493/495 for q=17 at shear +10. The current
paper's planar diagrams with one gamma have 680/681 crossings; the q=8
representative has 554/555. Full measurements and the exact reflection used
are in `research/presentation_811_20261024/RESULTS.md`. This feature is planned;
these measurements establish neither a globally optimal diagram nor a
runtime speedup. Do not change the production default solely from these
crossing counts.


## 2026-10-24 — trefoil q comparison at fixed projection

For p=3, q=1 is its own inverse modulo 3; q=2 is the mirror, represented with the existing odd constructor by z-reflecting q=1 and reversing the source peripheral slope. No enhancement or projection search was used. Planar knot/U/V counts are 11/43/28 for q=1 and 9/46/47 for q=2. The production shear +10 gives U/V Morse counts 33/31 versus 33/35, with peak 12 active strands in both cases. Thus varying q does not improve the required U/V inputs for this trefoil construction. One gamma adds eight planar crossings to either peripheral diagram in these tests. Both ordinary rational diagrams have three crossings. Full exact results and assumptions are in `research/presentation_31_20261024/RESULTS.md`.

## 2026-10-24 — trefoil horizontal shear improves crossing counts

With b(3,1) geometry fixed, scanned 85 horizontal shears (half-integers -20 through 20 and ±50, ±100). The production compiler uses x'=x+s(y-1), leaving physical z unchanged, so the existing gamma slice is retained. Shear -5 reduces U/V Morse crossings from the +10 baseline 33/31 to 22/20, a combined reduction of 34.375%; peak active strands stays 12. Every tested half-integer from -7.5 through -3 attains this sampled minimum. Accepted words pass genericity, perturbation separation, and gamma block-straightening checks. Ten sampled shears near zero are rejected by the contiguous-block check. The compiler writhe changes from -3/-3 to -4/-4, so the matching framing correction must be retained during evaluation. No fusion evaluation or default change was made, and no global optimum or speedup is claimed. Reproducible scan and exact results: `research/shear_31_20261024/`.

Trefoil shear timing follow-up: three fresh single-worker resident runs per shear, rotated order, no enhancement, task cache disabled, half-first and prefix reuse enabled. Median U/V evaluation times: +10 = 6.158 s, -10 = 2.731 s, -5 = 2.542 s. Peak fusion states: 944, 128, 112 respectively. Geometric compilation took about 0.038 s per shear separately. All nine runs exactly reproduce both stored matrices with matching framing corrections. Thus -5 is 2.42 times faster than +10 in this matched benchmark. Receipts and driver are in `research/shear_31_20261024/`; no production default changed.


### 2026-10-24: 8_10 restart and sequence-level guessing

The operator database had no A or C entry for `8_10`. Its stored source is
an eight-crossing, three-strand Markov closure with braid word
`[-1,-1,-1,2,-1,-1,2,2]`. Thirty exact Jones values and the modular point
blocks are present. The first reconstruction prime has points reaching
color 877, which the restart reuses rather than computing a new exact prefix.

Restart command, run from the checkout:

```sh
sage -python aj/pipeline.py 8_10 --name 8_10 --stages recC,ahat,aj --procs 4
```

The explicit name is necessary on this installation: automatic KnotInfo
identification fell back to `knot_f38c6246`, which would not find the existing
`8_10` cache. That first attempt exited before doing new work. The corrected
restart has launcher PID 95031 and receipt
`out/restarts/8_10_20261024_063217/restart.json`. Its main log is beside the
receipt; stage logs are `out/pipeline/8_10_recC.log`, then
`out/pipeline/8_10_ahat.log`. At the last inspection the Habiro reconstruction
was running: the detected corner has order 19 and Q-degree 35, with 514
occupied cells and 551 required terms per point. This is a search result,
not a completed operator or a minimality certificate. The next pipeline
stage reconstructs A; the last compares its classical specialization.

The public API now exposes `K.J().guess()` and `K.C().guess()`, with
`K.guess('A')` / `K.guess('H')` delegating to them. The default modular path
binds the existing `qholo` sequence sources to `qhsolve.solve`, reuses the
selected database's point/kernel cache, and appends reconstructed operators
to the selected operator database. J may use a stored C recurrence for
modular extension; C is reconstructed from diagram evaluations and Habiro
inversion. `method='values'` retains guessing from supplied exact sequence
values, including non-knot sequences. Index transport uses the actual
sequence start, so returned operators always act with Q=q^n.

The new `examples/guess_operators.ipynb` executes both 4_1 searches and shows
the operators, exact-window counts and residuals. Options include `terms`,
`max_terms`, `max_order`, `max_degree`, `primes`, `max_points`, `workers`, and
`timeout`. `max_degree=0` uses the data-dependent degree search. A guess is
labelled `guessed`; finite-window validation does not certify all-index
annihilation or minimality.

8_10 concurrency update: at the user’s request the four-worker group was
stopped and restarted with `--procs 8`, keeping the default 30% RAM budget.
Completed point blocks and kernels remain in the database. Restart receipt:
`out/restarts/8_10_20261024_064035/restart.json` (launcher PID 97606).
Previous stage logs were archived beside that receipt.

8_10 concurrency increased from 8 to 12 workers at the user’s request.
The default 30% memory budget remains unchanged; completed point blocks
and kernel solves remain reusable. Restart receipt:
`out/restarts/8_10_20261024_065716/restart.json` (launcher PID 99432).

8_10 stopped at the user’s explicit request on 2026-10-24T11:21:52.202540.
No 8_10 pipeline/recC/ahat processes remain. Saved point blocks, kernels
and logs were retained. Stop receipt: `out/restarts/8_10_stopped_20261024_112152.json`.


## 2026-10-29 — one fusion tree for meridian and gamma insertions

Production now evaluates one shared left word and one shared right word for
adapted cutout designs. The pair is fused first, inside the gamma block, so
both insertions are diagonal. U,V channel weights are accumulated together
without constructing a V frontier or recoupling for the meridian. Both
resident and central backends use this path. Existing non-adapted designs
retain the ordinary evaluator, and word evaluation can still recouple.

All 76 U,V entries for 3_1, 4_1, 5_1 and 5_2 match the independent stored
matrices in both backends and the standalone reconstruction. Original-crossing
checks pass, along with 37 focused/runtime tests including two-worker
sharding and checkpoint restart. Source pinning and U-before-V publication
are preserved.

Seconds with one resident worker, fresh checkpoints, and the same archived
geometry/slide inputs as the earlier benchmark. Preparation and Sage startup
are excluded; worker startup and the full U,V evaluation/reduction are included.
One sample per cell, so small changes are not evidence of repeatable speedup.

| Knot | Notes, isolated | Matched old-method control | Single tree | Peak states |
|---|---:|---:|---:|---:|
| 3_1 | 2.80 | 2.56 | 2.48 | 64 |
| 4_1 | 4.24 | 3.73 | 3.68 | 220 |
| 5_1 | 48.39 | 46.19 | 37.07 | 976 |
| 5_2 | 49.64 | 47.81 | 48.69 | 3,288 |

The 5_1 matched comparison saves about 20%. The other matched differences
are only 1-3%. The historical whole-half 5_2 result remains faster at 3.45 s;
the new isolated 5_2 calculation spends 46.49 s in the common right-word
events, which the insertion change does not shorten. No enhancement strategy
or default backend changed. See `out/single_tree_insertions_20261029/REPORT.md`
and its source-bound receipts, plus `docs/algebraic_meridian.md` for reproduction.


## 2026-10-29 — common-tree rollback and 5_2 separate-tree test

At the user’s request, disabled the common-tree production default and restored
the PDF to its preceding algebraic-insertions formulation with meridian
recoupling. The ordinary runtime evaluator is again the default. The separate
algebraic method is available with `algebraic_insertions='separate'`.

Reused the fast archived whole-half 5_2 diagram and its existing gamma cut,
without a cut or enhancement search. A checked local word identity factors
the additional meridional full twist at that cut. The two left coefficient
vectors use local recoupling for the meridian and separate conversion to the
gamma tree; only one common left and one right word are evaluated.

All 32 U,V entries agree with the independent saved result in three resident
runs and the central-backend run. 38 regression tests pass, including worker
sharding and restart. Peak states remain 64.

Resident times were 3.423, 3.476, 3.320 s (median 3.423 s). The matched ordinary
whole-half control took 3.306, 3.596, 3.620 s (median 3.596 s). The earlier note
was 3.450 s. Ranges overlap, so no clear speedup is claimed. The 48.694 s
common-tree experiment used a different isolated-meridian diagram and is not
a controlled timing comparison of the insertion formulas alone.

See `out/separate_insertions_52_20261029/REPORT.md` and `summary.json` for
source-bound results, the local factorization and reproduction commands.

## 2026-10-29 — base slide closures and algebraic gamma families

Made the two base slide-closure evaluations explicit in
`symbolic_fusion_runtime.run.compute_slide_families`. The shared
`gamma_insertions.moments` routine advances retained channel weights by
successive gamma-character multiplication for both slides and peripheral
inputs. Missing cached moments reuse the completed base weights. Framing,
descent, reduction, separate-tree meridian insertion and U-before-V publication
are unchanged. The existing symbolic runtime already shared each base
contraction; this change does not eliminate previously repeated contractions.

Fresh 5_2 tests include the slide stage, rather than supplying the saved slide
polynomials used by the recent benchmarks. All twelve reconstructed slide
polynomials and all 32 U,V entries match the archived results exactly in three
baseline and three updated resident runs. A separate central run and the
saved-slide compatibility run also match. The five new regression tests and
34 existing runtime/meridian/resident tests pass, including missing-moment
resume and worker sharding.

With identical geometry, one resident worker, fresh processes/checkpoints,
no task cache and no prefix reuse, baseline times were 21.056, 19.516, 18.794 s;
updated times were 18.735, 19.032, 18.779 s. The medians are 19.516 and 18.779 s.
Ranges overlap; no clear speedup is established. The updated slide stage
takes 16.61–16.91 s and dominates the full calculation. Peak states are 1,880.
The historical 3.423 s figure excluded slides and is not a full-run comparator.

See `out/slide_base_reuse_20261029/REPORT.md` and `summary.json` for the
source-bound comparison. Reproduce with
`sage -python twobridge/benchmark_slide_reuse.py --out out/fresh-slide-reuse-52`.


### 2026-10-30: direct Q recovery of the peripheral Jones operator

`Knot(...).peripheral_operator(recovery='Q')` now recovers the action and
first empty-skein dependence directly over Q(q,Q). The default M route is
retained. Source U is even in the meridian trace alpha and V is odd. The
identities alpha^2=(1+Q)^2/Q and M*alpha=-(1+Q), followed by the basis
change gamma^j -> t^(2j)*gamma^j and q=t^-4, remove M before elimination.
The Q option checks parity and parameter descent, uses a separate cache
binding, and bypasses completed-operator shortcuts.

Exact comparison with the independently saved M-action matrices and
operator records passes for 3_1, 4_1, 5_1 and 5_2, with first-dependence
orders 2, 3, 2 and 4. This reuses the recorded U/V inputs and does not
recompute their geometric contractions. Results and source backups are
in out/direct_q_recovery_20261030. The new recovery tests and existing
peripheral cache tests pass.

### 2026-10-30: keep the peripheral operator fixed; present the Jones sequence in t

For the AJ trefoil calculation, there is no conversion to a different Jones
index after recovering the cyclic operator. Keep the computed monic operator
`Phat = E^2 - c1*E - c0` unchanged and specify the sequence presentation on
which it acts:

\[
J_{\mathfrak c}(n;t)=J(n;q)\big|_{q=t^{-4}}.
\]

The index remains `n`. Our forward shift is `E f(n)=f(n+1)` and
`Q f(n)=q^n f(n)`, with `EQ=qQE`. In the paper's geometric notation,
`L=E` and `M f(n)=t^(-2n) f(n)`, so `Q=M^2` and `LM=t^(-2)ML`.
The coefficient embedding `Phi: q -> t^(-4)` acts on sequence values and
satisfies

\[
\Phi(Ef)=E\Phi(f),\qquad \Phi(Qf)=M^2\Phi(f).
\]

This change of sequence presentation is reversible on its image. For Laurent
polynomials, replace each exponent `-4k` of `t` by exponent `k` of `q`;
the coefficient-field embedding has the corresponding inverse on its image.
The peripheral-relation theorem therefore gives `Phat in Ann(J_c)` in the
fixed geometric operator realization. Writing its coefficients using
`q=t^(-4), Q=M^2` is only a coefficient abbreviation, not a modification of
the recovered operator.

The former AJ sentence “After conversion to the Jones index” and its claimed
`J(n+1)` explanation were incorrect for this trefoil calculation. Direct
calculation from the displayed peripheral matrix gives
`-c0=p0/p2` and `-c1=p1/p2` with the displayed `p_i` exactly as written,
without shifting `Q`. The unchanged operator annihilates `J(n;t^(-4))`;
using `J(n+1)` instead fails the tested residuals. This corrects the index
conversion claim, rather than introducing another operator adjustment.

Validation: `AJ/scripts/check_trefoil_sequence_presentation.py` constructs
the cyclic coefficients from the displayed matrix, checks both coefficient
identities, and evaluates eight exact residuals directly in `t,M`. All vanish.
It also reverses the substitution on all eight Jones values exactly. The
script uses `Knot('3_1').J()` for Jones values and does not load a stored
annihilating operator. The numerical checks support the presentation; the
annihilation proof is the peripheral-relation theorem and the intertwining
identities above. Other choices of framing, handedness, normalization, or
index must likewise be stated explicitly on the sequence side before
claiming that a fixed operator annihilates that presentation.

### 2026-11-05 — Future work: insertion transport to an arbitrary regular cut

Automate transport of the actual gamma curve to an arbitrary requested cut.
For a disk containing precisely the two selected strand endpoints, choose a
connecting arc whose regular-neighborhood boundary is gamma. Construct a braid
W carrying this arc to the standard arc between adjacent endpoints, preserving
the transported surface framing. Insert the cancelling pair W and W inverse,
recouple the enclosed block, and conjugate its diagonal insertion back to the
requested basis. Endpoint adjacency alone is not the transport certificate.
This is future work, not an existing arbitrary-cut feature.

The current geometric path instead uses a specified insertion-collar height
(loop_slice, 1/2 in the trefoil audit). The horizontal shear changes the planar
projection, not that height. The compiler enumerates the Morse word, certifies
that gamma's enclosed strands form a contiguous block at that regular slice,
and emits a block_loop marker. The evaluator contracts the two halves and
recouples that block to an edge. Its channel supplies chi_e for algebraic
insertion, and the fusion-tree norms supply left-right recombination. Thus the
edge is created by recoupling after compilation, not found as an existing
geometric edge. Both routes were checked against direct explicit-loop
calculations for L_0 and L_1 in research/trefoil_cut_insertion_audit.

## 2026-11-10 — correction to §6 and the 8_5 Hajij–Levitt race

The §6 table's “Levitt” column was mislabeled. Those times came from Sage's
`colored_jones_polynomial`, as explicitly recorded in the original
`apoly/Jones Recurrence/Habiro_Factorization_8_5.ipynb`, its saved table and
`jones_worker.py`. Preserve the numbers as Sage measurements.

The user requested first-to-finish races ending at the first Hajij–Levitt
infinity, plus reuse of genuine existing Mathematica timings. Fresh 8_5
results, excluding runtime initialization, are

| Jones index | Modular fusion (s) | Mathematica (s) |
|---|---:|---:|
| 2 | 0.00416575 | 0.057402 |
| 3 | 0.00625075 | ∞ |

At N=2, stopping the launcher did not stop its kernel, which completed
later. Its actual finite time replaces the initial infinity label. At N=3,
both the kernel and subkernel PIDs were killed. An immediate monitor check
misread their transient macOS E state; recovery confirmed both gone and no
late result. No monotonic cutoff time is asserted for this recovered case.
No higher colors were run. Every completed output matches the independent
Sage polynomial coefficient for coefficient.

The existing BENCH1 Mathematica measurements for 3_1,4_1,5_1,5_2 were reused.
They compute the complete Jones prefix and then C(0)..C(kmax), kmax=3,5.
Fresh numerators match that workload and were independently checked by
rational recoupling. Their current arithmetic caches are fresh, while the
archived Mathematica kernel was warm. Both wins and losses are retained.

The measured evaluator is `skein/modjones.py`, not the public `K.J()`
cache-miss rational-function fallback. Raw results, source snapshots,
audited timing reports, code and provenance are in
`research/jones_85_hajij_levitt_20261110/`.


## 2026-11-10 — finite-interval Jones plat benchmark

For the manuscript's revised convention, use a declared 100 ms grace interval before stopping the unfinished competitor. This is a different protocol from the earlier immediate-stop race. Recomputed only Jones colors 2 and 3 with the actual sparse single-vector nested-six-plat evaluator, not the earlier three-strand Markov trace. All returned coefficients agree with the independent historical Sage values. Hajij–Levitt/fusion ratios are 5.85573 and 8.12892, respectively; both implementations finish inside 100 ms, so neither entry is infinity under this convention. Exact sources, receipts, runtime hashes and four protocol tests are in `research/jones_85_hajij_levitt_20261110/threshold-plat/`. No higher colors were run.

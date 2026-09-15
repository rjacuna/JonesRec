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
K(X₁) = R[x, x′, y] is a commutative algebra and K(X) = R[x, y]/(g): x = x′ the meridian,
y the loop around both bridges, g the sliding relation of y-degree (p+1)/2 with unit
leading coefficient. K(X) is free over R[x] on 1, y, …, y^{(p−1)/2}; the filling map to
K(S³) = R sends x, y ↦ −t² − t⁻²; the meridian acts by multiplication by x; at t = −1,
g is the Riley polynomial in Fricke coordinates. The coloured Jones is
J_K(n+1) = (−1)ⁿ φ((0,n)_T · ∅), the n-cable of the longitude on the boundary torus
pushed into X₁ and reduced modulo g — and that cable is *not* the algebra product
S_n(ℓ) of the longitude element, because parallel copies on ∂X are not stacked copies
in F × I. What the module buys is Lê's Proposition 6.1: the elements (0,a)_T · ∅ for
a ≤ (p+3)/2 are dependent over R(M), the dependence is the peripheral polynomial
β_K ∈ P of L-degree ≤ (p+1)/2, β_K is divisible by the recurrence polynomial α_K, and
ε(β_K) is M-essentially (L − 1)A_K. So the recurrence is determined by finitely many
cabled brackets, bounded by p not by n — but computing those brackets is recoupling
theory (Masbaum's 2003 twist-knot computation is exactly this), not something the
relation g alone provides.

**What exists.** `apoly/Jones Recurrence` already does the fit this suggests, and calls
it AJ-reconstruction (AHAT_FROM_A.md): order = 1 + deg_L A_K (for two-bridge knots this is
Lê's (p+1)/2), the q = 1 slice pinned to content(M)·(L − 1)·A_K with the content free,
unknown q-band fitted over F_p from a few coloured Jones windows, multi-prime CRT.
Stored `A`-recurrences: 3₁, 4₁, 5₁, 5₂, 6₁, 6₂, 6₃, 7₂, 8₁ — all two-bridge. Coloured
Jones values in the cache: those knots plus 8₅ (n ≤ 13).

**What the module adds, honestly.** (i) An unconditional order bound, (p+1)/2, that
does not depend on AJ; it coincides with 1 + deg_L A_K for every two-bridge knot since
deg_L of the Riley polynomial is (p−1)/2 whether or not it is irreducible. (ii) Nothing
about the content: Lê's equality is M-essential. (iii) The correction that matters comes
from SkeinA rather than from the module: the order must be 1 + deg_L of the *full*
A-polynomial, all components, not of Culler's geometric factors — for 8₅ that is 13,
not 9, and the 13 cached values cannot support it; the only 8₅ reconstruction ever
attempted there was the Habiro C-recurrence (order 6), which failed validation.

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

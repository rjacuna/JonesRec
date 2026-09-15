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

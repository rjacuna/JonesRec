# Lean formalisation

Active U/V implementation-matching roadmap: [FORMALIZATION_PLAN.md](../docs/plans/FORMALIZATION_PLAN.md)
(2026-10-20). Existing proof descriptions below are an inventory, not evidence
that the symbolic relative-skein U/V pipeline is already formalized.

## Riley algebra and repaired plan (2026-10-08)

`JonesRec/Character.lean` is the entry point for the algebraic development in
[`../docs/plans/PLAN.md`](../docs/plans/PLAN.md). It contains the Schubert-word evaluator, the
Laurent eigenvalue family, the general symmetry theorem, actual SL2
representations from roots, and a matrix-coordinate representation ideal.
General theorems prove the degree and unit leading coefficient for every
odd numerator, no common eigenvector for the meridian matrices at a root,
and recovery of the parameter from the product trace. `CensusGeometry.lean`
counts distinct complex parabolic parameters and constructs their representations.
`RepresentationEquivalence.lean` proves that ring maps out of the coordinate
quotient correspond to representations over every commutative coefficient ring.
The generated census covers 43 two-bridge knots with 7–9 crossings, with
separate modular irreducibility and Bezout squarefreeness certificates.

Seven explicit presentation maps onto the trefoil are checked by full word
reductions and surjectivity: Schubert presentations for 9_1, 9_6, 9_23 and
saved Wirtinger presentations for 8_5, 8_10, 8_19, 8_20. Nine integral Smith
forms verify the algebra behind the three-bridge homology table. Explicit
cokernel isomorphisms prove the group orders, cyclicity in eight cases, and
noncyclicity for 8_18.

The knot labels and identification of presentations with complements are
external input. Parabolic factors are not asserted to count complex
character curves. No Riley factor count proves a Jones recurrence's
annihilation or minimality. `NoTrefoil811.lean` rules out the specified
standard meridian map for 8_11; `MultiplicityCounterexample.lean` separates
characteristic and minimal multiplicities. `FieldMultiplicity.lean` proves
the field-extension exponent in the characteristic polynomial of multiplication.
`CharacteristicFiltration.lean` proves multiplicativity for short exact
sequences. `QuotientMultiplicity.lean` constructs the sequence for `f*g`
and proves the full exponent `e*[E:K(psi)]`; `QuotientResultant.lean` identifies
the characteristic polynomial with the Sylvester resultant. These results
hold over any field, including for nonreduced quotients.
`CyclicMultiplicity.lean` proves equality with the minimal polynomial when
the multiplier generates the entire algebra.
`SpecializationExamples.lean` checks the failure of evaluation on the full
rational-function field and a regular matrix family whose minimal degree drops.
`RegularSpecialization.lean` constructs evaluation on the localization at
polynomial denominators nonzero at the chosen point. A companion matrix
over that ring retains equality of characteristic and minimal polynomials
after specialization. This does not identify an actual knot module.

`RabinQuotient.lean` and `CoefficientCertificate.lean` check the larger
finite-field certificates through polynomial quotients and integer
coefficient lists. `gen/riley_factors.py` selects this format for 9_19,
9_21 and 9_27; it can also be generated directly with
`sage -python gen/riley_quotient_factors.py`. All arithmetic proof steps
are checked by the kernel. The corruption tests in
`../aj/test_riley_quotient_lean.py` check that altered witnesses are rejected.

After the usual Lake/mathlib setup, run `python3 gen/check_character.py --memory 16000`
from this directory to compile the development and local dependencies in
order. It runs one Lean process at a time, bounds resources, and records
source hashes and logs under `.lake/character-check*`. Generator and
regression-test commands are in `../docs/plans/PLAN.md`.

## Existing Jones and recoupling development

What the Python test suite can check is finitely many colours; what this directory adds is the quantifier.
`skein/test_identities_exact.py` verifies the engine's arithmetic identities symbolically over `ℚ(A)` for colours 1
to 10, which makes each one a theorem for those colours. The statements here are proved for **every** colour, by
induction, with Mathlib as the ambient library.

* `JonesRec/QuantumInteger.lean`
  * `qint_mul_eq` — the balanced sum the engine uses really is `(A^(2n) - A^(-2n)) / (A^2 - A^(-2))`, for all `n`
    (a telescoping sum).
  * `qint_rec` — the three-term recursion `[n+2] = (A^2 + A^(-2)) [n+1] - [n]`, for all `n`.
  * `twist_mul_inv` — a crossing and its reverse are inverse, for **all** labels, so the framing factor is a unit.
  * `kink_eq_twist_inv` — the kink factor `(-1)^n A^(n(n+2))` that the stabilisation check measures is exactly the
    inverse twist in the trivial channel, for all `n`.

* `JonesRec/SixJ.lean`
  * `sixj_orthogonality`, `sixj_inverse` — the identity the engine's `σ₂` is built on, for **every** colour and every
    pair of labels: the recoupling matrix is inverted by its transpose weighted by the two families of norms.

All of them depend on nothing beyond Lean's three standard axioms; each file prints its own `#print axioms`.

* `JonesRec/KauffmanLins.lean`
  * `orth_Y`, `orth_E` — the two fusion bases are orthogonal, with the squared norms `θ(x,n,y) θ(y,n,z) / Δ y` and
    `θ(x,e,z) θ(n,n,e) / Δ e`, **derived** from the local moves rather than posited.
  * `sixj_inverse_of_moves` — the engine's identity from the bubble move, the theta net and the recoupling theorem.

* `JonesRec/TL/Cat.lean` — **the Temperley–Lieb category, as an interface** (`TLC.TLCat K`): objects are strand
  counts, `cup n i`, `cap n i` at positions, `wr` adds a strand on the right, a loop value and a closure `tr`, with
  the planar relations (loop, two zigzags, far commutation) and the trace axioms (cyclic, Markov) — everything
  positional so that no re-association of strand counts is ever needed. Derived: the algebras `End n` with the
  cap–cups `e n i` satisfying the Temperley–Lieb relations (`tl n : JW.TL`, and `tlShift` on any block of
  strands), so `JonesWenzl.lean` applies inside the category; the closure as a Markov trace; `tr_f`, the closure
  of a Jones–Wenzl idempotent is `δ^(n-m) Δ m`. Layers 2–3 are to be written against this; layer 1 supplies models.

* `JonesRec/TL/Tensor.lean`, `TL/Tensor/` — **layer 1, model 1: the m-strands-to-n-strands (tensor) model**,
  `tensorCat A hA : TLCat K` for every `A ≠ 0`. Strands are tensor factors of `K²`; a morphism from `n` to `m`
  strands is a matrix between bit-string bases, restricted to the span of the diagram maps; `wr` is `⊗ 1`; the cup
  and cap are the Kauffman-bracket tensors; the loop value is `-(A² + A⁻²)` (`tensorCat_δ`, the engine's); the
  closure is the quantum trace, cyclic because diagram maps intertwine the pivotal weights. Every axiom of the
  interface is a `2 × 2` computation propagated by one sum decomposition; none of this uses a basis theorem, normal
  form or faithfulness (`TL/NOTES.md`). Faithfulness is proved separately (`TL/Faithful.lean`, below): for every
  `A ≠ 0` the model is isomorphic to the matchings model (`tensorIso`).

* `JonesRec/TL/Match.lean`, `TL/Match/` — **layer 1, model 2: the non-crossing matchings model**,
  `matchCat δ : TLCat K` for every `δ` (including `0`). `Hom n m` is the free `K`-module on the non-crossing perfect
  matchings of `n + m` boundary points (`diagBasis`); composition is stacking, each closed loop contributing `δ`
  (`matchCat_comp_single`); the closure of a diagram is `δ` to the number of loops of its closure
  (`matchCat_tr_single`). Diagrams are setoids on the boundary points (`Match/Part.lean`), and composition is the
  pull-back of the glued equivalence relation, so there is no path-following to terminate; associativity and the
  loop counts go through one four-layer partition (`Match/Setoid.lean`). Every diagram is the image of a positional
  word (`word_single`), so the generators span (`gen_eq_top`); `partCat` (all partitions) satisfies the axioms too,
  which shows they see planarity only through the morphisms the generators reach. The relations are complete:
  `matchCat δ` is initial (`TL/Complete.lean`, below), so every Kauffman–Lins invariant takes the same value in every
  model with loop value `δ` (`TL/KLJonesIndep.lean`), without genericity hypotheses.

* `JonesRec/TL/Fun.lean`, `TL/Complete.lean`, `TL/Complete/` — **completeness of the presentation.** `TLFun T T'`
  is a strict TL-functor (identity on objects, linear on each `Hom`, keeping composition, identities, the positional
  cups and caps and `wr`); the loop values of its ends agree (`TLFun.δ_eq`), and `TLIso` is a strict isomorphism of
  TL categories (inverse TL-functors; an isomorphism of categories, not merely an equivalence). `matchCat_initial`:
  for every field `K`, every `δ : K` and every `T : TLCat K` with `T.δ = δ` there is exactly one TL-functor
  `lift hT : matchCat δ → T`, and there is none when `T.δ ≠ δ` (`nonempty_fun_iff`). It keeps the closure (`map_tr`)
  and intertwines the mirror with any dagger of `T` (`lift_dagger`); on generated morphisms the closure is the unique
  cyclic family of functionals with the Markov property and `τ (id 0) = 1` (`TLCat.trace_eq_on_gen`). Equationally
  (`eval_eq_iff`, `tr_eval_eq_iff`): an identity between expressions in the generators holds in every `TLCat` with
  loop value `δ` iff it holds in `matchCat δ`. The proof evaluates loop-free derivations of a diagram in `T` and
  shows by a diamond lemma that the value does not depend on the derivation (`Ev.unique`,
  `TL/Complete/Ev.lean`); no normal form is chosen and no relation beyond those of `Cat.lean` is used.

* `JonesRec/TL/Faithful.lean`, with `TL/Match/Lead.lean`, `TL/Tensor/Entry.lean` — **the tensor model is the
  non-crossing Temperley–Lieb category**, for every `A ≠ 0` of every field (roots of unity, `δ = 0` and every
  characteristic included). The unique TL-functor `matchCat (-(A² + A⁻²)) → tensorCat A hA` is injective on every
  `Hom` (`faithful`), hence bijective (`bijective`), so `tensorIso : TLIso (matchCat (loopVal A)) (tensorCat A hA)`,
  the only such isomorphism (`tensorIso_unique`), keeping the closure both ways. Injectivity: bend a matrix entry into
  a labelling of the boundary points; the image of a diagram is supported on labellings opposite on its arcs and is
  nonzero at its leading labelling (`leadL`), and distinct diagrams have distinct leading labellings (`leadL_inj`).
  Consequences: the images of the non-crossing matchings form a basis of every tensor `Hom` (`Tensor.diagBasis`,
  `Tensor.finrank_HomS`), and matrices decide TL identities (`tensor_eval_eq_iff`: an identity between expressions
  in the generators holds in the tensor model at one `A ≠ 0` iff it holds in every `TLCat` with that loop value).
  `skein/test_tl_rank.py` checks the rank numerically at 33 points, roots of unity and small characteristic included.

* `JonesRec/TL/Theta.lean` and its supporting modules — **layer 3(a): the theta net is the engine's `θ`**, for
  every `T : TLCat K`. `Vertex.lean` defines the trivalent vertex `V m n p : Hom c N` (Jones–Wenzl idempotents
  `f_a ⊗ f_b` on `N = n + p + 2m` strands over `m` nested cups at position `p`, then `f_c`), its dual `Vs`, and
  `theta m n p = tr (Vs ∘ V)`. `theta_eq`: `T.theta m n p = Engine.theta A (m+p) (m+n) (n+p)` whenever
  `T.δ = -(A² + A⁻²)`, `A ≠ 0`, `A⁴ ≠ 1`, `T.δ ≠ 0` and the loop values `[k]` up to the largest label are nonzero.
  The proof is a **cap recursion**: capping the innermost arc of `V (m+1)` gives `κ (m+1) • V m` (`cap_V`), with
  `κ` a rational function of the loop values, so `theta (m+1) = κ (m+1) · theta m` and `theta 0 = Δ (n+p)`; the
  closed form telescopes to the engine's formula (`Kappa.lean`, a Chebyshev product identity and `field_simp`).
  Behind it: `JWExt.lean` (the Wenzl recursion is natural; reflected and shifted Temperley–Lieb structures, so a
  block's idempotent can be expanded on its first strand as well as its last), `Planar.lean` (far commutation of
  cups and caps with the `e`'s, the four planar facts a sandwich `cap ∘ · ∘ cup` reduces to), `Idempotents.lean`
  (caps and cups slide past idempotents on other strands; absorption between blocks; `f_a ⊗ f_b`),
  `FirstStrand.lean`, `Key.lean` (`sand_F`, the key computation: `cap₀ (f_{a+1} ⊗ f_{b+1}) cup₀` expanded by the
  two Wenzl recursions). `ThetaTensor.lean` instantiates the theorem on the tensor model. The derivation was
  checked symbolically and against the tensor model in exact arithmetic before it was formalised.

* `JonesRec/TL/Bubble.lean`, `TL/Closure.lean` — **layer 2 begins: the bubble move**, in every `T : TLCat K`.
  `bubble`: `Vs m n p ∘ V m n p = (theta m n p / Δ c) • f_c` — two vertices glued along two legs are the theta
  net over the loop value times the idempotent on the third leg — and `bubble_comp` for any continuation `Y`,
  `bubble_engine` at the engine's value. It is the scalar action `A_mul_f` of `JonesWenzl.lean` on
  `capsN ∘ (f_a ⊗ f_b) ∘ cupsN`, once that is known to lie in the `c`-strand algebra: `Closure.lean` proves that
  a cap slides through any word in the cap–cups (past far letters, absorbing loops, drifting through zigzags),
  so partial closure by a cap and a cup stays inside the Temperley–Lieb algebra (`cap_word`, `cap_A_cup_mem`,
  `capsN_A_cupsN_mem`). Checked against the tensor model in exact arithmetic as well.

* `JonesRec/TL/KLJones.lean` and its supporting modules — **the engine computes the Kauffman–Lins skein
  coloured Jones polynomial.** `jones_eq_klJones_of_qint`: for every Temperley–Lieb category `T` with a dagger and
  loop value `−(A² + A⁻²)`, with `[1], …, [30n+8] ≠ 0`, and every braid word `w` (letters `±1` on cables 1–2, `±2`
  on cables 2–3),
  `Engine.jones A w n = ((−1)^n A^{n²+2n})^{−writhe w} · ⟨closure of the n-cabled braid w, f_n on each cable⟩ / Δ_n`
  (`klJones`), the cabled crossing being the product of elementary Kauffman crossings `A·1 + A⁻¹·e_i`.
  `jones_eq_klJones_match` and `jones_eq_klJones_tensor` instantiate it in the non-crossing matchings model (where
  `⟨·⟩` is the Kauffman bracket; `Match.matchCat_tr_prod_X` gives its state sum, with explicit loop counts, for
  products of crossings) and in the tensor model; their only hypotheses are `A ≠ 0` and `[k] ≠ 0`. Behind it:
  `Crossing.lean` (elementary crossings, inverses, the mixed relations with `e`), `Braid.lean` (cabled crossings,
  naturality: they slide Jones–Wenzl idempotents, block Yang–Baxter), `Arc.lean` (an arc through a block crossing
  leaves one kink), `HalfTwist.lean` (Masbaum–Vogel's Theorem 3: a crossing on the two legs of a vertex acts by
  the engine's `twist`), `BraidRep.lean` (σ₁ is diagonal on the y-trees, σ₂ on the e-trees; in the y-basis the
  cabled crossings act by exactly `Engine.sigma1`, `Engine.sigma2`), `TreeChange.lean`, `TreeClosure.lean` (the
  closure of the cabled braid decomposes as `Σ_j Δ_j tr ρ_j`, via the fusion identity), `KLArith.lean`,
  `MatchDagger.lean` (the mirror dagger of the matchings model), `KLJonesModels.lean`. Conventions (which crossing
  is a positive letter, word order, the engine's basis and row convention) were pinned by exact comparison with
  the engine in the tensor model before any proof.
  **No dagger, no genericity for model independence** (`TL/KLJonesIndep.lean`): along the lift of
  `TL/Complete.lean`, `klJones`, `klJonesM` and `klJonesP` take the same value in every `T` with `T.δ = δ` as in
  `matchCat δ` (`Match.klJones_eq_match`, `Match.klJonesM_eq_match`, `Match.klJonesP_eq_match`; in the tensor model
  `klJones_tensor_eq_match'` and its siblings, for every `A ≠ 0`). So the engine theorems hold in every
  Temperley–Lieb category with loop value `−(A² + A⁻²)`, dagger or not (`TLCat.jones_eq_klJones_any`,
  `jonesM_eq_klJonesM_any`, `jonesP_eq_klJonesP_any`), under the genericity the engines themselves need.

* `JonesRec/Recon/` — **integrality, sharp bounds, and the reconstruction arithmetic**, for a 3-braid knot word `w`
  and colour `n` (`N = n + 1`).
  * **Integrality.** One `jonesPoly w n ∈ ℤ[A, A⁻¹]` is the engine's value at every `A ≠ 0` of every field with
    `[k] ≠ 0` for `k ≤ 3n + 1` (`jones_eq_eval_engine`, `Specialise.lean`); `3n + 1` is exactly what the engine
    divides by. The route: the engine is the Kauffman–Lins invariant in the matchings model; the three projectors
    merge into one, because the braid's permutation is a 3-cycle (`KnotMerge.lean`); the other `2n` strands are cut
    open (`CutOpen.lean`); the trace against `f_n` is the identity coefficient times `Δ_n` (`MatchAug.lean`); the
    diagram computation is done over `ℤ[A, A⁻¹]` and base-changed (`BaseChange.lean`, `Integrality.lean`).
  * **The q-variable.** Every exponent is divisible by 4 (`jonesPoly_exponent_dvd_four`, `QVariable.lean`): a
    sign-twisted Temperley–Lieb category (`Twist.lean`) gives `Engine.jones (iA) = i^{−2n·writhe} Engine.jones A`.
    So the polynomial is `jonesQ w n` in `q = A⁻⁴`, the variable `skein/modjones.py` interpolates in.
  * **Lê's degree bound with its centre** (Lê, Adv. Math. 207 (2006), Prop. 2.1): the exponents lie in
    `[−kn² − 2n(s_B − 1) − wr(n² + 2n), kn² + 2n(s_A − 1) − wr(n² + 2n)]`, with `k = |w|`, `wr` the writhe and
    `s_A`, `s_B` the circles of the all-A and all-B states (`LeBand.lean`, `TL3States.lean`, `LeCable.lean`,
    `LeWindow.lean`). It is attained at both ends on every stored 3-braid run.
  * **Coefficients** are at most `(n + 1)²·3^{n|w|}` (`abs_coeff_jonesPoly_le_lin`, `CoeffLin.lean`), from the
    discrete Cauchy bound on the unit circle (`Coeff/DFT.lean`) and a highest-weight trace formula in the tensor model
    (`Coeff/Pass.lean`, `Coeff/Sym.lean`, `Coeff/HighestWeight.lean`, `Coeff/Norm.lean`). The earlier structural
    bounds (`JonesBound.lean`) remain.
  * **Reconstruction.** Laurent Lagrange uniqueness (`LaurentInterp.lean`), the symmetric Chinese remainder theorem
    with a proved mirror of `crt_pair` (`CRT.lean`), and Wang's rational reconstruction with a proved mirror of
    `ratrec`, sound and complete (`Wang.lean`). `pipeline_sound_sharp` (`SharpSound.lean`): a candidate that agrees
    with the engine modulo each of several primes at more than `qHi − qLo` generic points with distinct `q`, when
    `∏ p > 2(n + 1)²3^{n|w|}`, is `jonesQ w n`. `jones_integrality_sharp` collects the four facts.
  * `Check.lean` and `CheckSharp.lean`, outside the library build, print the mirrors on fixed inputs;
    `aj/test_qhsolve.py` and `skein/test_sharp.py` compare them with the Python.

* **Any number of strands.** Every headline of the Recon entry has an analogue for the Markov closure of a braid on
  `m = k + 1` strands, any `k`; the 3-strand theorems are unchanged, and lemmas named `…_two` show they are the case
  `m = 3`.
  * **The engine.** A closed `m`-braid is the plat on `2m` strands with nested caps `(i, 2m + 1 − i)`: the same
    diagram, no extra crossings. `jonesP_eq_klJonesP_of_qint` (`TL/KLJonesP.lean`, with `Engine/Plat/` and
    `TL/Plat/`) says the plat engine, the mirror of `skein/modjones.py`'s, computes the Kauffman–Lins invariant of
    every plat, with any cup and cap pattern, in every Temperley–Lieb category with a dagger;
    `jonesM_eq_klJonesM_of_qint` is the `m`-strand case (`TL/KLJonesM.lean` defines the invariant).
  * **Integrality and genericity.** One `jonesPolyM k w n ∈ ℤ[A, A⁻¹]` (`Recon/MStrand/`) is the engine's value at
    every `A ≠ 0` with `[j] ≠ 0` for `j ≤ mn + 1`, the engine's own denominators (`jonesM_eq_eval_engine`,
    `Recon/Plat/Specialise.lean`).
  * **The q-variable.** Every exponent is divisible by 4 (`jonesPolyM_exponent_dvd_four`); the parity comes from
    the sign of an `m`-cycle.
  * **Lê's band with its centre** for `m` strands, with the exact cabling lemma `LAM k w n = n(s_A − 1)` on the cable
    functor of any non-crossing matching (`Recon/Le/`).
  * **Coefficients** are at most `(n + 1)^{m−1}·3^{n|w|}` (`abs_coeff_jonesPolyM_le_lin`, `Recon/CoeffM/`,
    `CoeffLinM.lean`).
  * `pipeline_sound_sharpM` and `jones_integrality_sharpM` (`Recon/SharpSoundM.lean`). `Engine/Plat/Check.lean` and
    `Recon/CheckMStrand.lean`, outside the build, print the mirrors; `skein/test_lean_engine.py` and
    `skein/test_mstrand.py` compare them with the Python.

* **Plats.** For a plat on `2b` strands with any non-crossing cup and cap pairings, the same chain. The plat is the
  trace of its cabled word and, for a knot, the projectors merge along the single component
  (`Recon/Plat/{Word,Merge}.lean`); one `jonesPolyP ∈ ℤ[A, A⁻¹]` is the plat engine's value at every `A` with
  `[k] ≠ 0` for `k ≤ bn + 1` (`Recon/Plat/{Integrality,EvalEngine}.lean`); its exponents are divisible by 4 under a
  decidable parity `PlatParity` (`Recon/Plat/QVariable.lean`), which each certified run proves; Lê's band with its
  centre (`Recon/Le/BandP.lean`); coefficients at most `(n + 1)^{b−1}·3^{n|w|}` (`abs_coeff_jonesPolyP_le_lin`,
  `CoeffLinP.lean`, from the explicit coefficients of a cabled crossing in the q-symmetric basis, `Recon/CoeffP/`),
  besides the crude bound (`Recon/Plat/Bound.lean`); `pipeline_sound_sharpP` and `jones_integrality_sharpP`
  (`SharpSoundP.lean`), with the crude-bound stage `pipeline_sound_q_leP` (`Recon/Plat/QSound.lean`).
  `Recon/CheckPlat.lean`, outside the build, prints the mirrors; `skein/test_plat_cert.py` compares them with the
  Python.

* `JonesRec/TL/TetMain.lean` and its supporting modules — **layer 3(b): the tetrahedral net is the engine's
  `Tet`**, for every `T : TLCat K`: `tetNet_eq : T.tetNet a b e c d f = Engine.tet A a b e c d f` for admissible
  labels, `T.δ = -(A² + A⁻²)`, `A ≠ 0`, `A⁴ ≠ 1` and the loop values up to the largest strand count nonzero. The
  proof follows Masbaum–Vogel (*3-valent graphs and the Kauffman bracket*, Pacific J. Math. 164, 1994), which uses
  only Wenzl's recursion, but avoids their use of the tetrahedral symmetry: all three recursions come from one face
  (`HX_Rf`, `HX_Ra`, `HX_Rd`), so `b, c, e` stay fixed and every step is an identity of maps `e → b ⊗ c`, with an
  induction on `a + d + f` down to base cases that are theta nets (`HX_base_*`). Behind it: `TetNet.lean` (padded
  vertices `PV` with the strand count free, so every recursion lives in one `Hom` type; interchange lemmas),
  `TetPlanar.lean` (a Jones–Wenzl box slides around nested cups; nested zigzags straighten), `TetLemma2.lean`,
  `TetLemma2s.lean` (Masbaum–Vogel's Lemma 2, a strand sliding from one box to another, in its six positional
  forms), `TetAssembly.lean` (the three recursions and the base), and on the Engine side `TetEngine.lean` (the KL
  sum restated, its symmetries, the one-term base), `TetCert.lean` (a telescoping certificate for the recursion of
  the KL sum, closed by `field_simp; ring`), `TetEngineRec.lean` (the recursions for `Engine.tet`).

* `JonesRec/TL/SixJTensor.lean` — **the headline, unconditionally**: `recouple_tensor`: in the tensor model, for
  `A ≠ 0` with `-(A² + A⁻²) ≠ 0` and `[k] ≠ 0` for `1 ≤ k ≤ 3n + 1`, every y-tree of the four-punctured disk is
  `∑_k Engine.sixjDirect A n j i k • (e-tree k)`. The engine's 6j table is the recoupling matrix of the diagram
  calculus, with no hypothesis beyond genericity. `sixjDirect_tensor`, `tetNet_tensor` are the companion forms.

* `JonesRec/TL/Moves.lean` and its supporting modules — **layer 2 closed: fusion trees, their pairing and
  spanning, and the `KL.Moves` instance**, in any `T : TLCat K` with a dagger. The headline is
  `recouple_of_TL`: at the engine's labels, each y-tree is the combination of the e-trees with coefficients
  `Engine.sixjDirect A n j` — the engine's table **is** the recoupling matrix of the diagram calculus — with a
  single input, the tetrahedral evaluation `hTet`, which `TetMain.tetNet_eq` (layer 3(b)) supplies. Behind it:
  * `Words.lean` — generated morphisms (spans of positional words) and the **normal form**: every generated
    morphism is a combination of cup-words after cap-words (`gen_le_NFs`, by cap sliding);
  * `Schur.lean`, `OneDim.lean` — sandwiched between idempotents, a generated map `z → z'` is `0` unless `z = z'`
    and then a multiple of `f_z` (`schur_ne`, `schur_eq`); a generated map into `f_x ⊗ f_y` from `f_z` is a
    multiple of the vertex (`oneDim`, `oneDim_s`);
  * `Fusion.lean` — the **fusion identity** `f_a ⊗ f_b = ∑_c (Δ_c/θ(a,b,c)) V_c ∘ Vs_c` (`fusion`), with the
    labelled vertices `Vg`, `Vsg`;
  * `ShiftL.lean` — `T.shiftL k`: the same category with `k` extra strands on the left, so left-whiskered
    vertices inherit every lemma; `Interchange.lean` — right whiskering `wrn` and the interchange lemmas;
  * `Dagger.lean` — the optional structure `Dagger T` (a contravariant involution with `† cup = cap`,
    compatible with `wr` and `tr`), `† f = f`, `† V = Vs`; `TensorDagger.lean` — the tensor model's dagger
    `x ↦ J^{⊗n} xᵀ J^{⊗m}`, `J = diag(1, −1)` (since the cap tensor is minus the transposed cup);
    `TensorGen.lean` — in the tensor model every morphism is generated;
  * `Trees.lean` — the two families of fusion trees, the pairing `tr(†w ∘ v)`, `pairY`/`pairE` from the bubble
    and the theta formula, spanning from fusion and one-dimensionality, and `pair_vY_vE`: a y-tree paired with an
    e-tree is the tetrahedral network `tetNet` by relabelling alone; `EngineFacts.lean` — symmetries of
    `Engine.theta`/`Engine.tet` the assembly needs.

* `JonesRec/SixJFormula.lean` — **layer 4(b): the recoupling theorem and the explicit 6j formula, from the local
  moves.** `KL.Moves` takes what layers 2 and 3 are to supply — the bubble move and theta net (`pairY`, `pairE`),
  the tetrahedral net (`pairYE`: a `y`-tree glued to an `e`-tree is `Tet`), that each family of trees spans the
  skein module (`spanY`, `spanE`), and nonzero norms — and the 6j matrix is no longer data:
  * `sixj` — `{x n y ; n z e} := Tet · Δ_e / (θ(n,n,e) θ(x,e,z))`, the Kauffman–Lins formula;
  * `expand` — **the recoupling theorem**: `vY y = ∑ e, sixj y e • vE e`; `sixj_unique` — no other coefficients
    do; `expand'` — the `e`-trees in the `y`-trees; `sixj_mul_sixj'` — the two 6j matrices are inverse;
  * `basisY`, `basisE` — both families are bases; `linIndep_Y`, `linIndep_E` from the bubble move alone;
  * `toPairing`, `sixj_inverse` — the data `KauffmanLins.lean` and `SixJ.lean` assume, now built, so their inverse
    relation and `Bridge.lean`'s `σ₂` collapse hold for the 6j symbols of the formula;
  * `sixjDirect_eq` — **the engine's table is the 6j matrix of the calculus**: with `θ`, `Δ`, `Tet` the explicit
    `Engine.theta`, `Engine.loop`, `Engine.tet` (layer 3) and the trees indexed by `channels n j`,
    `Engine.sixjDirect A n j = Matrix.of sixj`.

* `JonesRec/JonesWenzl.lean` — **the Jones–Wenzl idempotents**, from the Temperley–Lieb relations alone, in any
  algebra where `e 1, …, e (N-1)` satisfy them (`TL`) — so in every model at once. `f` is Wenzl's recursion
  `f (n+1) = f n - (Δ (n-1) / Δ n) • f n e n f n`, and for every `n` whose loop values are nonzero:
  * `key` — `e n f n e n = (Δ n / Δ (n-1)) • f (n-1) e n`, the one real step of the induction;
  * `main` — `f n` is idempotent and every cap–cup `e i` (`1 ≤ i < n`) kills it from either side;
  * `f_comm`, `absorb` — `f n` commutes with the `e j` it does not touch and swallows every smaller `f m`;
  * `unique` — it is the only element of the form `1 + (ideal of the cap–cups)` that the cap–cups kill;
  * `A_mul_f` — the `n`-strand algebra acts on `f n` by scalars, the fact the bubble move rests on;
  * `trace_f` — for any Markov trace, the closure of `f n` is the loop value: `δ ^ n τ (f n) = Δ n`;
  * `Δ_eq_loop` — with `δ = -(A² + A⁻²)` those loop values are the engine's `loop A n = (-1)^n [n+1]`.

* `JonesRec/QSeries/` — **the q-series behind the 6j table**, in `v = A²`: `qn v m` for `m ∈ ℤ`, `qfac`, the
  reciprocal factorial `rf m = 1/[m]!` (zero for `m < 0`, so sums need no bounds) and genericity `Generic v L`
  (`Basic.lean`); Racah's sum `racS` for the tetrahedron and its three-term recurrence in the row index
  (`racah_rec`, `racah_rec0`), proved by a creative-telescoping certificate (`RacahCert.lean`, a quartic exported
  verbatim from Sage and checked by `ring`), with the vanishing below the first and above the last row and the
  reduced symmetrisation identities (`Racah.lean`); and the terminating very-well-poised `₆φ₅` summation `vwp_sum`
  by a WZ certificate (`VWP.lean`). The Sage scripts that found the certificates, and the mathematics, are in
  `certificates/`.

* `JonesRec/BlockedElimination.lean` — why `rref_mod`'s deferred trailing-block update is exact: the panel's
  transformation has the shape `1 + U E`, that shape is closed under products (`mulOfForm`, `ofForm_prod`), and
  `(1 + U E) X = X + U (E X)` (`blocked_update`). `ofForm_lift` connects the elementary operations, stated with a
  rank-one selector, to the panel's selector. And the code's own bookkeeping is a theorem: the record `Z` with the
  meaning *true block = stored block + Z·S* is preserved by the three rules `rref_mod` applies to it — `Z[r] *= s;
  Z[r, kk] += s − 1` for a scaling (`meaning_scale`), `Z[i] −= m·Z[r]; Z[i, kk] −= m` for an elimination
  (`meaning_add`), a simultaneous row permutation of the stored block and `Z` (`meaning_swap`) — and read off by the
  final `A += Z·S` (`meaning_flush`); `meaning_iff_form` says this is `blocked_update` seen from the data structure.

* `JonesRec/Engine/` — **the algorithm itself**, `skein/modjones.py`'s per-colour computation, as an executable
  specification with its optimisations proved.
  * `TraceWord.lean` — `traceWord_eq`, `traceWord_runs`: the engine's `trace_word` — runs of equal letters as
    powers, diagonal generators carried as vectors that scale rows or columns, and the trace read off the last
    factor as `Σ_ab R_ab M_ba` without forming the product — equals the trace of the plain product, for every word.
  * `SigmaPower.lean` — `sigma_pow`: `σ₂ = U diag(t·g) Uᵀ diag(D)` satisfies `σ₂ʳ = U diag(tʳ·g) Uᵀ diag(D)` for
    every `r ≥ 1`, given `Uᵀ diag(D) U diag(g) = 1` — one product per run, whatever its length.
  * `RowRecurrence.lean` — the 6j tables by the three-term row recurrence, `sixj_rows_fast` row for row:
    `cramerCoeff_eq` (with a nonsingular sample system Cramer's rule returns the true coefficients — uniqueness),
    `Da_eq` (the `Da == 0` guard is exactly the vanishing of the leading coefficient), `rec_colscale` (the column
    scaling the fast path applies afterwards leaves the recurrence unchanged), and `rowsRec_eq`: the table the
    construction produces — sample columns, propagation, verification column, fallbacks — equals the directly computed
    one, every row and every column, whichever branch each row took.
  * `Bridge.lean` — `sixj_inverse_matrix`, `sigma_pow_of_recoupling`: the hypothesis of `sigma_pow` is the 6j
    inverse relation of `SixJ.lean` in matrix form, so the power collapse holds for the generator built from any
    square recoupling.
  * `Algorithm.lean` — quantum integers, factorials, loop values, `θ`, `Tet`, the recoupling coefficients, twists,
    the 6j tables directly (`sixjDirect`) and by recurrence (`sixjRec`), the generators, the Markov closure and the
    normalisation to `J(N)/[N]`, as computable definitions over any field with a chosen `A`; `sixjRec_eq` (the
    recurrence table is the direct table under `Tridiag`); and an evaluation layer that carries every matrix as a
    materialised value (`Tbl`, `toTbl`/`ofTbl`, `sixjRecTbl`, `sigma2Tbl`, `wordTbl`, `closureEval`, `jonesEval`),
    each piece proved equal to the definition it evaluates. That layer exists because of two measured facts about
    Lean's compiler — a `let` before a `fun` is re-evaluated on every call, and a definition returning a function
    type is eta-expanded — which turned a lazily evaluated product of matrices into hours; as values it is seconds.
  * `Tridiagonal.lean` — **`Tridiag` proved** (layer 5 of the recoupling plan, from layer 4). `OrthPoly.three_term`:
    rows that are orthogonal with nonzero norms and are `φ · P_r(x)` with `deg P_r = r` satisfy a three-term
    recurrence with column-independent coefficients, by the orthogonal-polynomial argument over the finite set of
    columns (a vector orthogonal to every row is zero; `x · U[r]` pairs to zero with every row two or more away).
    `tridiag_of_facts` applies it to the engine's table, and `sixjRec_eq_of_facts` makes the recurrence-built table
    equal to the direct one from `SixJFacts` alone: (O) the inverse relation for `sixjDirect` with `normG`, `normD`,
    and (P) the q-Racah polynomial structure of the explicit formula in `casimirVec`. `skein/` has checked both
    exactly over `ℚ` at `A = 3/2`, for `n ≤ 5` and every total label (61 rows, 0 failures).
  * `SixJTable.lean` — **the engine's table as Racah's sum** (layer 4a begins). The channels are `2(amin + r)`,
    `r < dimc` (`channels_eq`); `θ(n,n,2b)` and `θ(n,j,2b)` in closed form; the tetrahedron is
    `hpref(a) hpref(b) · ezpref · S(a,b)` (`tet_eq`) with `S` the sum `racS` of `QSeries/Racah.lean`; the entry is
    `{n n 2a; n j 2b} = fA(a) gB(b) S(a,b)` (`entry_eq`); the Casimir eigenvalue of channel `2b` is `racX v (v^b)`.
  * `SixJPoly.lean` — **(P) proved**: `racS_poly`, `S(amin + r, b) = S(amin, b) · R_r(x(b))` with `deg R_r = r`, by
    induction from the three-term recurrence; `sixj_poly` is `SixJFacts.poly` for `sixjDirect` at any `A` generic
    to order `5(2n + j) + 8`.
  * `SixJOrth.lean` — the matrices of (O): `M[i,k] = S(amin+i, amin+k)`, the tridiagonal `T` and the diagonal `X`
    with `T M = M X` (`T_M_eq_M_X`), the symmetry `S(a,b) = S(b,a)`, distinct Casimir eigenvalues (`racX_ne`), and
    two matrix lemmas — commuting with a diagonal of distinct entries forces diagonal, commuting with an
    irreducible tridiagonal forces scalar.
  * `SixJWeights.lean` — the weights `W(b) = fA(b)² Δ_{2b} / (θ θ)`: the closed form `Wt_eq`, the symmetrisation
    `W(a) α(a) = W(a+1) γ(a+1)` (`symW`), the single-term last row (`racS_last`) and its summand
    `W(min) W(b) F² = vwpT(b) / vwpR` (`lastrow_term`), and `gB(b)² g[2b] = c² W(b)` (`gB_sq_normG`).
  * `SixJFacts.lean` — **(O) proved, and `SixJFacts` from genericity**. `V = M D_W` satisfies `V X = T V` and
    `X V = V T`, so `V²` is scalar (`VV_scalar`); the last diagonal entry is the very-well-poised `₆φ₅` sum, so
    `λ = ([n]!³ [j]!)²` (`VV_last`); unwinding gives `sixj_orth`, the inverse relation of the engine's table.
    `sixjFacts_of_generic`, `sixjRec_eq_generic`: at every `A` generic to order `6(2n + j) + 8` the recurrence-built
    table is the direct one — no hypothesis left. `sixj_inverse_generic`: the identity `Uᵀ D U G = 1` that
    `SigmaPower.sigma_pow` takes as input, for `U = sixjRec`, from the explicit formulas alone.
  * `Check.lean` — the `#eval`s, deliberately outside the library build so that `lake build` is proofs only: runs
    all of the above over `ZMod 65537` at `A = 2376`, and `skein/test_lean_engine.py` compares every printed value with the Python engine at the same point.

### What `Engine/` assumes, and what it proves

Tridiagonality — that the Casimir of strands (2, 3), diagonal on the `e`-basis with eigenvalue
`x(e) = A^{2e+2} + A^{-2e-2}`, is **tridiagonal** in the `c`-basis, the hypothesis `Tridiag` — is no longer assumed:
`Tridiagonal.lean` proves it from the layer-4 facts `SixJFacts` (orthogonality and polynomiality of the 6j table),
and `SixJFacts.lean` proves those facts about the explicit formulas at every point `A` generic to order
`6(2n + j) + 8`, i.e. with `[k] ≠ 0` for `1 ≤ k ≤ 6(2n + j) + 8` — the engine's own `order_ok` condition on its
evaluation points, up to the constant. So `sixjRec_eq_generic` has no hypothesis about the table at all.
`rowsRec_eq` is still stated under `Tridiag`; the engine does not take it on faith at run time either: it verifies
one further column of every row and falls back to the direct formula if that fails, so the verification guards the
arithmetic, not the algebra. The one identity `SigmaPower.sigma_pow` needs, `Uᵀ D U G = 1` for the engine's
`sixjRec`, `normD`, `normG`, is `sixj_inverse_generic`, again from the explicit formulas alone. What `Engine/` still
takes from published theory is only what `SixJ.lean` and `KauffmanLins.lean` take: that these formulas *are* the
recoupling coefficients of the Kauffman–Lins calculus (layer 4b, the diagrammatic side).

Proved: everything the engine does *with* those inputs — the Cramer solve and its uniqueness, the row propagation,
the column scaling, the power collapse, the trace bookkeeping, and that the evaluators are the definitions. The
Markov closure `Σ_j Δ_j tr ρ_j(word)`, the framing correction and the division by `[N]` are the **definition** of the
algorithm's output here; that this quantity is the coloured Jones polynomial is the Reshetikhin–Turaev theory the
Python test suite checks against Sage and the exact `ℚ(A)` engine, and is not rebuilt in Lean.

Nothing above depends on evaluation: the theorems are checked when the files elaborate. The evaluation in
`Check.lean` serves a different claim — that `skein/modjones.py` *is* this algorithm — which no theorem can reach,
since there is no Lean semantics of numpy. The definitions are written to mirror the Python line for line so that the
correspondence can be audited by reading, and the differential test checks the audit: the same numbers at the same
point of the same finite field, for every layer from `[n]` to `J(N)/[N]` on three braid words. That is evidence, not
proof, and it is as strong as "implements" gets without a verified compiler in the loop.

### What `SixJ.lean` assumes, and what it proves

Assumed, as published Kauffman–Lins theory and deliberately not rebuilt: the recoupling theorem (the two fusion trees
are bases of one space, related by the 6j matrix) and the bubble identity (each basis is orthogonal for the network
pairing, with squared norms `θ(x,n,y) θ(y,n,z) / Δ y` and `θ(x,e,z) θ(n,n,e) / Δ e`).  These are the hypotheses of the
`Recoupling` structure.

Proved: the inverse relation itself.  The content is that orthogonality plus a change of basis forces the matrix to be
inverted by its weighted transpose — which is exactly why the engine may use `w` and `D` as the inverse recoupling,
and it holds for all colours, not only the ten the Python suite reaches.

`KauffmanLins.lean` then pushes the first assumption down a level.  Instead of positing that the bases are orthogonal
with those particular norms, it assumes only the two local moves of the calculus — the bubble move (gluing two
`(a,b;c)` and `(a,b;c')` vertices gives zero unless `c = c'`, and then `θ a b c / Δ c` times the identity edge) and
the theta net (closing a glued pair evaluates to `θ a b c`) — and *computes* the norms from them.  So the only things
taken on published authority are the two local moves and the recoupling theorem; the shape `θ θ / Δ` that the engine
divides by is a consequence, not an input.

`SixJFormula.lean` pushes the third assumption down as well. The recoupling theorem's *content* — that the two
fusion trees are bases of the same space — reduces, given the moves, to the statement that each family spans the
skein module of the four-punctured disk; the change-of-basis matrix is then forced, and is the explicit formula
`Tet · Δ / (θ θ)`. So the whole recoupling layer (4) is now theorems, on either route: 4(a) proves the engine's
`SixJFacts` about its explicit formulas by q-series algebra, with no diagram in sight, and 4(b) proves that those
formulas are the 6j symbols of the diagram calculus, from the moves and the spanning property.

The Jones–Wenzl idempotents themselves are formalised (`JonesWenzl.lean`): idempotence, annihilation by every
cap–cup, absorption, uniqueness, the scalar action of the `n`-strand algebra on `f n`, and the closure `Δ n`, which is
the engine's `loop`. **Nothing of the recoupling theory is assumed any more, and the engine's output is a theorem about the
diagram calculus**: `jones_eq_klJones_of_qint` says the engine computes the Kauffman–Lins skein definition of the
coloured Jones polynomial, in every Temperley–Lieb category with a dagger — in particular in the non-crossing
matchings model, where it is the Kauffman bracket of the cabled closure with Jones–Wenzl idempotents, and in the
tensor model — and, since the matchings model is initial, in every Temperley–Lieb category with the right loop
value, dagger or not (`TLCat.jones_eq_klJones_any`). The theorem holds over every field `K`; over `K = ℚ(A)`, with `A` the indeterminate, genericity is
automatic and `Engine.jones A w n` equals the Kauffman–Lins invariant as an element of `ℚ(A)`. For a knot given as the
closure of a braid on any number of strands that element is an integral Laurent polynomial in `q = A⁻⁴`, and its value
modulo every prime is the engine's (`Recon/Specialise.lean`, `Recon/QVariable.lean` for three strands;
`Recon/Plat/Specialise.lean`, `Recon/MStrand/QVariable.lean` for any number). `skein/modjones.py --certify` computes
it by interpolation modulo primes and the Chinese remainder theorem under exactly the hypotheses of
`pipeline_sound_sharp` (`Recon/SharpSound.lean`) for three strands and of `pipeline_sound_sharpM`
(`Recon/SharpSoundM.lean`) for any other number, so a certified run returns the coefficients of the Kauffman–Lins
coloured Jones polynomial. A default run stops when two successive lifts agree, and is not certified. Still outside
Lean, and classical: that the Kauffman–Lins skein invariant is the Reshetikhin–Turaev invariant of U_q(sl₂)
(Kauffman–Lins, Kirby–Melvin), and that it is a knot invariant. (That the relations of `Cat.lean` are complete is
now proved: `TL/Complete.lean`.) The
q-holonomic solver (`aj/`), which finds recurrences for these sequences, is a separate stage with its own correctness
argument (exact certificates), and its search is not part of this formalisation. The rational reconstruction it uses
is proved here, as a statement about numbers (`Recon/Wang.lean`), and so is the criterion by which a recurrence it
found is shown to be the minimal one (`Ore/`, below).

### `Ore/`: the minimal annihilator of an integral q-holonomic sequence

`f : ℕ → ℤ[q^±]` is a sequence of integral Laurent polynomials, such as the coloured Jones polynomials, and `Â` an
operator in `Dq = ℚ(q)(x)[E; x ↦ qx]` with coefficients in `ℤ[q][x]` that kills it. Is `Â` the minimal annihilator?
`JonesRec/Ore/` reduces that to finitely many facts about `Â` at `q = 1` and at rational `q = g`, which
`aj/certify_minimal.py` computes. Neither the search for `Â` nor the factor searches at `q = g` are formalised; what is
proved is that their output, if correct, settles minimality.

* `Skew.lean`, `Ann.lean`, `QShift.lean` — Ore polynomials as Mathlib's `SkewPolynomial` over `ℚ(q)(x)` (`Dq`) and,
  at `q = g`, over `ℚ(x)` (`Dg g`); exact order (`ExactOrd`), right division, no zero divisors. `ann_eq_span`: an
  annihilator of minimal order generates the annihilator left ideal, and every annihilator is a left multiple of it
  (`rightDvd_of_minimal`); `ann_eq_span_of_no_rightFactor`: it is enough that no right factor of `Â` of lower order
  kills `f`.
* `Germ.lean`, `Seq.lean` — germs of sequences at infinity as a module over the Ore ring (`E` shifts, `x` acts as
  `qᴺ`), for every `q` that is neither zero nor a root of unity (`QGeneric`); `germQ f`, the values `fAt g f` at
  `q = g`, and `germ_ne_zero_of_window`: one nonzero value past the last zero of the trailing coefficient of a
  recurrence the sequence satisfies proves its germ nonzero.
* `ZeroWindow.lean` — finite **zero** windows: a pointwise recurrence of order `d` with nonzero leading
  coefficient from a known `N₀`, plus `d` consecutive zero values there, proves a zero tail
  (`zero_tail_of_window`, `germ_eq_zero_of_window`). Checking the earlier prefix additionally gives pointwise
  zero (`zero_of_window_and_prefix`). Applied to the residual `B F` after a factorisation `P = T B`, this is
  the first step towards certified reduction of an assumed annihilator. `SingularWindow.lean` proves symbolic
  exponent separation, and `PolyAction.lean` proves pointwise Ore composition and agreement with the existing
  germ action. `aj/reduce_window.py --lean` exports conditional factor-window certificates; eight examples and
  a complete planted minimality theorem are in `Check/Reduction/`. See `aj/REDUCTION_PLAN.md`.
* `Gauss.lean`, `GaussQ.lean`, `Reduce.lean` — a Gauss lemma for Ore polynomials under reduction, and the two
  reductions. (M4) `no_rightFactor_of_spec`: if `lc(Â)` does not vanish at `q = g`, a right factor of `Â` of exact
  order `s` that kills `f` specialises to a right factor of `Â_g` of order `s` that kills `f_g`. (M5)
  `rightFactor_order_dvd_eps`: if `ε(Â) = Â|_{q=1} ∈ ℚ(M)[L]` keeps degree `r`, the order of a right factor is the
  degree of a divisor of `ε(Â)` (Garoufalidis–Koutschan, AGT 13 (2013), Prop. 4.3).
* `Divisors.lean` — the admissible orders: subset sums of the degrees in a factorisation of `ε(Â)` into irreducibles.
* `Casoratian.lean`, `ExtPow.lean` — Cauchy–Binet (not in Mathlib), Casoratians, their first-order law and their
  Plücker expansion. (M6) `extPow_rightFactor`: if `P` has a right factor of exact order `s` and `W` kills the
  Casoratian of every `s` solutions of `P`, then `W` has an order-1 right factor (Bronstein–Petkovšek).
  `extPowAnn_of_vec` proves that hypothesis on `W` from one vector identity over `ℚ(x)` built from `P`'s companion
  matrix, so no exterior-power algorithm has to be trusted. `not_smul_of_leftFactor_extPow` is the cofactor route
  (`Â_g = X R` with `X` of order 1 and `R f_g ≠ 0`; Garoufalidis–Koutschan, Thm. 4.8).
* `Minimal.lean` — (M7) `ann_eq_span_of_certificates`: `ann(f) = Dq · Â` when `f` is not eventually zero, `ε(Â)` has
  degree `r`, and for every admissible order `s` there is a `g s ∈ ℚ \ {0, ±1}` with `lc(Â)` nonzero there such
  that no right factor of `Â_{g s}` of exact order `s` kills `f_{g s}`. Discharge lemmas derive that last hypothesis
  from a complete list of order-1 candidates, a complete list of order-`s` factors, or an exterior power.

* `DCurv.lean`, `DCurvSpec.lean`, `QShiftPow.lean`, `GaussP.lean`, `DCurvGlue.lean` — **the d-curvature exclusion**,
  a way to rule out right factors of an operator over `ℚ(x)` with no factor search at all. Reduce `q = g` mod a prime
  `p ∤ g`; `ḡ` has some order `d`, so `σ` has order dividing `d` and `E^d` is central
  (`QRat.smul_eq_self_of_pow_eq_one`, `monomial_central`). A right factor of exact order `k` survives the reduction
  (`exists_rightFactor_modp`: the p-adic Gauss valuation as a `GaussData`), and then gives a monic factor of degree `k`
  of the characteristic polynomial of the matrix of `E^d` on `D/DP` (`exists_monic_factor_dmat`; the column companion
  `C` and `Φ_d = C σ(C) ⋯ σ^{d-1}(C)` — the other product order with the row companion is not sound), which survives
  scaling by `Δ = ∏ σⁱ(lc P)` and evaluation at any point `x₀` (`smul_dmat_eq_Phi0`, `exists_monic_factor_map`).
  `no_rightFactor_of_dcurv`: from the integer coefficient lists of `R`, a prime, a point `x₀` and a certificate that
  the characteristic polynomial of the `n × n` matrix `∏_{i<d} C₀(ḡⁱ x₀)` over `ZMod p` has no divisor of degree `k`,
  `R` has no right factor of order `k` over `ℚ(x)`. With the cofactor route it discharges `Hs`
  (`not_smul_of_leftFactor_noRightFactor`, `ExtPow.lean`).
* `CertFp.lean`, `Rabin.lean` — the certificate layer, all by `decide +kernel`: characteristic polynomials from values
  with LU certificates (`charpoly_eq_of_LU`), and irreducibility over `ZMod p` by a matrix form of Rabin's test
  (`irreducible_of_frobenius_matrix`: `A^{p^e} = A` along a chain of powers, and `det(A^{p^{e/ℓ}} - A) ≠ 0`).
  `Check/DCurv811*.lean`: for one explicit `12 × 12` matrix `M` over `ZMod 89` (the d-curvature of the cofactor `R`
  of `Â(8_11)` at `q = 2`, `d = 11`, `x₀ = 19`, as computed in Sage), `charpoly M = (X + 47)² f₅ g₅` with `f₅`, `g₅`
  irreducible, so no divisor has degree 3, 4, 8 or 9. That `M` is the matrix of `R(8_11)` is not yet a Lean fact.
* `ListPoly.lean`, `Check/K811/` — **the first order excluded end to end, for a real knot: order 10 of Â(8_11) at
  q = 2.** `ListPoly` stores an operator as coefficient lists and checks polynomial identities in the kernel by
  Kronecker substitution (one evaluation at `x = 2^K` with a proved coefficient bound, `eq_of_kron`; schoolbook list
  products are far too slow in the kernel). `Check/K811` holds Â(8_11) (`Row00`–`Row13`, 457,100 coefficients), the
  cofactor `R` at q = 2, the identity `C D · specAt 2 Â = X' · R` (`specAt_eq`), the link from `Check/DCurv811`'s
  matrix to `R` (`hM`), the q = 1 certificate (`eps_natDegree`; `eps_divisors`: every divisor of `ε(Â)` of degree in
  `(0, 13)` has degree in `{1, 2, 3, 10, 11, 12}`, via `M = 3` and a Rabin certificate mod 13), and the window.
  Headlines: `Hs10`; `no_order10_rightFactor` (over `ℚ(q)`: no right factor of order 10 kills `f`);
  `ann_eq_span_of_remaining` ((M7) for 8_11 with only orders 1, 2, 3, 11, 12 left as hypotheses). The hypotheses are
  `PointwiseAnn f` (Â kills `f` at every `N` over `ℚ(q)`: the operator's own certificate, outside this layer) and a
  table of 13 values of `f` at `q = 2`. Generators: `lean/gen/k811/` (regenerate byte-identically).
* `Sys/` (26 modules, about 9,400 lines) — **the complete Casoratian (system) search**: a finite certificate proves
  that an operator `P ∈ ℚ(x)[E; x ↦ gx]` has no right factor of exact order `k`. A right factor `G` makes the
  Plücker vector of `G` a hypergeometric solution of `Λ^k` of the companion system (`Pluecker.lean`), and that vector
  determines `G` (`PlErase`). Its ratio `c_G = det C_G` is pinned down to finitely many classes: twisted edge
  polynomials multiply (`Edge*`: `inForm_mul`, the q-analogue of Newton-polygon multiplicativity at 0 and ∞), the pole
  order at 0 and the degree at ∞ of the Plücker vector are bounded by an elementary tropical bound with integral dual
  certificates (`Trop`, `ValQ`), and at the finite singular orbits window unimodularity and crude Cauchy–Binet pole
  bounds give the gauge normal form (`OrbitLA`, `OrbitVal`, `Gauge`, `OrbitCert`; no Smith theory). So a right factor
  gives, for one class of the certificate, a nonzero polynomial vector of degree `≤ d` solving that class's system
  (`Thm7`); reduced mod `p` it stays nonzero (`ModP`), and an orbit-evaluation matrix that is nonsingular mod `p` rules
  it out (`OrbitEval`, `Witness`, `WitnessComp`). `no_rightFactor_of_system` (`System.lean`): from the integer
  coefficient lists of `P`, a certificate in the format of `aj/MINCERT_FORMAT.md` with kernel-checked hints
  (`SysHints`, `SysChecks`) and `SysFacts` (irreducibility of the orbit polynomials over `ℚ` and one divisibility per
  orbit, not yet discharged in Lean for real data), `P` has no right factor of exact order `k`. `Discharge.lean`:
  `Hs_of_noRightFactor` (order `s` of `Â_g` directly) and `Hs_of_cofactor` (through `Â_g = X R`). No adjoint anywhere:
  order `r − 1` is order `r − 2` of the cofactor. On 8_11 the kernel has checked every non-witness part of the order-2
  record and 3 of its 8 witnesses; the rest need less kernel memory per witness (see `out/l7/W3-review.md`).
* `Pluecker.lean`, `Adj.lean` — for the next step: a right factor `G` of order `s` of `P` makes the Plücker vector of
  `G` a hypergeometric solution of `Λˢ` of the companion system, for every `s` (`projMat_mul_comp`, `pl_hyper`,
  `pl_first`, `det_comp`), which is the starting point of a complete Casoratian search with no adjoint; `Adj.lean` is
  the adjoint as an anti-homomorphism (`adj_mul`), kept as a fallback.

What is still missing for a knot's `Â` to be certified minimal in Lean: the per-knot certificate data for the system
route, the `SysFacts` of each record, and kernel-cheap rank witnesses. The two assumptions of `certify_minimal.py`
(completeness of ore_algebra's order-1 search and the adjoint route) are no longer needed: `Sys/` replaces both. The d-curvature exclusion needs neither of the first
two, but it cannot reach every order: where the reduction mod `p` always has a factor (for `R(8_11)`, orders 1, 2, 10
and 11 at every prime tried), only a characteristic-0 argument can exclude it. All 2,834 theorems in `Ore/` use only
the three standard axioms.

## Building

Mathlib is not vendored in git, but it is on disk: `.lake/packages` is JonesRec's own copy of the packages pinned in
`lake-manifest.json` (Mathlib `v4.32.2`, Lean `v4.32.2`), made as an APFS clone of an already-built checkout — instant
and costing no space until a file diverges. It used to be a symlink into another project's `.lake/packages`; that
shared one `lake` lock between two projects, so a build in either could hang the other's `lake` without ever
spawning `lean`. Each project now has its own.

    cd lean && lake build                       # everything, including the engine specification's #eval block

On a machine without a built checkout to clone, `lake exe cache get` fetches Mathlib's prebuilt oleans for the
pinned revision.

## Directive

Mathlib constructs are preferred over bespoke ones, and published mathematics may be assumed rather than rebuilt: the
Kauffman–Lins recoupling theory is taken as given, and what is formalised is the arithmetic this implementation rests
on, where the induction is the whole content.


The reduction driver `aj/reduce_search.py --lean FILE --check-lean` composes
successive finite-window reductions with one original annihilation premise.
It supports bounded first-order discovery and supplied factors (including
nonmonic factors with Sage denominator clearing), and emits conditional
minimality for supported first-order outputs. `Ore/PackedNat.lean` proves
carry-bounded packed modular matrix multiplication and inverse certificates;
`lean/gen/packed/pilot.py` and `aj/test_packed_lean.py` exercise its kernel checks.
Full packed orbit-witness construction and higher-order minimality integration
remain outstanding; no new Habiro order drop is claimed.


Constructive annihilator certification is now available via
`aj/holonomic_state.py`: finite-state descriptions produce complete Lean
proofs for candidate operators, with the source recurrence and values proved
from the definition. `Ore/StateSequence.lean` justifies shifted-row elimination;
`Ore/Telescoping.lean` checks finite-sum telescoping with explicit support and
boundary hypotheses. `Ore/HabiroInverse.lean` proves triangular inversion,
inverse-weight support and a cleared shift identity for arbitrary sequences;
`Ore/HabiroSource.lean` connects it to the formal plat Jones source.
The Python presentation adapter and generic multivariate certificate search
exist, with one exact local elimination for the 8_9 H-source. Their full
all-index source identification, concrete boundary discharge and remaining
eliminations are unfinished. See `aj/ANN_CERT.md` for the precise proof status.
The state exporter separately checks a finite prefix before emitting
`certified_pointwise`; its germ theorem alone is not an all-index claim.


### All-index knot q-holonomicity (v1.34.0)

`Holonomic/JonesHolonomicity.lean` proves a nonzero polynomial Ore annihilator
exists for `PlatSymbolic.jones P`, for every `P` with `IsPlatKnot P`.
`Holonomic/CyclotomicHolonomicity.lean` proves the corresponding statement for
`HabiroSource.habiroFromPlat X P`. Both use Q F(n)=q^n F(n), q=A^-4.
Neither public theorem assumes a source recurrence or a guessed annihilator.
The exact whole-source lattice recipes and finite supports are proved, and
`MixedMultisumClosure.lean` completes mixed factorial summation by induction
with boundary terms retained through specialization. Final dependency audits
use only the standard three axioms.

This closes formal source identification and all-index recurrence existence.
The Python local Hhat certificate producer still needs its concrete eliminations
and boundary proofs. Executable extraction and quantitative mixed-source
order/singularity bounds for certifying a guessed operator remain separate work.

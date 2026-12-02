# The Temperley–Lieb layers: conventions and the evaluation plan

> Planning status (2026-10-20): the U/V workstream is now governed by
> [FORMALIZATION_PLAN.md](../../../docs/plans/FORMALIZATION_PLAN.md). The conventions
> and existing TL proof descriptions below remain reference material.

`Cat.lean` is the interface `TLC.TLCat K` — a Temperley–Lieb category presented by positional generators — that
layer 1 instantiates (two models) and layers 2–3 compute in. This file records the conventions and the
derivations the layer-3 evaluations will follow, so that the work can be split.

## Conventions of `TLCat`

* Objects are numbers of strands; `Hom n m` is a `K`-module; `comp x y = x ∘ y` (first `y`, then `x`).
* `cup n i : Hom n (n + 2)`, `0 ≤ i ≤ n`: insert a cup at position `i`; its two ends are strands `i + 1, i + 2`
  of the `n + 2`.  `cap n i : Hom (n + 2) n`: join strands `i + 1, i + 2`.
* `wr x`: the same diagram with one straight strand added on the right.
* `e (n + 2) (i + 1) = cup n i ∘ cap n i` is the cap–cup on strands `i + 1, i + 2` (`e_eq`); `e n i` is
  meaningful for `1 ≤ i ≤ n - 1` and is `0` otherwise.
* The relations: `loop` (`cap ∘ cup = δ`), `zig`/`zag` (the two zigzags), `cap_cap`, `cup_cup`, `cap_cup`,
  `cup_cap` (far commutation, indices `i` and `i + 2 + k`), and the trace axioms `tr_comp` (cyclic),
  `tr_zero`, `tr_wr` (an added closed strand is a loop), `tr_wr_e` (an added strand closed through a cap–cup on
  the last two strands closes the last strand of the original).
* `tl n : JW.TL K (End n)` and `tlShift n k` (the block of strands after strand `k`) make `JonesWenzl.lean`
  available: `f n m = JW.f (tl n) m` is the Jones–Wenzl idempotent on the first `m` strands of `n`, and
  `fsh n k m` the one on strands `k + 1 … k + m`.  `tr_f`: `tr n (f n m) = δ^(n - m) Δ m`.

Everything is written with the base object on the left and `+ 2 * m`, `+ 1`, … on the right, because
`n + p + 2 * (m + 1)` and `n + p + 2 * m + 2` are definitionally equal in Lean while `(a + 1) + (b + 1)` and
`a + b + 2` are not: no re-association casts are ever needed if every strand count is written as
`base + literal-built term`.

## Layer 1, model 1: the tensor model (`Tensor.lean`, `Tensor/`)

"The m strands to n strands model": a strand is a tensor factor of `V = K²`, so `n` strands is `V^{⊗n}` with basis
the bit-strings `Fin n → Fin 2`, and a map from `n` strands to `m` strands is a matrix
`Matrix (Fin m → Fin 2) (Fin n → Fin 2) K` (rows = target, so composition is the matrix product).
`Hom n m` is the span `HomS` of the diagram maps — identities, the cup and cap tensors on the last two strands,
closed under `wrM = (· ⊗ 1)` on the last factor and under products — so `End n` is the image of the
Temperley–Lieb algebra `TL_n` in `End (V^{⊗n})`, Temperley–Lieb's original operators on the spin chain.
`cupP n i = 1_i ⊗ U ⊗ 1_{n-i}` (by recursion on `n`; positions `i > n` clamp to the last one, a junk range that
`Cat.lean` never reaches), with `U = ![![0, A], ![-A⁻¹, 0]]` and the cap `C = U⁻¹`; the loop value is
`-(A² + A⁻²)`, forced by `C = U⁻¹`, and equals the engine's `-(A^(2:ℤ) + A^(-2:ℤ))` (`tensorCat_δ`; with
`A⁴ ≠ 1` the loop values `JW.Δ` are then the engine's `Engine.loop`, by `JW.Δ_eq_loop`).
The closure is the quantum trace `Tr (D^{⊗n} ·)` with `D = U Cᵀ = diag (-A², -A⁻²)`, the Kauffman-bracket
evaluation of the closure on the right; it is cyclic because every diagram map intertwines the weights `D^{⊗·}`
(`Inter`), so no basis theorem or normal form is needed anywhere. The only hypothesis is `A ≠ 0`.

The construction uses no basis theorem, normal form or faithfulness. Faithfulness is proved afterwards
(`TL/Faithful.lean`): for every `A ≠ 0`, roots of unity and `δ = 0` included, the unique TL-functor
`matchCat (-(A² + A⁻²)) → tensorCat A hA` is bijective on every `Hom` (`faithful`, `bijective`). The proof bends each
matrix entry into a labelling of the boundary points; the image of a diagram is supported on labellings opposite on
its arcs and is nonzero at a leading labelling (`leadL`, `TL/Match/Lead.lean`), and distinct diagrams have distinct
leading labellings (`leadL_inj`). So the tensor model is isomorphic to the non-crossing Temperley–Lieb category, by a
strict isomorphism of TL categories (identity on objects, inverse TL-functor; `tensorIso`, `TLIso` of
`TL/Fun.lean`), the images of the non-crossing matchings form a basis of every `Hom` (`Tensor.diagBasis`), and an
identity between expressions in the generators holds in the tensor model iff it holds in every `TLCat` with the same
loop value (`tensor_eval_eq_iff`). That trees span the skein module is not supplied here.

## Layer 1, model 2: non-crossing matchings (`Match.lean`, `Match/`)

`matchCat δ : TLCat K`, for every field `K` and every `δ : K` (including `0`): `Hom n m` is the free `K`-module on
the non-crossing perfect matchings of `n` bottom and `m` top points, composition is stacking with each closed
loop replaced by a factor `δ`, and the closure of a diagram is `δ ^ (number of loops of its closure)`.
Dictionary:
* `Part α β := Setoid (α ⊕ β)`: a diagram is the partition of its boundary points (bottom `α`, top `β`) into
  components; `idP`, `cupP n i`, `capP n i` are kernels of ℕ-labellings (labels = positions).
* `comp x y` (`x` on top of `y`): join the two partitions on the three layers `α ⊕ β ⊕ γ` and restrict to the
  outer layers. No path following: associativity is "both sides are restrictions of one four-layer join".
* `nloops x y`: the number of classes of that join that miss the outer layers — the loops created by stacking;
  `nloops_assoc` makes the `δ`-weighted composition associative.
* `ncl p`: the number of classes of `p ⊔ closer` (top `j` joined to bottom `j`) — the loops of the closure;
  `cyclic` (via the annulus of `x ∘ y`) gives `tr_comp`.
* `pos`: boundary points numbered counterclockwise (bottom left to right, then top right to left); `IsNC p`:
  every block has exactly two points and no two blocks interleave in `pos`.
The category is built for any *admissible* family of diagrams (`diagCat`: contains the generators, closed under
`comp` and `wrP`); `matchCat δ = diagCat admissible_nc δ`. `reach_iff_nc`: the non-crossing perfect matchings are
exactly the diagrams reachable from the generators, and the reduction peels an innermost arc without ever
closing a loop, so every basis diagram is a positional word with coefficient `1` (`word_single`) and the
generators span (`gen_eq_top`) for every `δ`.

**Completeness** (`TL/Complete.lean`): `matchCat δ` is the initial Temperley–Lieb category with loop value `δ`.
For every `T : TLCat K` with `T.δ = δ` there is exactly one TL-functor `lift hT : TLFun (matchCat δ) T`
(`matchCat_initial`, `lift_unique`), and there is none when `T.δ ≠ δ` (`TLFun.δ_eq`, `nonempty_fun_iff`). It keeps
the closure (`map_tr`), which is therefore not part of the functor data, and it intertwines the mirror with any
dagger of `T` (`lift_dagger`). Equivalently, an identity between expressions in the generators holds in every
`TLCat` with loop value `δ` iff it holds in `matchCat δ` (`eval_eq_iff`, `tr_eval_eq_iff`). The proof evaluates
loop-free derivations of diagrams and shows by a diamond lemma that the value does not depend on the derivation
(`Ev.unique`); no normal form is chosen. `partCat δ`, the same construction on *all* partitions, satisfies every
`TLCat` axiom too; this is consistent, since completeness concerns the morphisms the generators reach, and in
`partCat δ` those are spanned by the non-crossing matchings (`reach_iff_nc`).

## Layer 2: the vertex (definitions; the moves are theorems)

For `m, n, p : ℕ` put `a = p + m`, `b = n + m`, `c = n + p` (so `m` arcs join legs `a` and `b`, `n` join `b` and
`c`, `p` join `c` and `a`; `p + m` rather than `m + p` so that `p + 0 ≡ p` and `p + (m + 1) ≡ p + m + 1`
definitionally).  On `N = n + p + 2 * m` strands (`Vertex.lean`):

    cupsN n p : (m : ℕ) → Hom (n + p) (n + p + 2 * m)      -- m nested cups at position p
    cupsN 0 = id,  cupsN (m + 1) = cup (n + p + 2 * m) (p + m) ∘ cupsN m   (the innermost cup is inserted LAST)
    capsN n p : (m : ℕ) → Hom (n + p + 2 * m) (n + p)      -- the mirror image
    ff N a b := f N a * fsh N a b                            -- f_a ⊗ f_b, both in End N: no tensor product
    V  m n p := ff N a b ∘ cupsN m ∘ f c c                   : Hom c N        (the vertex (a, b; c))
    Vs m n p := f c c ∘ capsN m ∘ ff N a b                   : Hom N c
    theta m n p := tr c (Vs ∘ V)                             (the theta net)

After `m` cups, arc `i` joins strands `p + i` and `p + 2m + 1 - i`; the `a`-block `1 … a` holds `p` through-strands
and `m` arc ends, the `b`-block `a + 1 … N` holds `m` arc ends and `n` through-strands.  `V 0 n p = f c c = Vs 0 n p`
exactly (absorption).

**The bubble move** (`Bubble.lean`, proved): `Vs m n p ∘ V m n p = (theta m n p / Δ c) • f c c`, and for any
`Y : Hom k c`, `Vs ∘ V ∘ Y = (theta / Δ c) • (f c c ∘ Y)` (`bubble_comp`); at the engine's value the scalar is
`Engine.theta / Engine.loop` (`bubble_engine`).  It is `A_mul_f` applied to `bub := capsN ∘ ff ∘ cupsN`, an
element of the `c`-strand algebra `A (tl c) c`, with the scalar read off by `tr` and `tr_f`.  That `bub` lies in
the algebra is the **partial-closure lemma** (`Closure.lean`): a cap slides through a word in the `e`'s — past a
far letter, absorbing a loop (`δ`), or through a zigzag, drifting by one position — so `cap ∘ word ∘ cup` is a
scalar times a word on two fewer strands (`cap_word`, `cap_A_cup_mem`), and iterating over the nested cups gives
`capsN_A_cupsN_mem`.  The tetrahedral net is `tr` of two vertices and two dual vertices (layer 3(b) evaluates it).

## Layer 3(a): the theta net, by the cap recursion (`Theta.lean`; proved)

Write `cup₀ = cup N a`, `cap₀ = cap N a` for the innermost arc of `V (m + 1)` (`N = n + p + 2m`, `a = p + m`,
`b = n + m`), `F = ff (N + 2) (a + 1) (b + 1)`, `G = f (N + 2) a * fsh (N + 2) (a + 2) b`.

**Absorption** (`Idempotents.lean`, `Vertex.lean`): `cup₀ ∘ ff N a b = G ∘ cup₀`, `ff N a b ∘ cap₀ = cap₀ ∘ G`
(intertwining of the Wenzl recursion with a cap or cup placed on other strands, `JW.f_rel`), and `F * G = F = G * F`
(`JW.absorb` for the `a`-block; for the shifted `b`-block an ideal inclusion `I (tlShift (a + 2)) b ≤
I (tlShift (a + 1)) (b + 1)` by renaming letters, then `I_mul_f`).  Hence

    V (m + 1) = F ∘ cup₀ ∘ V m,     Vs (m + 1) = Vs m ∘ cap₀ ∘ F,     theta (m + 1) = tr (Vs m ∘ (cap₀ F cup₀) ∘ V m).

**The key computation** (`Key.lean`, `sand_F`), uniform in `a, b` with `rho 0 = 0`, `rho (k + 1) = Δ k / Δ (k + 1)`:

    cap₀ ∘ F ∘ cup₀ = (δ − rho a − rho b) • ff N a b + (rho a * rho b) • (ff N a b * e N a * ff N a b).

From `f (N + 2) (a + 1) = f_a − rho a • f_a e_a f_a` (Wenzl on the last strand; `e _ 0 = 0` covers `a = 0`),
`fsh (N + 2) (a + 1) (b + 1) = f_b' − rho b • f_b' e_{a+2} f_b'` with `f_b' = fsh (N + 2) (a + 2) b` (Wenzl on the
FIRST strand of the block: the reflected TL structure `JW.TL.refl` has its own `f`, which `unique` identifies with
`fsh`; `FirstStrand.lean`), the commutations `[f_a, f_b'] = [e_a, f_b'] = [f_a, e_{a+2}] = 0`, and the four planar
facts (`Planar.lean`) `cap₀ cup₀ = δ`, `cap₀ e_a cup₀ = 1` (`a ≥ 1`), `cap₀ e_{a+2} cup₀ = 1` (`b ≥ 1`),
`cap₀ e_a e_{a+2} cup₀ = e N a` (`a, b ≥ 1`; from `cup_cap` and two `zag`s).  The boundary cases are exactly where
`rho` vanishes, so no case split is needed in the statement.

**The cap recursion** (`cap_V`).  `kappa 0 = 0`,

    kappa (m + 1) = δ − rho (p + m) − rho (n + m) + rho (p + m) * rho (n + m) * kappa m

(the `rho`s of the labels `a = p + m`, `b = n + m` of the vertex `V m` being landed on), and

    cap (n + p + 2m) (p + m) ∘ V (m + 1) n p = kappa (m + 1) • V m n p.

Proof by induction on `m`: `cap₀ V (m+1) = (cap₀ F cup₀) V m`; the second term of `sand_F` is
`ff ∘ e N a ∘ V m`; for `m = 0` it is `0` (`e c p ∘ f c c = 0` by `e_mul_f`, or `e c 0 = 0`, `e c c = 0`); for
`m = m' + 1`, `e N (p + m' + 1) = cup ∘ cap` with the cap the previous innermost one, the induction hypothesis
gives `kappa m • V m'`, and `ff ∘ cup ∘ V m' = V m`.  Hence (`theta_succ`, `theta_zero`)

    theta (m + 1) n p = kappa (m + 1) · theta m n p,      theta 0 n p = tr (f c c) = Δ (n + p).

**The closed form** (`Kappa.lean`).  The Chebyshev product identity `Δ (x+1) Δ (y+1) − Δ x Δ y = Δ (x + y + 2)`
gives `kappa (m + 1) · Δ (p + m) Δ (n + m) = Δ m · Δ (m + 1 + n + p)`, and in the engine's variable
(`Δ k = (−1)^k [k + 1]`, `JW.Δ_eq_loop`) `kappa (m + 1) = −[m+1][m+n+p+2] / ([m+p+1][m+n+1])`, which is exactly the
ratio `Engine.theta A (m+1+p) (m+1+n) (n+p) / Engine.theta A (m+p) (m+n) (n+p)`; telescoping from
`Engine.theta A p n (n+p) = loop A (n+p)` gives (`theta_eq`)

    T.theta m n p = Engine.theta A (m + p) (m + n) (n + p)

for any `T : TLCat K` with `T.δ = −(A² + A⁻²)`, `A ≠ 0`, `A⁴ ≠ 1`, `T.δ ≠ 0`, and `Δ k ≠ 0` for
`k < max (m+p) (max (m+n) (n+p))` — the nonvanishing of `[m+n]! [n+p]! [m+p]!`.  The derivation was checked
symbolically (125 label triples over `ℚ(v)`) and against the tensor model in exact arithmetic before it was
formalised; the first draft of this section had `rho (p + m + 1)` in place of `rho (p + m)`, which those checks
caught.

## Layer 3(b): the tetrahedral net (`TetMain.lean`; proved)

The network (`Trees.tetNet`, fixed numerically against `Engine.tet` on 570 label sextuples before any proof):
`tetNet a b e c d f = tr_e (Y ∘ H ∘ X)` with `X = V(a,d;e)`, `H = (id_b ⊗ Vs(f,d;c)) ∘ (V(b,f;a) ⊗ id_d)`,
`Y = Vs(b,c;e)`; `⊗ id_d` is `wrn d`, `id_b ⊗ ·` is `T.shiftL b`, and one `eqH` re-associates `b + (f + d)`.
Its vertices P = X, R = V(b,f;a), S = Vs(f,d;c), Q = Y; its inner face is PRS with edges a, f, d and corner colours
m1 (at P), n2 (at R), m3 (at S).

**Source.** Masbaum–Vogel, Pacific J. Math. 164 (1994) 361–381, §3: Wenzl on one edge B of a face gives
`Tet = κ · Tet(face edges − 1) + λ λ' · Tet(B − 2)`, the first coefficient by their Lemma 4 (our `cap_V`), the
second by their Lemma 2 (a strand sliding from one box to another, factor `[i]/[i+j−1]`). They then use the
tetrahedral symmetry and a double induction.

**Our route: one face, no symmetry.** Three recursions on the inner face only — `R_f` (Wenzl on f), `R_a` when
`m3 = 0`, `R_d` when `n2 = 0` — keep `b, c, e` fixed, so each is an identity of maps `HX = H ∘ X : e → b ⊗ c`
(`HX_Rf`, `HX_Ra`, `HX_Rd`); `Y` and the trace never enter. The base (two of `m1, n2, m3` zero) is
`HX = V(b,c;e)`, so `Tet = θ(b,c,e)` by `theta_eq` (`HX_base_*`). Induction on `a + d + f`. The positional
difficulties are handled by padded vertices `PV C p m a b c` (strand count free, so all `HX` share one `Hom`
type), six positional forms of Lemma 2 (`TetLemma2`, `TetLemma2s`: no rotation or reflection exists in `TLCat`),
a box sliding around nested cups and nested zigzags (`TetPlanar`). The Engine side: the KL sum satisfies the same
recursions by a telescoping certificate (`TetCert.tet_cert_step`, `tetZ_rec`) found in sympy and closed by
`field_simp; ring`; the base sum has one term, which is `Engine.theta` (`TetEngine`).

**Checks before formalisation.** All 12 Masbaum–Vogel recursions on the network (325/325 sextuples, A = 2) and on
the KL sum (943 per recursion, labels ≤ 5, over ℚ(v)); the one-face scheme against `Engine.tet` on 7094 sextuples
(labels ≤ 7); every positional lemma in exact arithmetic on the tensor model. The formalisation found one error in
the plan (an argument order in the Engine restatement) and one missing hypothesis (`p ≤ k'` in `fsh_PV`), both
confirmed by counterexamples before being fixed.

## The engine is the Kauffman–Lins coloured Jones polynomial (`KLJones.lean`; proved)

**Statement** (`jones_eq_klJones_of_qint`): for every `T : TLCat K` with a dagger, `T.δ = −(A² + A⁻²)`,
`[k] ≠ 0` for `1 ≤ k ≤ 30n+8`, and every word `w`,
`Engine.jones A w n = ((−1)^n A^{n²+2n})^{−writhe w} · tr_{3n}(f_n ⊗ f_n ⊗ f_n ∘ cable w) / Δ_n` (`klJones`).

**Conventions** (pinned numerically against `Engine.jones` in the tensor model, exact, before any proof): a positive
letter is the cabled crossing built from `X = A·1 + A⁻¹·e_i`, a negative one from `A⁻¹·1 + A·e_i` (its inverse,
`cross_inv`); the first letter of the word is applied first; the engine's basis is the y-trees `vY` in channel
order, and its matrices act in the row convention `β ∘ vY_i = Σ_{i'} ρ[i,i'] vY_{i'}`.

**Route.** Cabled crossings are products of elementary ones (`Braid`), natural with respect to the idempotents and
satisfying block Yang–Baxter; an arc through a block crossing leaves one kink (`Arc`); hence Masbaum–Vogel's
half-twist theorem: a crossing on the legs of `V(a,b;c)` is `twist · V(b,a;c)` (`HalfTwist`, induction on the arcs,
Viro's argument). So σ₁ is diagonal on the y-trees and σ₂ (through `shiftL`) on the e-trees; the recoupling theorem
(`recouple_of_TL`) and the inverse relation give σ₂'s matrix on the y-trees as `U diag(t·g) Uᵀ D` = `Engine.sigma2`
(`BraidRep`). The closure: `f_n ⊗ f_n ⊗ f_n = Σ_{j,c} (Δ_c Δ_j/θθ) vY_c ∘ vY_c†` (fusion twice), the Gram identity,
and Schur give `tr(P ∘ cable w) = Σ_j Δ_j tr ρ_j(w)` = `Engine.closure` (`TreeClosure`, `bracket_eq`); the
normalisation is `Engine.jones_normalisation`. In `matchCat` the closure trace of a product of crossings is the
bracket state sum `Σ_s (∏ B^{±1}) δ^{loops(s)}` with the loops counted explicitly (`matchCat_tr_prod_X`).

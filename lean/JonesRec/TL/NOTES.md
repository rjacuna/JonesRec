# The Temperley–Lieb layers: conventions and the evaluation plan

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

Not supplied, deliberately: completeness of the presentation, faithfulness, or that trees span the skein module —
those are normal-form statements and belong to model 2 (non-crossing matchings).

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

Not claimed: completeness of the presentation (a unique linear functor `matchCat δ → T` for every `T` with
`T.δ = δ`, i.e. a normal form independent of the word). `partCat δ`, the same construction on *all* partitions,
satisfies every `TLCat` axiom too, so the axioms of `Cat.lean` do not see planarity.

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

## Layer 3(b): the tetrahedral net

To be planned after the theta net: the plan is the same recursion (cap the innermost arc between two legs of
one vertex, express through the idempotent recursions) applied to `Tet`, giving a recursion in one label
whose coefficients are colour-1 recoupling data, then the explicit sum by a q-series identity; the base case is
a theta net.  (Kauffman–Lins evaluate the tetrahedron by the chromatic method; Masbaum–Vogel by a recursion.)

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

## Layer 2: the vertex (definitions only; the moves are theorems)

For `m, n, p : ℕ` put `a = m + p`, `b = m + n`, `c = n + p` (so `m` arcs join legs `a` and `b`, `n` join `b` and
`c`, `p` join `c` and `a`).  On `N = n + p + 2 m` strands:

    CUPS m : Hom (n + p) (n + p + 2 m)   -- m nested cups inserted at position p
    CUPS 0 = id,  CUPS (m + 1) = cup (n + p + 2 m) (p + m) ∘ CUPS m
    CAPS m : Hom (n + p + 2 m) (n + p)   -- the mirror image
    V  m n p := (f N a * fsh N a b) ∘ CUPS m ∘ f (n + p) c        : Hom c (a + b)   (the vertex (a, b; c))
    V* m n p := f (n + p) c ∘ CAPS m ∘ (f N a * fsh N a b)        : Hom (a + b) c
    θ m n p := tr (n + p) (V* ∘ V)                                 (the theta net)

(`f N a * fsh N a b` is `f_a ⊗ f_b`: no tensor product is needed, both live in `End N`.)

The bubble move is `A_mul_f` applied to `CAPS ∘ (f_a ⊗ f_b) ∘ CUPS ∈ A (tl c) c`, with the scalar read off by
`tr`; the theta net is the definition; the tetrahedral net is `tr` of a composite of two vertices and two
dual vertices (layer 2 defines it, layer 3 evaluates it).

## Layer 3(a): the theta net, by the cap recursion

Write `V' = V (m) n p`, `V = V (m + 1) n p` (one more arc), and `cup₀ = cup (N) (a)`, `cap₀ = cap N a` the
innermost arc, where `N = n + p + 2 m`, `a = m + p`, so that `CUPS (m + 1) = cup₀ ∘ CUPS m` up to far
commutation (the innermost cup is inserted last, at the centre).  Then, with `F = f_{a+1} ⊗ f_{b+1}` and
`F' = f_a ⊗ f_b` (absorption `F ∘ cup₀ ∘ F' = F ∘ cup₀`):

    V  = F ∘ cup₀ ∘ V'                     (absorption: F swallows F' inside the arcs)
    V* = V'* ∘ cap₀ ∘ F
    θ (m + 1) n p = tr (V'* ∘ (cap₀ ∘ F ∘ cup₀) ∘ V')

**The key computation** `cap₀ ∘ (f_{a+1} ⊗ f_{b+1}) ∘ cup₀ ∈ End (N)`: expand `f_{a+1}` by Wenzl on its LAST
strand and `f_{b+1}` by Wenzl on its FIRST strand (the first-strand form is a theorem in `JonesWenzl.lean`
style: by `unique`, the reflected recursion gives the same idempotent),

    f_{a+1} = (f_a ⊗ 1) − ρ_a (f_a ⊗ 1) e_a (f_a ⊗ 1),        ρ_a = Δ (a − 1) / Δ a
    f_{b+1} = (1 ⊗ f_b) − ρ_b (1 ⊗ f_b) e_{a+2} (1 ⊗ f_b),     ρ_b = Δ (b − 1) / Δ b   (e_{a+2} is the first cap–cup of the b-block)

so with `G = f_a ⊗ 1 ⊗ 1 ⊗ f_b` (which commutes with `cap₀`, `cup₀`, `e_a`, `e_{a+2}` appropriately)

    F = G (1 − ρ_a e_a − ρ_b e_{a+2} + ρ_a ρ_b e_a e_{a+2}) G

and the four planar facts (each a two-line consequence of `loop`, `zig`, `zag`, `cap_cap`, `cup_cup`)

    cap₀ ∘ cup₀ = δ,   cap₀ ∘ e_a ∘ cup₀ = 1,   cap₀ ∘ e_{a+2} ∘ cup₀ = 1,   cap₀ ∘ e_a e_{a+2} ∘ cup₀ = e_a'

(`e_a'` the cap–cup joining the last strand of the a-block to the first of the b-block, on `N` strands) give

    cap₀ ∘ F ∘ cup₀ = F' (δ − ρ_a − ρ_b) F' + ρ_a ρ_b F' e_a' F'.

**The cap recursion.**  Define `κ 1 = δ − ρ_{p+1} − ρ_{n+1}` and
`κ (m + 1) = δ − ρ_{m+p+1} − ρ_{m+n+1} + ρ_{m+p+1} ρ_{m+n+1} κ m`.  Claim: `cap₀ ∘ V (m + 1) = κ (m + 1) • V m`.
Proof by induction on `m`: `cap₀ ∘ V (m+1) = (cap₀ F cup₀) V m = (δ − ρ − ρ') V m + ρ ρ' F' e_a' V m`, and
`F' e_a' V m = F' cup₁ (cap₁ V m) = F' cup₁ (κ m • V (m − 1)) = κ m • V m` (with `cap₁ V m` the previous
innermost cap; for `m = 0` the cap meets two strands of `f_c` and `cap₁ ∘ f_c = 0` by annihilation:
`cap ∘ f = δ⁻¹ cap ∘ e ∘ f = 0`).  Hence

    θ (m + 1) n p = κ (m + 1) · θ m n p,      θ 0 n p = tr (f_c) = Δ (n + p).

**The closed form.**  With `Δ k = (−1)^k [k + 1]` (`Δ_eq_loop`), `κ m = Δ (m − 1) Δ (m + c) / (Δ (a − 1) Δ (b − 1))`
(a `field_simp; ring` identity in `v = A²` after `qn`-expansion: the three-term identity
`Δ_{m-1} Δ_{m+c} = δ Δ_{a-1} Δ_{b-1} − Δ_{a-2} Δ_{b-1} − Δ_{b-2} Δ_{a-1} + Δ_{m-2} Δ_{m+c-1}`), and the product
telescopes to the engine's

    Engine.theta A a b c = (−1)^{m+n+p} [m+n+p+1]! [m]! [n]! [p]! / ([m+n]! [n+p]! [m+p]!).

## Layer 3(b): the tetrahedral net

To be planned after the theta net: the plan is the same recursion (cap the innermost arc between two legs of
one vertex, express through the idempotent recursions) applied to `Tet`, giving a recursion in one label
whose coefficients are colour-1 recoupling data, then the explicit sum by a q-series identity; the base case is
a theta net.  (Kauffman–Lins evaluate the tetrahedron by the chromatic method; Masbaum–Vogel by a recursion.)

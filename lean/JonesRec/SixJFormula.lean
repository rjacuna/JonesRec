import JonesRec.KauffmanLins
import JonesRec.Engine.SixJTable

/-!
# Layer 4(b): the recoupling theorem and the explicit 6j formula, from the local moves

`SixJ.lean` and `KauffmanLins.lean` take the recoupling theorem as given, with the 6j matrix `F` as data. Here the
6j symbol is **defined** by the Kauffman–Lins formula

    {x n y ; n z e} = Tet[x n y ; n z e] · Δ_e / (θ(n,n,e) θ(x,e,z)),

and the recoupling theorem is **proved**: the `y`-trees expand in the `e`-trees with exactly these coefficients, the
coefficients are unique, both families of trees are bases, and the two 6j matrices (each family in the other) are
inverse to each other. The inputs, in `Moves`, are what layers 2 and 3 are to supply:

* the **bubble move** and the **theta net** (`pairY`, `pairE`), as in `KauffmanLins.lean`;
* the **tetrahedral net**: a `y`-tree glued to an `e`-tree evaluates to `Tet` (`pairYE`);
* that each family of trees **spans** the skein module of the four-punctured disk (`spanY`, `spanE`);
* genericity: the norms `θ θ / Δ` are nonzero.

The engine side: when the network values are the explicit formulas of `Engine/Algorithm.lean` (the explicit `θ`
and `Tet` are layer 3), the recoupling matrix of the calculus **is** `Engine.sixjDirect` (`sixjDirect_eq`). So the
table the engine computes, and everything `Engine/` proves about it, is the 6j matrix of the diagram calculus.
-/

namespace JonesRec
namespace KL

open Finset

variable {K Lab V Y E : Type*} [Field K] [DecidableEq Lab] [AddCommGroup V] [Module K V]
variable [Fintype Y] [DecidableEq Y] [Fintype E] [DecidableEq E]

/-- The Kauffman–Lins data of one recoupling, with the network evaluations as inputs and the 6j matrix **not** among
them: two families of trees between the outer labels `x` and `z` through three colour-`n` strands, the pairing by
gluing and closing, and what the local moves say it evaluates to on trees of the same family (bubble, then theta)
and on trees of different families (the tetrahedron). -/
structure Moves (K Lab V Y E : Type*) [Field K] [DecidableEq Lab] [AddCommGroup V] [Module K V]
    [Fintype Y] [DecidableEq Y] [Fintype E] [DecidableEq E] where
  /-- The theta net of an admissible triple. -/
  θ : Lab → Lab → Lab → K
  /-- The loop value `Δ c`. -/
  Δ : Lab → K
  /-- The tetrahedral net `Tet[x n y ; n z e]`, as a function of the two inner labels. -/
  tet : Lab → Lab → K
  /-- The left outer label. -/
  x : Lab
  /-- The colour of the strands. -/
  n : Lab
  /-- The right outer label. -/
  z : Lab
  /-- The middle label of a `y`-tree. -/
  yl : Y → Lab
  /-- The channel of an `e`-tree. -/
  el : E → Lab
  yl_inj : Function.Injective yl
  el_inj : Function.Injective el
  /-- Gluing two trees along their boundary and evaluating. -/
  pair : V →ₗ[K] V →ₗ[K] K
  vY : Y → V
  vE : E → V
  /-- Bubble the `(n, z)` vertices, then close the `(x, n)` pair into a theta net. -/
  pairY : ∀ y y', pair (vY y) (vY y')
      = (if yl y = yl y' then θ n z (yl y) / Δ (yl y) else 0) * θ x n (yl y)
  /-- Bubble the `(n, n)` vertices, then close the `(x, ·, z)` pair into a theta net. -/
  pairE : ∀ e e', pair (vE e) (vE e')
      = (if el e = el e' then θ n n (el e) / Δ (el e) else 0) * θ x (el e) z
  /-- A `y`-tree glued to an `e`-tree is the tetrahedral net. -/
  pairYE : ∀ y e, pair (vY y) (vE e) = tet (yl y) (el e)
  /-- The `e`-trees span the skein module. -/
  spanE : ∀ v : V, v ∈ Submodule.span K (Set.range vE)
  /-- The `y`-trees span the skein module. -/
  spanY : ∀ v : V, v ∈ Submodule.span K (Set.range vY)
  /-- Genericity: the squared norms of the `y`-trees are nonzero. -/
  normY_ne : ∀ y, θ x n (yl y) * θ n z (yl y) / Δ (yl y) ≠ 0
  /-- Genericity: the squared norms of the `e`-trees are nonzero. -/
  normE_ne : ∀ e, θ n n (el e) * θ x (el e) z / Δ (el e) ≠ 0

variable (d : Moves K Lab V Y E)

/-- The squared norm of a `y`-tree, `θ(x,n,y) θ(y,n,z) / Δ y`, in the shape the bubble move produces it. -/
def nY (y : Y) : K := d.θ d.n d.z (d.yl y) / d.Δ (d.yl y) * d.θ d.x d.n (d.yl y)

/-- The squared norm of an `e`-tree, `θ(n,n,e) θ(x,e,z) / Δ e`. -/
def nE (e : E) : K := d.θ d.n d.n (d.el e) / d.Δ (d.el e) * d.θ d.x (d.el e) d.z

theorem nY_ne (y : Y) : nY d y ≠ 0 := by
  have := d.normY_ne y; unfold nY; intro h; apply this; rw [← h]; ring

theorem nE_ne (e : E) : nE d e ≠ 0 := by
  have := d.normE_ne e; unfold nE; intro h; apply this; rw [← h]; ring

theorem θnn_ne (e : E) : d.θ d.n d.n (d.el e) ≠ 0 := by
  have := d.normE_ne e; intro h; apply this; rw [h]; simp

theorem θxez_ne (e : E) : d.θ d.x (d.el e) d.z ≠ 0 := by
  have := d.normE_ne e; intro h; apply this; rw [h]; simp

theorem Δe_ne (e : E) : d.Δ (d.el e) ≠ 0 := by
  have := d.normE_ne e; intro h; apply this; rw [h]; simp

theorem orthY (y y' : Y) : d.pair (d.vY y) (d.vY y') = if y = y' then nY d y else 0 := by
  rw [d.pairY y y']
  by_cases h : y = y'
  · subst h; rw [if_pos rfl, if_pos rfl, nY]
  · have hne : d.yl y ≠ d.yl y' := fun hy => h (d.yl_inj hy)
    rw [if_neg hne, if_neg h, zero_mul]

theorem orthE (e e' : E) : d.pair (d.vE e) (d.vE e') = if e = e' then nE d e else 0 := by
  rw [d.pairE e e']
  by_cases h : e = e'
  · subst h; rw [if_pos rfl, if_pos rfl, nE]
  · have hne : d.el e ≠ d.el e' := fun he => h (d.el_inj he)
    rw [if_neg hne, if_neg h, zero_mul]

/-- **The 6j symbol**, by the Kauffman–Lins formula: `{x n y ; n z e} = Tet · Δ_e / (θ(n,n,e) θ(x,e,z))`. -/
def sixj (y : Y) (e : E) : K :=
  d.tet (d.yl y) (d.el e) * d.Δ (d.el e) / (d.θ d.n d.n (d.el e) * d.θ d.x (d.el e) d.z)

/-- The 6j symbol the other way round, `e`-trees in `y`-trees: `⟨vE e, vY y⟩ / ‖vY y‖²`. -/
def sixj' (e : E) (y : Y) : K := d.pair (d.vE e) (d.vY y) / nY d y

/-- Pairing a combination of `e`-trees with one `e`-tree picks out its coefficient, times the norm. -/
theorem pair_sum_E (c : E → K) (e : E) : d.pair (∑ e', c e' • d.vE e') (d.vE e) = c e * nE d e := by
  rw [map_sum, LinearMap.sum_apply, Finset.sum_eq_single e]
  · simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, orthE d e e, if_true]
  · intro e' _ hne
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, orthE d e' e, if_neg hne, mul_zero]
  · intro h; exact absurd (Finset.mem_univ e) h

theorem pair_sum_Y (c : Y → K) (y : Y) : d.pair (∑ y', c y' • d.vY y') (d.vY y) = c y * nY d y := by
  rw [map_sum, LinearMap.sum_apply, Finset.sum_eq_single y]
  · simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, orthY d y y, if_true]
  · intro y' _ hne
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, orthY d y' y, if_neg hne, mul_zero]
  · intro h; exact absurd (Finset.mem_univ y) h

/-- **Coefficients are forced**: whatever expansion a vector has in the `e`-trees, its coefficient on `vE e` is
`⟨v, vE e⟩ / ‖vE e‖²`. -/
theorem coeff_E {v : V} {c : E → K} (hv : v = ∑ e, c e • d.vE e) (e : E) :
    c e = d.pair v (d.vE e) / nE d e := by
  rw [hv, pair_sum_E, mul_div_assoc, div_self (nE_ne d e), mul_one]

theorem coeff_Y {v : V} {c : Y → K} (hv : v = ∑ y, c y • d.vY y) (y : Y) :
    c y = d.pair v (d.vY y) / nY d y := by
  rw [hv, pair_sum_Y, mul_div_assoc, div_self (nY_ne d y), mul_one]

/-- **The recoupling theorem**, with its coefficients: every `y`-tree is the sum of the `e`-trees weighted by the
6j symbols `Tet · Δ / (θ θ)`. -/
theorem expand (y : Y) : d.vY y = ∑ e, sixj d y e • d.vE e := by
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun K).1 (d.spanE (d.vY y))
  rw [← hc]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [coeff_E d hc.symm e, d.pairYE]
  congr 1
  unfold sixj nE
  have h1 := θnn_ne d e
  have h2 := θxez_ne d e
  have h3 := Δe_ne d e
  field_simp

/-- The other expansion: every `e`-tree in the `y`-trees. -/
theorem expand' (e : E) : d.vE e = ∑ y, sixj' d e y • d.vY y := by
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun K).1 (d.spanY (d.vE e))
  rw [← hc]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [coeff_Y d hc.symm y]
  rfl

/-- **Uniqueness**: any expansion of a `y`-tree in the `e`-trees has the 6j symbols as coefficients. -/
theorem sixj_unique {y : Y} {c : E → K} (hc : d.vY y = ∑ e, c e • d.vE e) : c = sixj d y := by
  funext e
  rw [coeff_E d hc e, coeff_E d (expand d y) e]

theorem linIndep_E : LinearIndependent K d.vE := by
  rw [linearIndependent_iff']
  intro s g hg e he
  have h := congrArg (fun v => d.pair v (d.vE e)) hg
  simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul, map_zero,
    LinearMap.zero_apply] at h
  rw [Finset.sum_eq_single e] at h
  · rw [orthE d e e, if_pos rfl] at h
    exact (mul_eq_zero.1 h).resolve_right (nE_ne d e)
  · intro e' _ hne; rw [orthE d e' e, if_neg hne, mul_zero]
  · intro hne; exact absurd he hne

theorem linIndep_Y : LinearIndependent K d.vY := by
  rw [linearIndependent_iff']
  intro s g hg y hy
  have h := congrArg (fun v => d.pair v (d.vY y)) hg
  simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul, map_zero,
    LinearMap.zero_apply] at h
  rw [Finset.sum_eq_single y] at h
  · rw [orthY d y y, if_pos rfl] at h
    exact (mul_eq_zero.1 h).resolve_right (nY_ne d y)
  · intro y' _ hne; rw [orthY d y' y, if_neg hne, mul_zero]
  · intro hne; exact absurd hy hne

/-- **The `e`-trees are a basis** of the skein module. -/
noncomputable def basisE : Module.Basis E K V := Module.Basis.mk (linIndep_E d) fun v _ => d.spanE v

/-- **The `y`-trees are a basis** of the skein module. -/
noncomputable def basisY : Module.Basis Y K V := Module.Basis.mk (linIndep_Y d) fun v _ => d.spanY v

/-- **The two 6j matrices are inverse**: `∑ e, {y ; e} {e ; y'} = δ y y'`. -/
theorem sixj_mul_sixj' (y y' : Y) : ∑ e, sixj d y e * sixj' d e y' = if y = y' then 1 else 0 := by
  have h1 := coeff_Y d (c := fun y'' => ∑ e, sixj d y e * sixj' d e y'') (v := d.vY y) ?_ y'
  have h2 := coeff_Y d (c := fun y'' => if y = y'' then (1 : K) else 0) (v := d.vY y) ?_ y'
  · exact h1.trans h2.symm
  · simp [Finset.sum_ite_eq]
  · conv_lhs => rw [expand d y]
    simp_rw [expand' d, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    simp_rw [Finset.sum_smul]

/-- The recoupling theorem in the form `KauffmanLins.lean` and `SixJ.lean` take as input, with `F` the 6j symbols
of the formula; so `sixj_inverse_of_moves` and the engine's `σ₂` collapse (`Bridge.lean`) apply to them. -/
def toPairing : Pairing K Lab V Y E where
  θ := d.θ
  Δinv := fun c => (d.Δ c)⁻¹
  x := d.x
  n := d.n
  z := d.z
  yl := d.yl
  el := d.el
  yl_inj := d.yl_inj
  el_inj := d.el_inj
  pair := d.pair
  vY := d.vY
  vE := d.vE
  F := sixj d
  pairY := by intro y y'; rw [d.pairY y y']; simp only [div_eq_mul_inv]
  pairE := by intro e e'; rw [d.pairE e e']; simp only [div_eq_mul_inv]
  expand := expand d

/-- The inverse relation for the 6j symbols of the formula: `∑ e, {y;e} w e {y';e} = δ y y' ‖vY y‖²`. -/
theorem sixj_inverse (y y' : Y) :
    ∑ e, sixj d y e * (d.θ d.n d.n (d.el e) * (d.Δ (d.el e))⁻¹ * d.θ d.x (d.el e) d.z) * sixj d y' e
      = if y = y' then d.θ d.x d.n (d.yl y) * (d.θ d.n d.z (d.yl y) * (d.Δ (d.yl y))⁻¹) else 0 :=
  sixj_inverse_of_moves (toPairing d) y y'

end KL

/-! ## The engine's table is the recoupling matrix of the calculus -/

namespace Table

open KL

variable {K : Type*} [Field K]

/-- `θ` is symmetric in its last two labels. -/
theorem engine_theta_swap (A : K) (a b c : ℕ) : Engine.theta A a b c = Engine.theta A a c b := by
  simp only [Engine.theta]
  ring_nf

/-- What membership in `channels n j` says about a label. -/
theorem mem_channels {c n j : ℕ} (h : c ∈ Engine.channels n j) :
    (c + n + j) % 2 = 0 ∧ c ≤ n + j ∧ n ≤ c + j ∧ j ≤ c + n ∧ c % 2 = 0 ∧ c ≤ 2 * n := by
  unfold Engine.channels at h
  rw [List.mem_filter, List.mem_map] at h
  obtain ⟨⟨t, ht, rfl⟩, hadm⟩ := h
  rw [List.mem_range] at ht
  rw [Engine.adm_iff] at hadm
  omega

/-- **`Engine.sixjDirect` is the 6j matrix of the calculus** whenever the network values are the engine's explicit
formulas: outer labels `n, j`, strands of colour `n`, both families indexed by the channels, and `θ`, `Δ`, `Tet`
given by `Engine.theta`, `Engine.loop`, `Engine.tet`. -/
theorem sixjDirect_eq {V : Type*} [AddCommGroup V] [Module K V] (A : K) (n j : ℕ)
    (d : Moves K ℕ V (Fin (Engine.dim n j)) (Fin (Engine.dim n j)))
    (hx : d.x = n) (hn : d.n = n) (hz : d.z = j)
    (hyl : ∀ i, d.yl i = (Engine.channels n j).get i) (hel : ∀ i, d.el i = (Engine.channels n j).get i)
    (hθ : ∀ a b c, d.θ a b c = Engine.theta A a b c) (hΔ : ∀ c, d.Δ c = Engine.loop A c)
    (htet : ∀ y e, d.tet y e = Engine.tet A n j y n n e) :
    Engine.sixjDirect A n j = Matrix.of (sixj d) := by
  ext i k
  have hi := mem_channels (List.get_mem (Engine.channels n j) i)
  have hk := mem_channels (List.get_mem (Engine.channels n j) k)
  simp only [Engine.sixjDirect, Matrix.of_apply, sixj, hx, hn, hz, hyl, hel, hθ, hΔ, htet]
  unfold Engine.recouple
  rw [if_pos (by simp only [Bool.and_eq_true, Engine.adm_iff]; omega),
    engine_theta_swap A n ((Engine.channels n j).get k) j, mul_comm (Engine.theta A n n _)]

end Table
end JonesRec

-- No `sorry`: each prints only Lean's three standard axioms.
#print axioms JonesRec.KL.expand
#print axioms JonesRec.KL.sixj_unique
#print axioms JonesRec.KL.sixj_mul_sixj'
#print axioms JonesRec.KL.sixj_inverse
#print axioms JonesRec.Table.sixjDirect_eq

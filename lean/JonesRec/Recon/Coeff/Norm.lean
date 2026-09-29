import JonesRec.Recon.Coeff.HighestWeight
import JonesRec.Recon.Coeff.DFT

/-!
# The Γ-weighted norm: `3^n` per cabled crossing

A step of the linear coefficient bound.  At a point `a` of the unit circle, in the tensor model `tensorCat a`
(`TL/Tensor/Basic.lean`), the coloured Jones polynomial of a 3-braid knot word is the framing (modulus `1`) times the
highest-weight sum `hwTrace` of `Coeff/HighestWeight.lean`: `(n + 1)²` coordinates of the cabled braid applied to the
basis vectors `u_{j₁} ⊗ u_{j₂} ⊗ u_{j₃}` of the q-symmetric vectors (`Coeff/Sym.lean`), with weights of modulus `1`.
This file bounds each of those coordinates by `3^{n |w|}`, which gives

`|jonesPoly w n (z)| ≤ (n + 1)² · 3^{n |w|}` at every `z` with `|z| = 1` and `[k] ≠ 0` for `1 ≤ k ≤ 30n + 8` (`norm_jonesPoly_eval_le`),

in particular on the grid `exp(i) ω^k` of `Coeff/DFT.lean` (`norm_jonesPoly_eval_expGrid_le`, the form
`abs_coeff_le_of_expGrid` consumes).

**The norm.**  For a vector `x` of the three cables let `Γ(x) = Σ_J ‖x(lead J)‖ Γ_J`, `Γ_J = Π_p √C(n, j_p)`, over the
leading words `lead J = (0^{n-j₁}1^{j₁}, 0^{n-j₂}1^{j₂}, 0^{n-j₃}1^{j₃})` (`gnorm`).  On a vector q-symmetric on the
three cables (`Sym3`) it is the ℓ¹ norm `Σ_J |c_J| Γ_J` of its coordinates in the basis `u_{j₁} ⊗ u_{j₂} ⊗ u_{j₃}`
(`sym3_eq_sum`), and it is also the weighted ℓ¹ norm over bit-strings `Σ_F ‖x F‖ Π_p C(n, weight F_p)^{-1/2}`
(`wsum_gam_eq`): at `|a| = 1`, `‖x F‖` depends only on the weights of `F` (`norm_sym3_apply`), and there are
`C(n, j)` bit-strings of weight `j` (`card_weight_eq`, `sum_weight`).

**One strand, factor `3`.**  The pass formulas of `Coeff/Pass.lean` send a strand across a q-symmetric block to a
monomial (modulus `1`) plus at most one correction (modulus at most `2`, `norm_sub_one_div_le`, `norm_corr_pos_le`).
With the inverse binomial weight `cw` of the block, `Σ_g ‖v g‖ / C(b, weight g) = Σ_j ‖v(lead j)‖` on q-symmetric `v`
(`wsum_isSym`), so one strand costs at most `3` in that weighted ℓ¹ sum (`wsum_S_le` for `sOver`, `wsum_L_le` for
`sLeft`).  Both are lifted from the window of the pass to the whole space (`wsum_opAt_le`, by averaging over the
window bits, `sum_win_mul`), with any extra weight `ρ` that ignores the window (`wn_sOver_le`, `wn_sLeft_le`).

**One cabled crossing, factor `3^n`.**  Peeling the over-block one strand at a time (`Xab_succ`) gives
(α) `wn_k(Xab x) ≤ 3^r wn_{k+r}(x)`, the binomial weight following the under-block (`wn_Xab_over`); peeling the
under-block (`Xab_succ_right`) gives (β) `wn_{k+b}(Xab x) ≤ 3^b wn_k(x)`, the weight following the over-block
(`wn_Xab_under`).  On a basis vector `u_J`, Cauchy–Schwarz (`wsum_cs`, from `Real.sum_sqrt_mul_sqrt_le`) combines them
into `Γ(X u_J) ≤ 3^n Γ_J` (`wsum_gam_Xab12_le`, `wsum_gam_Xab23_le`; the third cable rides along in `ρ`), and by the
triangle inequality over the basis, `Γ(X x) ≤ 3^n Γ(x)` for every q-symmetric `x` (`gnorm_cross_le`).  Iterating over
the word, `Γ(cable x) ≤ 3^{n |w|} Γ(x)` (`gnorm_cable_le`).

**Diagonal extraction** (`norm_cable_lead_le`): `‖(cable u_J)(lead J)‖ Γ_J ≤ Γ(cable u_J) ≤ 3^{n |w|} Γ(u_J) =
3^{n |w|} Γ_J` (`gnorm_tens3`); summing over `(j₂, j₃)` gives `(n + 1)² 3^{n |w|}` for `hwTrace`
(`norm_hwTrace_cable_le`), and the framing has modulus `1` (`norm_frame_eq_one`).

Mathlib supplies the norms on `ℂ`, `Real.sqrt`, `Real.sum_sqrt_mul_sqrt_le`, `Finset.sum_fiberwise_of_maps_to`,
`Fin.consEquiv` and `IsPrimitiveRoot.norm'_eq_one`; the project supplies the windows `opAt`, `setWin`, `restr`, the
pass formulas and their identification with `tensorCat`'s `sOver`, `sLeft` (`Coeff/Pass.lean`), the q-symmetric
calculus (`Coeff/Sym.lean`), the highest-weight formula (`jonesPoly_eval_hw_complex`) and the grid
(`grid_qint_ne_zero`).

**Headlines.** `norm_jonesPoly_eval_le`, `norm_jonesPoly_eval_expGrid_le`, `norm_hwTrace_cable_le`,
`norm_cable_lead_le`, `gnorm_cable_le`, `gnorm_cross_le`, `wsum_gam_eq`, `sym3_eq_sum`, `wn_Xab_over`, `wn_Xab_under`,
`wsum_S_le`, `wsum_L_le`, `wsum_opAt_le`, `wsum_cs`.
-/

namespace JonesRec.Recon.Coeff
open JonesRec.TLC JonesRec.TLC.TLCat JonesRec.TLC.Tensor Matrix

/-! ### Weighted ℓ¹ sums -/

/-- The inverse binomial weight `C(m, weight g)⁻¹` of a bit-string. -/
noncomputable def cw (m : ℕ) (g : Fin m → Fin 2) : ℝ := ((m.choose (weight g) : ℕ) : ℝ)⁻¹

/-- The inverse binomial weight is nonnegative. -/
theorem cw_nonneg {m : ℕ} (g : Fin m → Fin 2) : 0 ≤ cw m g := by unfold cw; positivity

/-- The weighted ℓ¹ sum `Σ_g ‖v g‖ ω(g)`. -/
noncomputable def wsum {α : Type*} [Fintype α] (ω : α → ℝ) (v : α → ℂ) : ℝ := ∑ g, ‖v g‖ * ω g

section WSum
variable {α : Type*} [Fintype α] (ω : α → ℝ)

/-- Weighted ℓ¹ sums are nonnegative, subadditive and homogeneous. -/
theorem wsum_nonneg (hω : ∀ g, 0 ≤ ω g) (v : α → ℂ) : 0 ≤ wsum ω v :=
  Finset.sum_nonneg fun g _ => mul_nonneg (norm_nonneg _) (hω g)

theorem wsum_add_le (hω : ∀ g, 0 ≤ ω g) (v v' : α → ℂ) : wsum ω (v + v') ≤ wsum ω v + wsum ω v' := by
  unfold wsum
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun g _ => by
    rw [← add_mul]; exact mul_le_mul_of_nonneg_right (norm_add_le _ _) (hω g)

theorem wsum_sub_le (hω : ∀ g, 0 ≤ ω g) (v v' : α → ℂ) : wsum ω (v - v') ≤ wsum ω v + wsum ω v' := by
  unfold wsum
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun g _ => by
    rw [← add_mul]; exact mul_le_mul_of_nonneg_right (norm_sub_le _ _) (hω g)

theorem wsum_smul (c : ℂ) (v : α → ℂ) : wsum ω (c • v) = ‖c‖ * wsum ω v := by
  unfold wsum
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [Pi.smul_apply, smul_eq_mul, norm_mul]; ring

theorem wsum_zero : wsum ω (0 : α → ℂ) = 0 := by simp [wsum]

theorem wsum_sum_le (hω : ∀ g, 0 ≤ ω g) {ι : Type*} (s : Finset ι) (v : ι → α → ℂ) :
    wsum ω (∑ i ∈ s, v i) ≤ ∑ i ∈ s, wsum ω (v i) := by
  unfold wsum
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun g _ => ?_
  rw [Finset.sum_apply, ← Finset.sum_mul]
  exact mul_le_mul_of_nonneg_right (norm_sum_le _ _) (hω g)

theorem wsum_sum_smul_le (hω : ∀ g, 0 ≤ ω g) {ι : Type*} (s : Finset ι) (c : ι → ℂ) (v : ι → α → ℂ) :
    wsum ω (∑ i ∈ s, c i • v i) ≤ ∑ i ∈ s, ‖c i‖ * wsum ω (v i) :=
  (wsum_sum_le ω hω s _).trans_eq (Finset.sum_congr rfl fun _ _ => wsum_smul ω _ _)

end WSum

/-! ### Counting by weight -/

/-- A bit-string of length `m` has weight at most `m`. -/
theorem weight_le {m : ℕ} (f : Fin m → Fin 2) : weight f ≤ m := by
  unfold weight
  calc ∑ i, (if f i = 1 then 1 else 0) ≤ ∑ _i : Fin m, 1 := Finset.sum_le_sum fun _ _ => by split_ifs <;> omega
    _ = m := by simp

/-- A sum of a function of the weight is a binomially weighted sum over the weights. -/
theorem sum_weight {M : Type*} [AddCommMonoid M] (m : ℕ) (G : ℕ → M) :
    ∑ f : Fin m → Fin 2, G (weight f) = ∑ j ∈ Finset.range (m + 1), m.choose j • G j := by
  rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.range (m + 1)) (g := weight)
    (fun f _ => Finset.mem_range.2 (Nat.lt_succ_of_le (weight_le f)))]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_congr rfl (fun f hf => by rw [(Finset.mem_filter.1 hf).2]), Finset.sum_const, card_weight_eq]

/-- `C(m, j) > 0` for `j ≤ m`. -/
theorem choose_pos_real {m j : ℕ} (hj : j ∈ Finset.range (m + 1)) : (0 : ℝ) < (m.choose j : ℕ) := by
  exact_mod_cast Nat.choose_pos (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj))

section Unit
variable {a : ℂ} (ha : ‖a‖ = 1)
include ha

/-- A point of the unit circle is nonzero. -/
theorem ne_zero_of_norm_one : a ≠ 0 := by
  intro h0; rw [h0, norm_zero] at ha; exact zero_ne_one ha

/-- At `|a| = 1` a q-symmetric vector has modulus `‖v (lead (weight h))‖` at `h`. -/
theorem norm_isSym_apply {m : ℕ} {v : V ℂ m} (hv : IsSym a v) (h : Fin m → Fin 2) :
    ‖v h‖ = ‖v (lead m (weight h))‖ := by
  have e := congrFun (eq_sum_of_isSym a (ne_zero_of_norm_one ha) v hv) h
  rw [Finset.sum_apply] at e
  simp only [Pi.smul_apply, smul_eq_mul, u_apply, mul_ite, mul_zero] at e
  rw [Finset.sum_ite_eq, if_pos (Finset.mem_range.2 (Nat.lt_succ_of_le (weight_le h)))] at e
  rw [e, norm_mul, norm_pow, ha, one_pow, mul_one]

/-- **The binomially weighted ℓ¹ sum of a q-symmetric vector is the ℓ¹ sum of its coordinates** in the basis `u_j`. -/
theorem wsum_isSym {m : ℕ} {v : V ℂ m} (hv : IsSym a v) :
    wsum (cw m) v = ∑ j ∈ Finset.range (m + 1), ‖v (lead m j)‖ := by
  unfold wsum
  have e : ∀ h : Fin m → Fin 2, ‖v h‖ * cw m h =
      (fun j => ‖v (lead m j)‖ * ((m.choose j : ℕ) : ℝ)⁻¹) (weight h) := fun h => by
    rw [norm_isSym_apply ha hv h]; rfl
  rw [Finset.sum_congr rfl fun h _ => e h]
  refine (sum_weight m (fun j => ‖v (lead m j)‖ * ((m.choose j : ℕ) : ℝ)⁻¹)).trans ?_
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [nsmul_eq_mul]
  have := choose_pos_real hj
  field_simp

/-- The basis vector `u_j` has binomially weighted ℓ¹ sum at most `1` (exactly `1` for `j ≤ m`). -/
theorem wsum_u_le (m j : ℕ) : wsum (cw m) (u a m j) ≤ 1 := by
  rw [wsum_isSym ha (isSym_u a (ne_zero_of_norm_one ha) m j)]
  have e : ∀ i ∈ Finset.range (m + 1), ‖u a m j (lead m i)‖ = if j = i then 1 else 0 := fun i hi => by
    rw [u_lead a m j i (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi))]
    split_ifs <;> simp
  rw [Finset.sum_congr rfl e, Finset.sum_ite_eq]
  split_ifs <;> norm_num

end Unit

/-! ### Sums over a first or last strand -/

/-- A sum over bit-strings of length `k + 1`, split at the first strand. -/
theorem sum_cons {β : Type*} [AddCommMonoid β] {k : ℕ} (F : (Fin (k + 1) → Fin 2) → β) :
    ∑ g, F g = ∑ s : Fin 2, ∑ h : Fin k → Fin 2, F (Fin.cons s h) := by
  rw [← Fintype.sum_equiv (Fin.consEquiv fun _ => Fin 2) (fun p => F (Fin.consEquiv (fun _ => Fin 2) p)) F
    (fun _ => rfl), Fintype.sum_prod_type]
  rfl

/-- The weighted sum of `v ⊗ e_s` with a weight read off the first `m` strands is that of `v`. -/
theorem wsum_tens {m : ℕ} (ω : (Fin m → Fin 2) → ℝ) (v : V ℂ m) (s : Fin 2) :
    wsum (fun g => ω (Fin.init g)) (tens v s) = wsum ω v := by
  unfold wsum
  rw [sum_snoc]
  refine Finset.sum_congr rfl fun h _ => ?_
  simp only [tens_snoc, Fin.init_snoc, Fin.sum_univ_two]
  fin_cases s <;> simp

/-- The weighted sum of `e_s ⊗ v` with a weight read off the last `m` strands is that of `v`. -/
theorem wsum_pre {m : ℕ} (ω : (Fin m → Fin 2) → ℝ) (v : V ℂ m) (s : Fin 2) :
    wsum (fun g => ω (Fin.tail g)) (pre s v) = wsum ω v := by
  unfold wsum
  rw [sum_cons, Fin.sum_univ_two]
  simp only [pre_cons, Fin.tail_cons]
  fin_cases s <;> simp

/-- `e_s ⊗ ·` is linear. -/
theorem pre_sum {m : ℕ} (s : Fin 2) {ι : Type*} (t : Finset ι) (c : ι → ℂ) (v : ι → V ℂ m) :
    pre s (∑ i ∈ t, c i • v i) = ∑ i ∈ t, c i • pre s (v i) := by
  funext f
  simp only [pre, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  split_ifs <;> simp

/-- `· ⊗ e_s` is linear. -/
theorem tens_sum {m : ℕ} (s : Fin 2) {ι : Type*} (t : Finset ι) (c : ι → ℂ) (v : ι → V ℂ m) :
    tens (∑ i ∈ t, c i • v i) s = ∑ i ∈ t, c i • tens (v i) s := by
  funext f
  simp only [tens, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  split_ifs <;> simp

/-- A vector on `m + 1` strands is the sum of its two first-strand slices. -/
theorem eq_pre_add_pre {m : ℕ} (v : V ℂ (m + 1)) :
    v = pre 0 (fun h => v (Fin.cons 0 h)) + pre 1 (fun h => v (Fin.cons 1 h)) := by
  funext f
  rw [← Fin.cons_self_tail f]
  simp only [Pi.add_apply, pre_cons]
  generalize f 0 = s
  fin_cases s <;> simp

/-- … and of its two last-strand slices. -/
theorem eq_tens_add_tens {m : ℕ} (v : V ℂ (m + 1)) :
    v = tens (fun h => v (Fin.snoc h 0)) 0 + tens (fun h => v (Fin.snoc h 1)) 1 := by
  funext f
  rw [← Fin.snoc_init_self f]
  simp only [Pi.add_apply, tens_snoc]
  generalize f (Fin.last m) = s
  fin_cases s <;> simp

/-! ### One strand across a q-symmetric block costs a factor `3` -/

/-- The inverse binomial weight of the first `b` of `b + 1` strands, and of the last `b`. -/
theorem cwi_nonneg {b : ℕ} (g : Fin (b + 1) → Fin 2) : 0 ≤ cw b (Fin.init g) := cw_nonneg _
theorem cwt_nonneg {b : ℕ} (g : Fin (b + 1) → Fin 2) : 0 ≤ cw b (Fin.tail g) := cw_nonneg _

section Unit
variable {a : ℂ} (ha : ‖a‖ = 1)
include ha

/-- A monomial coefficient of a pass has modulus `1` at `|a| = 1`. -/
theorem norm_pow_div_pow (p q : ℕ) : ‖a ^ p / a ^ q‖ = 1 := by
  rw [norm_div, norm_pow, norm_pow, ha, one_pow, one_pow, div_one]

/-- The correction coefficients of the passes have modulus at most `2` at `|a| = 1`. -/
theorem norm_sub_one_div_le (p q r : ℕ) : ‖(a ^ p / a ^ q - 1) / a ^ r‖ ≤ 2 := by
  rw [norm_div, norm_pow, ha, one_pow, div_one]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_pow_div_pow ha, norm_one]; norm_num

theorem norm_pow_sub_one_div_le (p r : ℕ) : ‖(a ^ p - 1) / a ^ r‖ ≤ 2 := by
  rw [norm_div, norm_pow, ha, one_pow, div_one]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_pow, ha, one_pow, norm_one]; norm_num

theorem norm_corr_pos_le (j n : ℕ) : ‖a ^ (2 * j) * (a ^ (2 * (j + 1)) - (a ^ (2 * (j + 1)))⁻¹) / a ^ n‖ ≤ 2 := by
  rw [norm_div, norm_mul, norm_pow, norm_pow, ha, one_pow, one_pow, one_mul, div_one]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_inv, norm_pow, ha, one_pow]; norm_num

/-- The two output weights for a strand passing over (`init`) or under-left (`tail`) a block. -/
theorem wsum_tens_u_le (b j : ℕ) (s : Fin 2) : wsum (fun g => cw b (Fin.init g)) (tens (u a b j) s) ≤ 1 := by
  rw [wsum_tens]; exact wsum_u_le ha b j

theorem wsum_pre_u_le (b j : ℕ) (s : Fin 2) : wsum (fun g => cw b (Fin.tail g)) (pre s (u a b j)) ≤ 1 := by
  rw [wsum_pre]; exact wsum_u_le ha b j


/-- **One strand over a q-symmetric block, on a basis vector**: weighted ℓ¹ at most `3`. -/
theorem wsum_S_pre_le {B : ℂ} (hB : B = a ∨ B = a⁻¹) (b j : ℕ) (s : Fin 2) :
    wsum (fun g => cw b (Fin.init g)) (S a B b *ᵥ pre s (u a b j)) ≤ 3 := by
  have ha0 := ne_zero_of_norm_one ha
  have hω := fun g => cwi_nonneg (b := b) g
  rcases hB with hB | hB <;> rw [hB] <;> fin_cases s
  · rw [show ((⟨0, by norm_num⟩ : Fin 2)) = 0 from rfl, sOver_pos_zero a ha0, wsum_smul, norm_pow_div_pow ha, one_mul]
    exact (wsum_tens_u_le ha b j 0).trans (by norm_num)
  · rw [show ((⟨1, by norm_num⟩ : Fin 2)) = 1 from rfl, sOver_pos_one a ha0]
    refine (wsum_add_le _ hω _ _).trans ?_
    rw [wsum_smul, wsum_smul, norm_pow_div_pow ha, one_mul]
    have h1 := wsum_tens_u_le ha b j 1
    have h2 := wsum_tens_u_le ha b (j + 1) 0
    have h3 := norm_corr_pos_le ha j b
    have h4 := wsum_nonneg _ hω (tens (u a b (j + 1)) 0)
    nlinarith
  · rw [show ((⟨0, by norm_num⟩ : Fin 2)) = 0 from rfl, sOver_neg_zero a ha0]
    refine (wsum_sub_le _ hω _ _).trans ?_
    rw [wsum_smul, norm_pow_div_pow ha, one_mul]
    have h1 := wsum_tens_u_le ha b j 0
    split_ifs
    · rw [wsum_zero]; linarith
    · rw [wsum_smul]
      have h2 := wsum_tens_u_le ha b (j - 1) 1
      have h3 := norm_sub_one_div_le ha (4 * (b + 1)) (4 * j) b
      have h4 := wsum_nonneg _ hω (tens (u a b (j - 1)) 1)
      nlinarith
  · rw [show ((⟨1, by norm_num⟩ : Fin 2)) = 1 from rfl, sOver_neg_one a ha0, wsum_smul, norm_pow_div_pow ha, one_mul]
    exact (wsum_tens_u_le ha b j 1).trans (by norm_num)

/-- **One strand leftwards under a q-symmetric block, on a basis vector**: weighted ℓ¹ at most `3`. -/
theorem wsum_L_tens_le {B : ℂ} (hB : B = a ∨ B = a⁻¹) (b j : ℕ) (s : Fin 2) :
    wsum (fun g => cw b (Fin.tail g)) (L a B b *ᵥ tens (u a b j) s) ≤ 3 := by
  have ha0 := ne_zero_of_norm_one ha
  have hω := fun g => cwt_nonneg (b := b) g
  rcases hB with hB | hB <;> rw [hB] <;> fin_cases s
  · rw [show ((⟨0, by norm_num⟩ : Fin 2)) = 0 from rfl, (sLeft_pos a ha0 b j).1]
    refine (wsum_add_le _ hω _ _).trans ?_
    rw [wsum_smul, norm_pow_div_pow ha, one_mul]
    have h1 := wsum_pre_u_le ha b j 0
    split_ifs
    · rw [wsum_zero]; linarith
    · rw [wsum_smul]
      have h2 := wsum_pre_u_le ha b (j - 1) 1
      have h3 := norm_sub_one_div_le ha (4 * (b + 1)) (4 * j) (b + 2)
      have h4 := wsum_nonneg _ hω (pre 1 (u a b (j - 1)))
      nlinarith
  · rw [show ((⟨1, by norm_num⟩ : Fin 2)) = 1 from rfl, (sLeft_pos a ha0 b j).2, wsum_smul, norm_pow_div_pow ha,
      one_mul]
    exact (wsum_pre_u_le ha b j 1).trans (by norm_num)
  · rw [show ((⟨0, by norm_num⟩ : Fin 2)) = 0 from rfl, (sLeft_neg a ha0 b j).1, wsum_smul, norm_pow_div_pow ha,
      one_mul]
    exact (wsum_pre_u_le ha b j 0).trans (by norm_num)
  · rw [show ((⟨1, by norm_num⟩ : Fin 2)) = 1 from rfl, (sLeft_neg a ha0 b j).2]
    refine (wsum_sub_le _ hω _ _).trans ?_
    rw [wsum_smul, wsum_smul, norm_pow_div_pow ha, one_mul]
    have h1 := wsum_pre_u_le ha b j 1
    have h2 := wsum_pre_u_le ha b (j + 1) 0
    have h3 := norm_pow_sub_one_div_le ha (4 * (j + 1)) b
    have h4 := wsum_nonneg _ hω (pre 0 (u a b (j + 1)))
    nlinarith

/-- **One strand over a q-symmetric block**: if both first-strand slices of `v` are q-symmetric, then
`Σ_g ‖(S v)(g)‖ / C(b, weight (init g)) ≤ 3 Σ_g ‖v(g)‖ / C(b, weight (tail g))`. -/
theorem wsum_S_le {B : ℂ} (hB : B = a ∨ B = a⁻¹) {b : ℕ} (v : V ℂ (b + 1))
    (hv : ∀ s, IsSym a (fun h => v (Fin.cons s h))) :
    wsum (fun g => cw b (Fin.init g)) (S a B b *ᵥ v) ≤ 3 * wsum (fun g => cw b (Fin.tail g)) v := by
  have ha0 := ne_zero_of_norm_one ha
  have hω := fun g => cwi_nonneg (b := b) g
  set w : Fin 2 → V ℂ b := fun s h => v (Fin.cons s h) with hw
  have ev : v = ∑ s : Fin 2, ∑ j ∈ Finset.range (b + 1), w s (lead b j) • pre s (u a b j) := by
    conv_lhs => rw [eq_pre_add_pre v]
    rw [Fin.sum_univ_two, ← pre_sum, ← pre_sum, ← eq_sum_of_isSym a ha0 _ (hv 0),
      ← eq_sum_of_isSym a ha0 _ (hv 1)]
  have rhs : wsum (fun g => cw b (Fin.tail g)) v =
      ∑ s : Fin 2, ∑ j ∈ Finset.range (b + 1), ‖w s (lead b j)‖ := by
    have e1 : wsum (fun g => cw b (Fin.tail g)) v = ∑ s : Fin 2, wsum (cw b) (w s) := by
      unfold wsum; rw [sum_cons]; simp only [Fin.tail_cons, hw]
    rw [e1]; exact Finset.sum_congr rfl fun s _ => wsum_isSym ha (hv s)
  rw [rhs, ev, mulVec_sum]
  refine (wsum_sum_le _ hω _ _).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun s _ => ?_
  rw [mulVec_sum]
  simp only [mulVec_smul]
  refine (wsum_sum_smul_le _ hω _ _ _).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  have := wsum_S_pre_le ha hB b j s
  nlinarith [norm_nonneg (w s (lead b j))]

/-- **One strand leftwards under a q-symmetric block**: if both last-strand slices of `v` are q-symmetric, then
`Σ_g ‖(L v)(g)‖ / C(b, weight (tail g)) ≤ 3 Σ_g ‖v(g)‖ / C(b, weight (init g))`. -/
theorem wsum_L_le {B : ℂ} (hB : B = a ∨ B = a⁻¹) {b : ℕ} (v : V ℂ (b + 1))
    (hv : ∀ s, IsSym a (fun h => v (Fin.snoc h s))) :
    wsum (fun g => cw b (Fin.tail g)) (L a B b *ᵥ v) ≤ 3 * wsum (fun g => cw b (Fin.init g)) v := by
  have ha0 := ne_zero_of_norm_one ha
  have hω := fun g => cwt_nonneg (b := b) g
  set w : Fin 2 → V ℂ b := fun s h => v (Fin.snoc h s) with hw
  have ev : v = ∑ s : Fin 2, ∑ j ∈ Finset.range (b + 1), w s (lead b j) • tens (u a b j) s := by
    conv_lhs => rw [eq_tens_add_tens v]
    rw [Fin.sum_univ_two, ← tens_sum, ← tens_sum, ← eq_sum_of_isSym a ha0 _ (hv 0),
      ← eq_sum_of_isSym a ha0 _ (hv 1)]
  have rhs : wsum (fun g => cw b (Fin.init g)) v =
      ∑ s : Fin 2, ∑ j ∈ Finset.range (b + 1), ‖w s (lead b j)‖ := by
    have e1 : wsum (fun g => cw b (Fin.init g)) v = ∑ s : Fin 2, wsum (cw b) (w s) := by
      unfold wsum; rw [sum_snoc, Finset.sum_comm]; simp only [Fin.init_snoc, hw]
    rw [e1]; exact Finset.sum_congr rfl fun s _ => wsum_isSym ha (hv s)
  rw [rhs, ev, mulVec_sum]
  refine (wsum_sum_le _ hω _ _).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun s _ => ?_
  rw [mulVec_sum]
  simp only [mulVec_smul]
  refine (wsum_sum_smul_le _ hω _ _ _).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  have := wsum_L_tens_le ha hB b j s
  nlinarith [norm_nonneg (w s (lead b j))]

end Unit

/-! ### From a window to the whole space -/

section Lift
variable {N : ℕ}

/-- **Averaging over a window**: if `Φ F g` ignores the window bits of `F`, then
`(Σ_F Φ F (win F)) · 2^m = Σ_F Σ_g Φ F g`. -/
theorem sum_win_mul (p : ℕ) {m : ℕ} (h : p + m ≤ N) (Φ : (Fin N → Fin 2) → (Fin m → Fin 2) → ℝ)
    (hΦ : ∀ F F' g, Agree p m F F' → Φ F g = Φ F' g) :
    (∑ F, Φ F (win p h F)) * 2 ^ m = ∑ F, ∑ g, Φ F g := by
  have e1 : ∀ F, ∑ g, Φ F g = ∑ F', (if Agree p m F' F then Φ F' (win p h F') else 0) := fun F => by
    have e := sum_agree p h F (fun F' => Φ F' (win p h F'))
    simp only [win_setWin] at e
    rw [Finset.sum_congr rfl fun g _ => hΦ F _ g (agree_setWin p h F g), ← e]
    refine Finset.sum_congr rfl fun F' _ => ?_
    by_cases hA : Agree p m F F'
    · rw [if_pos hA, if_pos hA.symm]
    · rw [if_neg hA, if_neg (fun h' => hA h'.symm)]
  rw [Finset.sum_congr rfl fun F _ => e1 F, Finset.sum_comm, Finset.sum_mul]
  refine Finset.sum_congr rfl fun F' _ => ?_
  have e3 := sum_agree (K := ℝ) p h F' (fun _ => Φ F' (win p h F'))
  rw [e3, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, nsmul_eq_mul]
  push_cast; ring

variable (p : ℕ) {m : ℕ} (h : p + m ≤ N)

/-- An operator on a window acts on the window factor in the context `F`. -/
theorem opAt_mulVec_eq_restr (Y : M ℂ m m) (x : V ℂ N) (F : Fin N → Fin 2) :
    (opAt p h Y *ᵥ x) F = (Y *ᵥ restr p h F x) (win p h F) := by
  rw [opAt_mulVec_apply]; rfl

/-- The window factor of `x` in the context `F`, at the window bits of `F`, is `x F`. -/
theorem restr_win (x : V ℂ N) (F : Fin N → Fin 2) : restr p h F x (win p h F) = x F := by
  simp only [restr, setWin_win p h (Agree.refl p F)]

/-- The window factor depends only on the bits off the window. -/
theorem restr_congr (x : V ℂ N) {F F' : Fin N → Fin 2} (hF : Agree p m F F') : restr p h F x = restr p h F' x := by
  funext g; simp only [restr, setWin_eq_of_agree p h hF]

/-- **Lifting a window bound**: a weighted bound for `Y` on every window factor `restr F x` gives the bound for
`1 ⊗ Y ⊗ 1` on the whole space, with an extra weight `ρ ≥ 0` that ignores the window. -/
theorem wsum_opAt_le (Y : M ℂ m m) (ωi ωo : (Fin m → Fin 2) → ℝ) (ρ : (Fin N → Fin 2) → ℝ)
    (hρ0 : ∀ F, 0 ≤ ρ F) (hρ : OffWin p m ρ) (c : ℝ) (x : V ℂ N)
    (hY : ∀ F, wsum ωo (Y *ᵥ restr p h F x) ≤ c * wsum ωi (restr p h F x)) :
    wsum (fun F => ρ F * ωo (win p h F)) (opAt p h Y *ᵥ x) ≤ c * wsum (fun F => ρ F * ωi (win p h F)) x := by
  have h2 : (0 : ℝ) < 2 ^ m := by positivity
  refine le_of_mul_le_mul_right ?_ h2
  have eo := sum_win_mul p h (fun F g => ‖(Y *ᵥ restr p h F x) g‖ * (ρ F * ωo g)) (fun F F' g hF => by
    simp only [restr_congr p h x hF, hρ F F' hF])
  have ei := sum_win_mul p h (fun F g => ‖restr p h F x g‖ * (ρ F * ωi g)) (fun F F' g hF => by
    simp only [restr_congr p h x hF, hρ F F' hF])
  beta_reduce at eo ei
  simp only [restr_win] at ei
  unfold wsum
  simp only [opAt_mulVec_eq_restr]
  rw [eo, mul_assoc, ei, Finset.mul_sum]
  refine Finset.sum_le_sum fun F _ => ?_
  have := hY F
  unfold wsum at this
  calc ∑ g, ‖(Y *ᵥ restr p h F x) g‖ * (ρ F * ωo g) = ρ F * ∑ g, ‖(Y *ᵥ restr p h F x) g‖ * ωo g := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun g _ => by ring
    _ ≤ ρ F * (c * ∑ g, ‖restr p h F x g‖ * ωi g) := mul_le_mul_of_nonneg_left this (hρ0 F)
    _ = c * ∑ g, ‖restr p h F x g‖ * (ρ F * ωi g) := by
        rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun g _ => by ring

end Lift

/-- Replacing the last `b` of `b + 1` bits. -/
theorem setWin_one_cons {b : ℕ} (hi : 1 + b ≤ b + 1) (s : Fin 2) (t0 t : Fin b → Fin 2) :
    setWin 1 hi (Fin.cons s t0 : Fin (b + 1) → Fin 2) t = Fin.cons s t := by
  funext i
  refine Fin.cases ?_ (fun i => ?_) i
  · simp [setWin]
  · simp only [setWin, Fin.val_succ, Fin.cons_succ]
    rw [dif_pos (by omega)]
    exact congrArg t (Fin.ext (by simp))

/-- Replacing the first `b` of `b + 1` bits. -/
theorem setWin_zero_snoc {b : ℕ} (hi : 0 + b ≤ b + 1) (s : Fin 2) (t0 t : Fin b → Fin 2) :
    setWin 0 hi (Fin.snoc t0 s : Fin (b + 1) → Fin 2) t = Fin.snoc t s := by
  funext i
  refine Fin.lastCases ?_ (fun i => ?_) i
  · simp [setWin]
  · simp only [setWin, Fin.val_castSucc, Fin.snoc_castSucc]
    rw [dif_pos (by omega)]
    exact congrArg t (Fin.ext (by simp))

section Steps
variable {a : ℂ} (ha : ‖a‖ = 1) {N : ℕ}
include ha

omit ha in
/-- The first-strand slices of a window factor are q-symmetric when the rest of the window is. -/
theorem isSym_restr_cons {q b : ℕ} (h : q + (b + 1) ≤ N) (h1 : q + 1 + b ≤ N) {x : V ℂ N}
    (hx : SymOn a (q + 1) h1 x) (F : Fin N → Fin 2) (s : Fin 2) :
    IsSym a (fun t => restr q h F x (Fin.cons s t)) := by
  have e : (fun t => restr q h F x (Fin.cons s t)) =
      restr (q + 1) h1 (setWin q h F (Fin.cons s (fun _ => 0))) x := by
    funext t
    simp only [restr]
    rw [setWin_setWin_inner q h (i := 1) (k := b) (by omega) h1, setWin_one_cons]
  rw [e]; exact (symOn_iff_restr a (q + 1) h1 x).1 hx _

omit ha in
/-- The last-strand slices of a window factor are q-symmetric when the rest of the window is. -/
theorem isSym_restr_snoc {q b : ℕ} (h : q + (b + 1) ≤ N) (hq : q + b ≤ N) {x : V ℂ N}
    (hx : SymOn a q hq x) (F : Fin N → Fin 2) (s : Fin 2) :
    IsSym a (fun t => restr q h F x (Fin.snoc t s)) := by
  have e : (fun t => restr q h F x (Fin.snoc t s)) =
      restr q hq (setWin q h F (Fin.snoc (fun _ => 0) s)) x := by
    funext t
    simp only [restr]
    have e1 : setWin q hq (setWin q h F (Fin.snoc (fun _ => 0) s)) t =
        setWin q h F (setWin 0 (by omega) (Fin.snoc (fun _ => 0) s) t) :=
      setWin_setWin_inner q h (i := 0) (k := b) (by omega) (by omega) F _ t
    rw [e1, setWin_zero_snoc]
  rw [e]; exact (symOn_iff_restr a q hq x).1 hx _

omit ha in
/-- The first `b` bits of the window `q, …, q + b`. -/
theorem win_init (q : ℕ) {b : ℕ} (hq : q + b ≤ N) (h : q + (b + 1) ≤ N) (F : Fin N → Fin 2) :
    win q hq F = Fin.init (win q h F) := rfl

omit ha in
/-- The last `b` bits of the window `q, …, q + b`. -/
theorem win_tail (q : ℕ) {b : ℕ} (h : q + (b + 1) ≤ N) (h1 : q + 1 + b ≤ N) (F : Fin N → Fin 2) :
    win (q + 1) h1 F = Fin.tail (win q h F) := by
  funext i; simp only [win, Fin.tail, winIdx]; congr 1; ext; simp; omega

/-- The weighted sum with the inverse binomial weight on the window `p, …, p + m - 1` and an extra weight `ρ`. -/
noncomputable def wn (ρ : (Fin N → Fin 2) → ℝ) (p : ℕ) {m : ℕ} (h : p + m ≤ N) (x : V ℂ N) : ℝ :=
  wsum (fun F => ρ F * cw m (win p h F)) x

omit ha in
/-- Transport of `wn` along an equality of window starts. -/
theorem wn_congr (ρ : (Fin N → Fin 2) → ℝ) {p p' m : ℕ} (hp : p = p') (h : p + m ≤ N) (h' : p' + m ≤ N)
    (x : V ℂ N) : wn ρ p h x = wn ρ p' h' x := by
  subst hp; rfl

omit ha in
/-- Independence of a window passes to a smaller window. -/
theorem OffWin.mono {ρ : (Fin N → Fin 2) → ℝ} {p m p' m' : ℕ} (hρ : OffWin p m ρ) (h1 : p ≤ p')
    (h2 : p' + m' ≤ p + m) : OffWin p' m' ρ :=
  fun F G hFG => hρ F G fun t ht => hFG t (by omega)

/-- The crossing variable `B = a` or `a⁻¹` is nonzero. -/
theorem ne_zero_of_crossVar {B : ℂ} (hB : B = a ∨ B = a⁻¹) : B ≠ 0 := by
  have := ne_zero_of_norm_one ha
  rcases hB with rfl | rfl <;> simp [this]

/-- … and has the loop value of the tensor model. -/
theorem HδB_of_crossVar {B : ℂ} (hB : B = a ∨ B = a⁻¹) : TLCat.HδB (tensorCat a (ne_zero_of_norm_one ha)) B := by
  rcases hB with rfl | rfl
  · exact tensorCat_HδB _ _
  · exact tensorCat_HδB_inv _ _

variable {B : ℂ} (hB : B = a ∨ B = a⁻¹) (ρ : (Fin N → Fin 2) → ℝ) (hρ0 : ∀ F, 0 ≤ ρ F)
include hB hρ0

/-- **One strand over a block, in the whole space**: `sOver` at `q` over the `b`-block `q + 1, …` costs `3`, the
block's binomial weight moving from `q + 1, …` to `q, …`. -/
theorem wn_sOver_le {q b : ℕ} (h : q + (b + 1) ≤ N) (hρ : OffWin q (b + 1) ρ) (hq : q + b ≤ N)
    (h1 : q + 1 + b ≤ N) {x : V ℂ N} (hx : SymOn a (q + 1) h1 x) :
    wn ρ q hq (((tensorCat a (ne_zero_of_norm_one ha)).sOver B N q b).1 *ᵥ x) ≤ 3 * wn ρ (q + 1) h1 x := by
  rw [tensorCat_sOver_val a B (ne_zero_of_norm_one ha) N q b h]
  unfold wn
  simp only [win_init q hq h, win_tail q h h1]
  exact wsum_opAt_le q h (S a B b) (fun g => cw b (Fin.tail g)) (fun g => cw b (Fin.init g)) ρ hρ0 hρ 3 x
    (fun F => wsum_S_le ha hB _ (fun s => isSym_restr_cons h h1 hx F s))

/-- **One strand leftwards under a block, in the whole space**: `sLeft` at `q` under the `b`-block `q, …` costs
`3`, the block's binomial weight moving from `q, …` to `q + 1, …`. -/
theorem wn_sLeft_le {q b : ℕ} (h : q + (b + 1) ≤ N) (hρ : OffWin q (b + 1) ρ) (hq : q + b ≤ N)
    (h1 : q + 1 + b ≤ N) {x : V ℂ N} (hx : SymOn a q hq x) :
    wn ρ (q + 1) h1 (((tensorCat a (ne_zero_of_norm_one ha)).sLeft B N q b).1 *ᵥ x) ≤ 3 * wn ρ q hq x := by
  rw [tensorCat_sLeft_val a B (ne_zero_of_norm_one ha) N q b h]
  unfold wn
  simp only [win_init q hq h, win_tail q h h1]
  exact wsum_opAt_le q h (L a B b) (fun g => cw b (Fin.init g)) (fun g => cw b (Fin.tail g)) ρ hρ0 hρ 3 x
    (fun F => wsum_L_le ha hB _ (fun s => isSym_restr_snoc h hq hx F s))

/-- **(α) The over-block pays `3` per strand**: for `x` q-symmetric on the under-block `k + r, …, k + r + b - 1`,
`wn_k (Xab x) ≤ 3^r · wn_{k+r} x`, the binomial weight following the under-block from `k + r, …` to `k, …`. -/
theorem wn_Xab_over {k b : ℕ} : ∀ (r : ℕ), OffWin k (r + b) ρ → ∀ (hk : k + b ≤ N) (hn : k + r + b ≤ N)
    {x : V ℂ N}, SymOn a (k + r) hn x →
    wn ρ k hk (((tensorCat a (ne_zero_of_norm_one ha)).Xab B N k r b).1 *ᵥ x) ≤ 3 ^ r * wn ρ (k + r) hn x
  | 0, _, hk, hn, x, _ => by
    show wn ρ k hk ((1 : M ℂ N N) *ᵥ x) ≤ 3 ^ 0 * wn ρ (k + 0) hn x
    rw [one_mulVec, pow_zero, one_mul, wn_congr ρ (show k + 0 = k by omega) hn hk]
  | r + 1, hρ, hk, hn, x, hx => by
    rw [TLCat.Xab_succ, tensorCat_mul_val, ← mulVec_mulVec]
    have hy : SymOn a (k + r) (show k + r + b ≤ N by omega) (((tensorCat a (ne_zero_of_norm_one ha)).sOver B N (k + r) b).1 *ᵥ x) := by
      rw [TLCat.sOver_eq_Xab]
      exact symOn_Xab_right a (ne_zero_of_norm_one ha) (ne_zero_of_crossVar ha hB) (HδB_of_crossVar ha hB) (k := k + r) (a := 1) (b := b)
        (by omega) (by omega) (SymOn.congr_p a (by omega) hx)
    refine (wn_Xab_over r (hρ.mono (le_refl _) (by omega)) hk (by omega) hy).trans ?_
    rw [pow_succ, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    refine (wn_sOver_le ha hB ρ hρ0 (by omega) (hρ.mono (by omega) (by omega)) (by omega) (by omega)
      (SymOn.congr_p a (by omega) hx)).trans_eq ?_
    rw [wn_congr ρ (show k + r + 1 = k + (r + 1) by omega)]

/-- **(β) The under-block pays `3` per strand**: for `x` q-symmetric on the over-block `k, …, k + r - 1`,
`wn_{k+b} (Xab x) ≤ 3^b · wn_k x`, the binomial weight following the over-block from `k, …` to `k + b, …`. -/
theorem wn_Xab_under {r : ℕ} : ∀ (b k : ℕ), OffWin k (r + b) ρ → ∀ (hk : k + r ≤ N) (hn : k + b + r ≤ N)
    {x : V ℂ N}, SymOn a k hk x →
    wn ρ (k + b) hn (((tensorCat a (ne_zero_of_norm_one ha)).Xab B N k r b).1 *ᵥ x) ≤ 3 ^ b * wn ρ k hk x
  | 0, k, _, hk, hn, x, _ => by
    rw [TLCat.Xab_zero_right]
    show wn ρ (k + 0) hn ((1 : M ℂ N N) *ᵥ x) ≤ 3 ^ 0 * wn ρ k hk x
    rw [one_mulVec, pow_zero, one_mul, wn_congr ρ (show k + 0 = k by omega) hn hk]
  | b + 1, k, hρ, hk, hn, x, hx => by
    rw [TLCat.Xab_succ_right, tensorCat_mul_val, ← mulVec_mulVec]
    have hy : SymOn a (k + 1) (show k + 1 + r ≤ N by omega)
        (((tensorCat a (ne_zero_of_norm_one ha)).sLeft B N k r).1 *ᵥ x) := by
      rw [TLCat.sLeft_eq_Xab]
      exact symOn_Xab_left a (ne_zero_of_norm_one ha) (ne_zero_of_crossVar ha hB) (HδB_of_crossVar ha hB) (k := k) (a := r) (b := 1)
        (by omega) hk (by omega) hx
    rw [wn_congr ρ (show k + (b + 1) = k + 1 + b by omega) hn (by omega)]
    refine (wn_Xab_under b (k + 1) (hρ.mono (by omega) (by omega)) (by omega) (by omega) hy).trans ?_
    rw [pow_succ, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    exact wn_sLeft_le ha hB ρ hρ0 (by omega) (hρ.mono (le_refl _) (by omega)) hk (by omega) hx

end Steps

/-! ### The three cables -/

section Cables
variable {n : ℕ}

/-- Replacing the bits of cable 1. -/
theorem setWin_cat3_zero (p q r g : Fin n → Fin 2) : setWin 0 (cab0_le n) (cat3 p q r) g = cat3 g q r := by
  rw [← cat3_win (setWin 0 (cab0_le n) (cat3 p q r) g), win_setWin,
    win_setWin_disjoint 0 (cab0_le n) (cab1_le n) (Or.inl (by omega)),
    win_setWin_disjoint 0 (cab0_le n) (cab2_le n) (Or.inl (by omega)), win_cat3_one, win_cat3_two]

/-- Replacing the bits of cable 2. -/
theorem setWin_cat3_one (p q r g : Fin n → Fin 2) : setWin n (cab1_le n) (cat3 p q r) g = cat3 p g r := by
  rw [← cat3_win (setWin n (cab1_le n) (cat3 p q r) g), win_setWin,
    win_setWin_disjoint n (cab1_le n) (cab0_le n) (Or.inr (by omega)),
    win_setWin_disjoint n (cab1_le n) (cab2_le n) (Or.inl (by omega)), win_cat3_zero, win_cat3_two]

/-- Replacing the bits of cable 3. -/
theorem setWin_cat3_two (p q r g : Fin n → Fin 2) : setWin (n + n) (cab2_le n) (cat3 p q r) g = cat3 p q g := by
  rw [← cat3_win (setWin (n + n) (cab2_le n) (cat3 p q r) g), win_setWin,
    win_setWin_disjoint (n + n) (cab2_le n) (cab0_le n) (Or.inr (by omega)),
    win_setWin_disjoint (n + n) (cab2_le n) (cab1_le n) (Or.inr (by omega)), win_cat3_zero, win_cat3_one]

/-- A sum of a function of the three cable weights. -/
theorem sum_weight3 (G : ℕ → ℕ → ℕ → ℝ) :
    ∑ p : Fin n → Fin 2, ∑ q : Fin n → Fin 2, ∑ r : Fin n → Fin 2, G (weight p) (weight q) (weight r) =
      ∑ j1 ∈ Finset.range (n + 1), ∑ j2 ∈ Finset.range (n + 1), ∑ j3 ∈ Finset.range (n + 1),
        ((n.choose j1 : ℕ) * (n.choose j2 : ℕ) * (n.choose j3 : ℕ) : ℝ) * G j1 j2 j3 := by
  have e3 : ∀ p q : Fin n → Fin 2, ∑ r : Fin n → Fin 2, G (weight p) (weight q) (weight r) =
      ∑ j3 ∈ Finset.range (n + 1), ((n.choose j3 : ℕ) : ℝ) * G (weight p) (weight q) j3 := fun p q => by
    rw [sum_weight n (G (weight p) (weight q))]; simp only [nsmul_eq_mul]
  have e2 : ∀ p : Fin n → Fin 2, ∑ q : Fin n → Fin 2,
      ∑ j3 ∈ Finset.range (n + 1), ((n.choose j3 : ℕ) : ℝ) * G (weight p) (weight q) j3 =
      ∑ j2 ∈ Finset.range (n + 1), ((n.choose j2 : ℕ) : ℝ) *
        ∑ j3 ∈ Finset.range (n + 1), ((n.choose j3 : ℕ) : ℝ) * G (weight p) j2 j3 := fun p =>
    (sum_weight n (fun j2 => ∑ j3 ∈ Finset.range (n + 1), ((n.choose j3 : ℕ) : ℝ) * G (weight p) j2 j3)).trans
      (by simp only [nsmul_eq_mul])
  have e1 : ∑ p : Fin n → Fin 2, ∑ j2 ∈ Finset.range (n + 1), ((n.choose j2 : ℕ) : ℝ) *
        ∑ j3 ∈ Finset.range (n + 1), ((n.choose j3 : ℕ) : ℝ) * G (weight p) j2 j3 =
      ∑ j1 ∈ Finset.range (n + 1), ((n.choose j1 : ℕ) : ℝ) * ∑ j2 ∈ Finset.range (n + 1),
        ((n.choose j2 : ℕ) : ℝ) * ∑ j3 ∈ Finset.range (n + 1), ((n.choose j3 : ℕ) : ℝ) * G j1 j2 j3 :=
    (sum_weight n (fun j1 => ∑ j2 ∈ Finset.range (n + 1), ((n.choose j2 : ℕ) : ℝ) *
        ∑ j3 ∈ Finset.range (n + 1), ((n.choose j3 : ℕ) : ℝ) * G j1 j2 j3)).trans (by simp only [nsmul_eq_mul])
  rw [Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => e3 p q,
    Finset.sum_congr rfl fun p _ => e2 p, e1]
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j1 _ => Finset.sum_congr rfl fun j2 _ => Finset.sum_congr rfl fun j3 _ => ?_
  ring

/-- `c · √(c⁻¹) = √c` for `c ≥ 0`. -/
theorem mul_sqrt_inv {c : ℝ} (hc : 0 ≤ c) : c * √(c⁻¹) = √c := by
  rw [Real.sqrt_inv]
  rcases hc.eq_or_lt with h | h
  · subst h; simp
  · have := Real.sqrt_pos.2 h
    calc c * (√c)⁻¹ = (√c * √c) * (√c)⁻¹ := by rw [Real.mul_self_sqrt hc]
      _ = √c := by field_simp

/-- A triple sum against `‖u_{j₁} ⊗ u_{j₂} ⊗ u_{j₃}‖` on the leading words picks out `(j₁, j₂, j₃)`. -/
theorem sum3_lead_tens3 {a : ℂ} {j1 j2 j3 : ℕ} (h1 : j1 ∈ Finset.range (n + 1))
    (h2 : j2 ∈ Finset.range (n + 1)) (h3 : j3 ∈ Finset.range (n + 1)) (H : ℕ → ℕ → ℕ → ℝ) :
    ∑ i1 ∈ Finset.range (n + 1), ∑ i2 ∈ Finset.range (n + 1), ∑ i3 ∈ Finset.range (n + 1),
      ‖tens3 (u a n j1) (u a n j2) (u a n j3) (cat3 (lead n i1) (lead n i2) (lead n i3))‖ * H i1 i2 i3 =
      H j1 j2 j3 := by
  have e : ∀ j, ∀ i ∈ Finset.range (n + 1), ‖u a n j (lead n i)‖ = if j = i then 1 else 0 := fun j i hi => by
    rw [u_lead a n j i (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi))]
    split_ifs <;> simp
  calc _ = ∑ i1 ∈ Finset.range (n + 1), (if j1 = i1 then 1 else 0) * ∑ i2 ∈ Finset.range (n + 1),
        (if j2 = i2 then 1 else 0) * ∑ i3 ∈ Finset.range (n + 1), (if j3 = i3 then (1 : ℝ) else 0) * H i1 i2 i3 := by
        simp only [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i1 hi1 => Finset.sum_congr rfl fun i2 hi2 =>
          Finset.sum_congr rfl fun i3 hi3 => ?_
        simp only [tens3, win_cat3_zero, win_cat3_one, win_cat3_two, norm_mul, e _ _ hi1, e _ _ hi2, e _ _ hi3]
        ring
    _ = H j1 j2 j3 := by simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, h1, h2, h3, if_true]

section Unit
variable {a : ℂ} (ha : ‖a‖ = 1)
include ha

/-- A vector q-symmetric on a window, at a point, through its coordinates on the leading words. -/
theorem symOn_apply_eq_sum {N p m : ℕ} (h : p + m ≤ N) {x : V ℂ N} (hx : SymOn a p h x) (F : Fin N → Fin 2) :
    x F = ∑ j ∈ Finset.range (m + 1), x (setWin p h F (lead m j)) * u a m j (win p h F) := by
  have e := congrFun (eq_sum_of_symOn a p h (ne_zero_of_norm_one ha) hx) F
  rw [Finset.sum_apply] at e
  exact e

/-- **A vector q-symmetric on the three cables is `Σ_J x(lead J) · u_{j₁} ⊗ u_{j₂} ⊗ u_{j₃}`.** -/
theorem sym3_eq_sum {x : V ℂ (n + n + n)} (hx : Sym3 a x) :
    x = ∑ j1 ∈ Finset.range (n + 1), ∑ j2 ∈ Finset.range (n + 1), ∑ j3 ∈ Finset.range (n + 1),
      x (cat3 (lead n j1) (lead n j2) (lead n j3)) • tens3 (u a n j1) (u a n j2) (u a n j3) := by
  have h1 : ∀ p q r, x (cat3 p q r) = ∑ j ∈ Finset.range (n + 1), x (cat3 (lead n j) q r) * u a n j p :=
    fun p q r => by
      rw [symOn_apply_eq_sum ha (cab0_le n) hx.1 (cat3 p q r)]
      simp only [setWin_cat3_zero, win_cat3_zero]
  have h2 : ∀ p q r, x (cat3 p q r) = ∑ j ∈ Finset.range (n + 1), x (cat3 p (lead n j) r) * u a n j q :=
    fun p q r => by
      rw [symOn_apply_eq_sum ha (cab1_le n) hx.2.1 (cat3 p q r)]
      simp only [setWin_cat3_one, win_cat3_one]
  have h3 : ∀ p q r, x (cat3 p q r) = ∑ j ∈ Finset.range (n + 1), x (cat3 p q (lead n j)) * u a n j r :=
    fun p q r => by
      rw [symOn_apply_eq_sum ha (cab2_le n) hx.2.2 (cat3 p q r)]
      simp only [setWin_cat3_two, win_cat3_two]
  funext F
  obtain ⟨p, q, r, rfl⟩ : ∃ p q r, F = cat3 p q r := ⟨_, _, _, (cat3_win F).symm⟩
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, tens3, win_cat3_zero, win_cat3_one, win_cat3_two]
  rw [h1]
  refine Finset.sum_congr rfl fun j1 _ => ?_
  rw [h2, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j2 _ => ?_
  rw [h3, Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j3 _ => ?_
  ring

/-- At `|a| = 1`, a vector q-symmetric on the three cables has, at `p q r`, the modulus of its coordinate on the
leading words of the same weights. -/
theorem norm_sym3_apply {x : V ℂ (n + n + n)} (hx : Sym3 a x) (p q r : Fin n → Fin 2) :
    ‖x (cat3 p q r)‖ = ‖x (cat3 (lead n (weight p)) (lead n (weight q)) (lead n (weight r)))‖ := by
  have e1 := norm_isSym_apply ha ((symOn_iff_restr a 0 (cab0_le n) x).1 hx.1 (cat3 p q r)) p
  have e2 := norm_isSym_apply ha ((symOn_iff_restr a n (cab1_le n) x).1 hx.2.1
    (cat3 (lead n (weight p)) q r)) q
  have e3 := norm_isSym_apply ha ((symOn_iff_restr a (n + n) (cab2_le n) x).1 hx.2.2
    (cat3 (lead n (weight p)) (lead n (weight q)) r)) r
  simp only [restr, setWin_cat3_zero, setWin_cat3_one, setWin_cat3_two] at e1 e2 e3
  rw [e1, e2, e3]

/-- **Weighted sums of a q-symmetric vector of the three cables**, for a weight depending on the three cable
weights: `Σ_F ‖x F‖ G(weights of F) = Σ_J ‖x(lead J)‖ · C(n, j₁) C(n, j₂) C(n, j₃) G(J)`. -/
theorem wsum_sym3 {x : V ℂ (n + n + n)} (hx : Sym3 a x) (G : ℕ → ℕ → ℕ → ℝ) :
    wsum (fun F => G (weight (win 0 (cab0_le n) F)) (weight (win n (cab1_le n) F))
      (weight (win (n + n) (cab2_le n) F))) x =
      ∑ j1 ∈ Finset.range (n + 1), ∑ j2 ∈ Finset.range (n + 1), ∑ j3 ∈ Finset.range (n + 1),
        ‖x (cat3 (lead n j1) (lead n j2) (lead n j3))‖ *
          (((n.choose j1 : ℕ) * (n.choose j2 : ℕ) * (n.choose j3 : ℕ) : ℝ) * G j1 j2 j3) := by
  unfold wsum
  rw [sum_cat3]
  simp only [win_cat3_zero, win_cat3_one, win_cat3_two]
  calc ∑ p : Fin n → Fin 2, ∑ q : Fin n → Fin 2, ∑ r : Fin n → Fin 2,
        ‖x (cat3 p q r)‖ * G (weight p) (weight q) (weight r) =
      ∑ p : Fin n → Fin 2, ∑ q : Fin n → Fin 2, ∑ r : Fin n → Fin 2,
        ‖x (cat3 (lead n (weight p)) (lead n (weight q)) (lead n (weight r)))‖ * G (weight p) (weight q) (weight r) := by
        refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun r _ => ?_
        rw [norm_sym3_apply ha hx]
    _ = _ := sum_weight3 (fun j1 j2 j3 => ‖x (cat3 (lead n j1) (lead n j2) (lead n j3))‖ * G j1 j2 j3)
    _ = _ := by
        refine Finset.sum_congr rfl fun j1 _ => Finset.sum_congr rfl fun j2 _ => Finset.sum_congr rfl fun j3 _ => ?_
        ring

end Unit

/-- The Γ-weight of a bit-string of the three cables, `Π_p C(n, weight on cable p)^{-1/2}`. -/
noncomputable def gam (n : ℕ) (F : Fin (n + n + n) → Fin 2) : ℝ :=
  √(cw n (win 0 (cab0_le n) F)) * √(cw n (win n (cab1_le n) F)) * √(cw n (win (n + n) (cab2_le n) F))

/-- **The Γ-norm** of a vector of the three cables, in the coordinates of the leading words:
`Σ_{j₁, j₂, j₃ ≤ n} ‖x(0^{n-j₁}1^{j₁}, 0^{n-j₂}1^{j₂}, 0^{n-j₃}1^{j₃})‖ · √C(n, j₁) √C(n, j₂) √C(n, j₃)`.  On
q-symmetric vectors it is the norm `Σ_J |c_J| Γ_J` in the basis `u_{j₁} ⊗ u_{j₂} ⊗ u_{j₃}`, `Γ_J = Π √C(n, j_p)`. -/
noncomputable def gnorm (n : ℕ) (x : V ℂ (n + n + n)) : ℝ :=
  ∑ j1 ∈ Finset.range (n + 1), ∑ j2 ∈ Finset.range (n + 1), ∑ j3 ∈ Finset.range (n + 1),
    ‖x (cat3 (lead n j1) (lead n j2) (lead n j3))‖ *
      (√(n.choose j1 : ℕ) * √(n.choose j2 : ℕ) * √(n.choose j3 : ℕ))

/-- The Γ-weight is nonnegative. -/
theorem gam_nonneg (F : Fin (n + n + n) → Fin 2) : 0 ≤ gam n F := by unfold gam; positivity

/-- The Γ-norm is nonnegative. -/
theorem gnorm_nonneg (x : V ℂ (n + n + n)) : 0 ≤ gnorm n x := by
  unfold gnorm; positivity

section Unit
variable {a : ℂ} (ha : ‖a‖ = 1)
include ha

/-- On q-symmetric vectors the Γ-weighted ℓ¹ sum over bit-strings is the Γ-norm. -/
theorem wsum_gam_eq {x : V ℂ (n + n + n)} (hx : Sym3 a x) : wsum (gam n) x = gnorm n x := by
  have e := wsum_sym3 ha hx (fun j1 j2 j3 => √(((n.choose j1 : ℕ) : ℝ)⁻¹) * √(((n.choose j2 : ℕ) : ℝ)⁻¹) *
    √(((n.choose j3 : ℕ) : ℝ)⁻¹))
  refine e.trans ?_
  unfold gnorm
  refine Finset.sum_congr rfl fun j1 _ => Finset.sum_congr rfl fun j2 _ => Finset.sum_congr rfl fun j3 _ => ?_
  congr 1
  have c1 := mul_sqrt_inv (Nat.cast_nonneg (α := ℝ) (n.choose j1))
  have c2 := mul_sqrt_inv (Nat.cast_nonneg (α := ℝ) (n.choose j2))
  have c3 := mul_sqrt_inv (Nat.cast_nonneg (α := ℝ) (n.choose j3))
  rw [← c1, ← c2, ← c3]; ring

omit ha in
/-- The Γ-norm of a basis vector `u_{j₁} ⊗ u_{j₂} ⊗ u_{j₃}` is `Γ_J = Π √C(n, j_p)`. -/
theorem gnorm_tens3 {j1 j2 j3 : ℕ} (h1 : j1 ∈ Finset.range (n + 1)) (h2 : j2 ∈ Finset.range (n + 1))
    (h3 : j3 ∈ Finset.range (n + 1)) :
    gnorm n (tens3 (u a n j1) (u a n j2) (u a n j3)) =
      √(n.choose j1 : ℕ) * √(n.choose j2 : ℕ) * √(n.choose j3 : ℕ) :=
  sum3_lead_tens3 h1 h2 h3 (fun i1 i2 i3 => √(n.choose i1 : ℕ) * √(n.choose i2 : ℕ) * √(n.choose i3 : ℕ))

end Unit

/-- **Cauchy–Schwarz for two one-sided bounds**: if `Σ ‖y‖ ρ ω_P ≤ c A` and `Σ ‖y‖ ρ ω_Q ≤ c B`, then
`Σ ‖y‖ ρ √ω_P √ω_Q ≤ c √(A B)`. -/
theorem wsum_cs {α : Type*} [Fintype α] (ρ ωP ωQ : α → ℝ) (hρ : ∀ F, 0 ≤ ρ F) (hP : ∀ F, 0 ≤ ωP F)
    (hQ : ∀ F, 0 ≤ ωQ F) (y : α → ℂ) {c A B : ℝ} (hc : 0 ≤ c) (hA : 0 ≤ A)
    (h1 : wsum (fun F => ρ F * ωP F) y ≤ c * A) (h2 : wsum (fun F => ρ F * ωQ F) y ≤ c * B) :
    wsum (fun F => ρ F * √(ωP F) * √(ωQ F)) y ≤ c * √(A * B) := by
  have e : ∀ F, ‖y F‖ * (ρ F * √(ωP F) * √(ωQ F)) = √(‖y F‖ * (ρ F * ωP F)) * √(‖y F‖ * (ρ F * ωQ F)) :=
    fun F => by
      have h0 : 0 ≤ ‖y F‖ * ρ F := mul_nonneg (norm_nonneg _) (hρ F)
      rw [← mul_assoc (‖y F‖) (ρ F) (ωP F), ← mul_assoc (‖y F‖) (ρ F) (ωQ F), Real.sqrt_mul h0, Real.sqrt_mul h0]
      have := Real.mul_self_sqrt h0
      calc ‖y F‖ * (ρ F * √(ωP F) * √(ωQ F)) = (‖y F‖ * ρ F) * (√(ωP F) * √(ωQ F)) := by ring
        _ = (√(‖y F‖ * ρ F) * √(‖y F‖ * ρ F)) * (√(ωP F) * √(ωQ F)) := by rw [this]
        _ = _ := by ring
  unfold wsum
  rw [Finset.sum_congr rfl fun F _ => e F]
  refine (Real.sum_sqrt_mul_sqrt_le _ (fun F => mul_nonneg (norm_nonneg _) (mul_nonneg (hρ F) (hP F)))
    (fun F => mul_nonneg (norm_nonneg _) (mul_nonneg (hρ F) (hQ F)))).trans ?_
  have hB : 0 ≤ c * B := (wsum_nonneg _ (fun F => mul_nonneg (hρ F) (hQ F)) y).trans h2
  calc √(∑ F, ‖y F‖ * (ρ F * ωP F)) * √(∑ F, ‖y F‖ * (ρ F * ωQ F)) ≤ √(c * A) * √(c * B) :=
        mul_le_mul (Real.sqrt_le_sqrt h1) (Real.sqrt_le_sqrt h2) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    _ = c * √(A * B) := by
        rw [← Real.sqrt_mul (mul_nonneg hc hA), show c * A * (c * B) = (c * c) * (A * B) by ring,
          Real.sqrt_mul (mul_self_nonneg c), Real.sqrt_mul_self hc]

/-- The real identity behind the Γ-norm: `√((P √(c⁻¹) x⁻¹) (P √(c⁻¹) y⁻¹)) = √P` when `P = x y c > 0`. -/
theorem sqrt_gam_aux {P c x y : ℝ} (hc : 0 < c) (hx : 0 < x) (hy : 0 < y) (hP : P = x * y * c) :
    √((P * (√(c⁻¹) * x⁻¹)) * (P * (√(c⁻¹) * y⁻¹))) = √P := by
  congr 1
  have hs : √(c⁻¹) * √(c⁻¹) = c⁻¹ := Real.mul_self_sqrt (by positivity)
  calc P * (√(c⁻¹) * x⁻¹) * (P * (√(c⁻¹) * y⁻¹)) = P * P * x⁻¹ * y⁻¹ * (√(c⁻¹) * √(c⁻¹)) := by ring
    _ = P := by rw [hs, hP]; field_simp

end Cables

/-! ### A cabled letter costs `3^n` in the Γ-norm -/

section Letter
variable {n : ℕ} {a : ℂ} (ha : ‖a‖ = 1)

/-- `√(c₁ c₂ c₃) = √c₁ √c₂ √c₃`. -/
theorem sqrt_mul3 {c1 c2 c3 : ℝ} (h1 : 0 ≤ c1) (h2 : 0 ≤ c2) : √(c1 * c2 * c3) = √c1 * √c2 * √c3 := by
  rw [Real.sqrt_mul (mul_nonneg h1 h2), Real.sqrt_mul h1]

include ha

/-- **A cabled crossing of cables 1 and 2 on a basis vector**: `Γ(X (u_{j₁} ⊗ u_{j₂} ⊗ u_{j₃})) ≤ 3^n Γ_J`,
by Cauchy–Schwarz from the two one-sided bounds (α) and (β), with cable 3 riding along in the weight. -/
theorem wsum_gam_Xab12_le {B : ℂ} (hB : B = a ∨ B = a⁻¹) {j1 j2 j3 : ℕ} (h1 : j1 ∈ Finset.range (n + 1))
    (h2 : j2 ∈ Finset.range (n + 1)) (h3 : j3 ∈ Finset.range (n + 1)) :
    wsum (gam n) (((tensorCat a (ne_zero_of_norm_one ha)).Xab B (n + n + n) 0 n n).1 *ᵥ
      tens3 (u a n j1) (u a n j2) (u a n j3)) ≤
      3 ^ n * (√(n.choose j1 : ℕ) * √(n.choose j2 : ℕ) * √(n.choose j3 : ℕ)) := by
  have ha0 := ne_zero_of_norm_one ha
  have hx : Sym3 a (tens3 (u a n j1) (u a n j2) (u a n j3)) := sym3_tens3 a ha0 n j1 j2 j3
  let ρ : (Fin (n + n + n) → Fin 2) → ℝ := fun F => √(cw n (win (n + n) (cab2_le n) F))
  have hρ0 : ∀ F, 0 ≤ ρ F := fun F => Real.sqrt_nonneg _
  have hρ : OffWin 0 (n + n) ρ := fun F G hFG => by
    show √(cw n (win (n + n) (cab2_le n) F)) = √(cw n (win (n + n) (cab2_le n) G))
    rw [win_eq_of_agree (cab2_le n) (Or.inl (by omega)) hFG]
  have hα := wn_Xab_over ha hB ρ hρ0 (k := 0) (b := n) n hρ (cab0_le n) (show 0 + n + n ≤ n + n + n by omega)
    (SymOn.congr_p a (by omega) hx.2.1)
  rw [wn_congr ρ (show 0 + n = n by omega) _ (cab1_le n)] at hα
  have hβ := wn_Xab_under ha hB ρ hρ0 (r := n) n 0 hρ (cab0_le n) (show 0 + n + n ≤ n + n + n by omega) hx.1
  rw [wn_congr ρ (show 0 + n = n by omega) _ (cab1_le n)] at hβ
  have hgam : gam n = fun F => ρ F * √(cw n (win 0 (cab0_le n) F)) * √(cw n (win n (cab1_le n) F)) := by
    funext F; simp only [gam, ρ]; try ring
  rw [hgam]
  refine (wsum_cs ρ _ _ hρ0 (fun F => cw_nonneg _) (fun F => cw_nonneg _) _ (by positivity)
    (wsum_nonneg _ (fun F => mul_nonneg (hρ0 F) (cw_nonneg _)) _) hα hβ).trans_eq ?_
  congr 1
  show √(wn ρ n (cab1_le n) (tens3 (u a n j1) (u a n j2) (u a n j3)) *
    wn ρ 0 (cab0_le n) (tens3 (u a n j1) (u a n j2) (u a n j3))) = _
  have eA : wn ρ n (cab1_le n) (tens3 (u a n j1) (u a n j2) (u a n j3)) =
      ((n.choose j1 : ℕ) * (n.choose j2 : ℕ) * (n.choose j3 : ℕ) : ℝ) *
        (√(((n.choose j3 : ℕ) : ℝ)⁻¹) * ((n.choose j2 : ℕ) : ℝ)⁻¹) :=
    (wsum_sym3 ha hx (fun i1 i2 i3 => √(((n.choose i3 : ℕ) : ℝ)⁻¹) * ((n.choose i2 : ℕ) : ℝ)⁻¹)).trans
      (sum3_lead_tens3 h1 h2 h3 _)
  have eB : wn ρ 0 (cab0_le n) (tens3 (u a n j1) (u a n j2) (u a n j3)) =
      ((n.choose j1 : ℕ) * (n.choose j2 : ℕ) * (n.choose j3 : ℕ) : ℝ) *
        (√(((n.choose j3 : ℕ) : ℝ)⁻¹) * ((n.choose j1 : ℕ) : ℝ)⁻¹) :=
    (wsum_sym3 ha hx (fun i1 i2 i3 => √(((n.choose i3 : ℕ) : ℝ)⁻¹) * ((n.choose i1 : ℕ) : ℝ)⁻¹)).trans
      (sum3_lead_tens3 h1 h2 h3 _)
  rw [eA, eB, sqrt_gam_aux (choose_pos_real h3) (choose_pos_real h2) (choose_pos_real h1) (by ring),
    sqrt_mul3 (choose_pos_real h1).le (choose_pos_real h2).le]

/-- **A cabled crossing of cables 2 and 3 on a basis vector**: `Γ(X (u_{j₁} ⊗ u_{j₂} ⊗ u_{j₃})) ≤ 3^n Γ_J`, with
cable 1 riding along in the weight. -/
theorem wsum_gam_Xab23_le {B : ℂ} (hB : B = a ∨ B = a⁻¹) {j1 j2 j3 : ℕ} (h1 : j1 ∈ Finset.range (n + 1))
    (h2 : j2 ∈ Finset.range (n + 1)) (h3 : j3 ∈ Finset.range (n + 1)) :
    wsum (gam n) (((tensorCat a (ne_zero_of_norm_one ha)).Xab B (n + n + n) n n n).1 *ᵥ
      tens3 (u a n j1) (u a n j2) (u a n j3)) ≤
      3 ^ n * (√(n.choose j1 : ℕ) * √(n.choose j2 : ℕ) * √(n.choose j3 : ℕ)) := by
  have ha0 := ne_zero_of_norm_one ha
  have hx : Sym3 a (tens3 (u a n j1) (u a n j2) (u a n j3)) := sym3_tens3 a ha0 n j1 j2 j3
  let ρ : (Fin (n + n + n) → Fin 2) → ℝ := fun F => √(cw n (win 0 (cab0_le n) F))
  have hρ0 : ∀ F, 0 ≤ ρ F := fun F => Real.sqrt_nonneg _
  have hρ : OffWin n (n + n) ρ := fun F G hFG => by
    show √(cw n (win 0 (cab0_le n) F)) = √(cw n (win 0 (cab0_le n) G))
    rw [win_eq_of_agree (cab0_le n) (Or.inr (by omega)) hFG]
  have hα := wn_Xab_over ha hB ρ hρ0 (k := n) (b := n) n hρ (cab1_le n) (cab2_le n) hx.2.2
  have hβ := wn_Xab_under ha hB ρ hρ0 (r := n) n n hρ (cab1_le n) (cab2_le n) hx.2.1
  have hgam : gam n = fun F => ρ F * √(cw n (win n (cab1_le n) F)) * √(cw n (win (n + n) (cab2_le n) F)) := by
    funext F; simp only [gam, ρ]; try ring
  rw [hgam]
  refine (wsum_cs ρ _ _ hρ0 (fun F => cw_nonneg _) (fun F => cw_nonneg _) _ (by positivity)
    (wsum_nonneg _ (fun F => mul_nonneg (hρ0 F) (cw_nonneg _)) _) hα hβ).trans_eq ?_
  congr 1
  show √(wn ρ (n + n) (cab2_le n) (tens3 (u a n j1) (u a n j2) (u a n j3)) *
    wn ρ n (cab1_le n) (tens3 (u a n j1) (u a n j2) (u a n j3))) = _
  have eA : wn ρ (n + n) (cab2_le n) (tens3 (u a n j1) (u a n j2) (u a n j3)) =
      ((n.choose j1 : ℕ) * (n.choose j2 : ℕ) * (n.choose j3 : ℕ) : ℝ) *
        (√(((n.choose j1 : ℕ) : ℝ)⁻¹) * ((n.choose j3 : ℕ) : ℝ)⁻¹) :=
    (wsum_sym3 ha hx (fun i1 i2 i3 => √(((n.choose i1 : ℕ) : ℝ)⁻¹) * ((n.choose i3 : ℕ) : ℝ)⁻¹)).trans
      (sum3_lead_tens3 h1 h2 h3 _)
  have eB : wn ρ n (cab1_le n) (tens3 (u a n j1) (u a n j2) (u a n j3)) =
      ((n.choose j1 : ℕ) * (n.choose j2 : ℕ) * (n.choose j3 : ℕ) : ℝ) *
        (√(((n.choose j1 : ℕ) : ℝ)⁻¹) * ((n.choose j2 : ℕ) : ℝ)⁻¹) :=
    (wsum_sym3 ha hx (fun i1 i2 i3 => √(((n.choose i1 : ℕ) : ℝ)⁻¹) * ((n.choose i2 : ℕ) : ℝ)⁻¹)).trans
      (sum3_lead_tens3 h1 h2 h3 _)
  rw [eA, eB, sqrt_gam_aux (choose_pos_real h1) (choose_pos_real h3) (choose_pos_real h2) (by ring),
    sqrt_mul3 (choose_pos_real h1).le (choose_pos_real h2).le]

/-- **A cabled letter on a basis vector** costs at most `3^n` in the Γ-norm. -/
theorem wsum_gam_cross_le (l : ℤ) {j1 j2 j3 : ℕ} (h1 : j1 ∈ Finset.range (n + 1))
    (h2 : j2 ∈ Finset.range (n + 1)) (h3 : j3 ∈ Finset.range (n + 1)) :
    wsum (gam n) (((tensorCat a (ne_zero_of_norm_one ha)).cross a n l).1 *ᵥ
      tens3 (u a n j1) (u a n j2) (u a n j3)) ≤
      3 ^ n * (√(n.choose j1 : ℕ) * √(n.choose j2 : ℕ) * √(n.choose j3 : ℕ)) := by
  have hB : (if 0 < l then a else a⁻¹) = a ∨ (if 0 < l then a else a⁻¹) = a⁻¹ := by
    split_ifs
    · exact Or.inl rfl
    · exact Or.inr rfl
  unfold TLCat.cross
  generalize (if 0 < l then a else a⁻¹) = B at hB
  by_cases hl : l.natAbs = 2
  · simp only [hl, if_true]
    exact wsum_gam_Xab23_le ha hB h1 h2 h3
  · simp only [hl, if_false]
    exact wsum_gam_Xab12_le ha hB h1 h2 h3

/-- **A cabled letter costs at most `3^n` in the Γ-norm**, on every vector q-symmetric on the three cables. -/
theorem gnorm_cross_le (l : ℤ) {x : V ℂ (n + n + n)} (hx : Sym3 a x) :
    gnorm n (((tensorCat a (ne_zero_of_norm_one ha)).cross a n l).1 *ᵥ x) ≤ 3 ^ n * gnorm n x := by
  rw [← wsum_gam_eq ha (sym3_cross a (ne_zero_of_norm_one ha) n l hx)]
  conv_lhs => rw [sym3_eq_sum ha hx]
  simp only [mulVec_sum, mulVec_smul]
  have hω : ∀ F, 0 ≤ gam n F := gam_nonneg
  refine (wsum_sum_le _ hω _ _).trans ?_
  unfold gnorm
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j1 h1 => ?_
  refine (wsum_sum_le _ hω _ _).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j2 h2 => ?_
  refine (wsum_sum_smul_le _ hω _ _ _).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j3 h3 => ?_
  have := wsum_gam_cross_le ha l h1 h2 h3
  calc _ ≤ ‖x (cat3 (lead n j1) (lead n j2) (lead n j3))‖ *
        (3 ^ n * (√(n.choose j1 : ℕ) * √(n.choose j2 : ℕ) * √(n.choose j3 : ℕ))) :=
        mul_le_mul_of_nonneg_left this (norm_nonneg _)
    _ = _ := by ring

/-- **The cabled braid costs at most `3^{n |w|}` in the Γ-norm.** -/
theorem gnorm_cable_le : ∀ (w : List ℤ) {x : V ℂ (n + n + n)}, Sym3 a x →
    gnorm n (((tensorCat a (ne_zero_of_norm_one ha)).cable a n w).1 *ᵥ x) ≤ 3 ^ (n * w.length) * gnorm n x
  | [], x, _ => by
    show gnorm n ((1 : M ℂ (n + n + n) (n + n + n)) *ᵥ x) ≤ _
    rw [one_mulVec, List.length_nil, mul_zero, pow_zero, one_mul]
  | l :: w, x, hx => by
    show gnorm n (((tensorCat a (ne_zero_of_norm_one ha)).cable a n w *
      (tensorCat a (ne_zero_of_norm_one ha)).cross a n l).1 *ᵥ x) ≤ _
    rw [tensorCat_mul_val, ← mulVec_mulVec]
    refine (gnorm_cable_le w (sym3_cross a (ne_zero_of_norm_one ha) n l hx)).trans ?_
    rw [List.length_cons, mul_add, mul_one, pow_add, mul_assoc]
    exact mul_le_mul_of_nonneg_left (gnorm_cross_le ha l hx) (by positivity)

omit ha in
/-- One term of a triple sum of nonnegative terms is at most the sum. -/
theorem le_sum3 {s : Finset ℕ} (t : ℕ → ℕ → ℕ → ℝ) (ht : ∀ i1 i2 i3, 0 ≤ t i1 i2 i3) {j1 j2 j3 : ℕ}
    (h1 : j1 ∈ s) (h2 : j2 ∈ s) (h3 : j3 ∈ s) :
    t j1 j2 j3 ≤ ∑ i1 ∈ s, ∑ i2 ∈ s, ∑ i3 ∈ s, t i1 i2 i3 :=
  calc t j1 j2 j3 ≤ ∑ i3 ∈ s, t j1 j2 i3 := Finset.single_le_sum (fun i _ => ht _ _ i) h3
    _ ≤ ∑ i2 ∈ s, ∑ i3 ∈ s, t j1 i2 i3 := Finset.single_le_sum (f := fun i2 => ∑ i3 ∈ s, t j1 i2 i3)
        (fun _ _ => Finset.sum_nonneg fun _ _ => ht _ _ _) h2
    _ ≤ _ := Finset.single_le_sum (f := fun i1 => ∑ i2 ∈ s, ∑ i3 ∈ s, t i1 i2 i3)
        (fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => ht _ _ _) h1

/-- **Diagonal extraction**: the coordinate of `cable (u_{j₁} ⊗ u_{j₂} ⊗ u_{j₃})` on the leading words of the same
weights has modulus at most `3^{n |w|}`, since `‖y(lead J)‖ Γ_J ≤ Γ(y) ≤ 3^{n |w|} Γ(u_J) = 3^{n |w|} Γ_J`. -/
theorem norm_cable_lead_le (w : List ℤ) {j1 j2 j3 : ℕ} (h1 : j1 ∈ Finset.range (n + 1))
    (h2 : j2 ∈ Finset.range (n + 1)) (h3 : j3 ∈ Finset.range (n + 1)) :
    ‖(((tensorCat a (ne_zero_of_norm_one ha)).cable a n w).1 *ᵥ tens3 (u a n j1) (u a n j2) (u a n j3))
      (cat3 (lead n j1) (lead n j2) (lead n j3))‖ ≤ 3 ^ (n * w.length) := by
  set y := ((tensorCat a (ne_zero_of_norm_one ha)).cable a n w).1 *ᵥ tens3 (u a n j1) (u a n j2) (u a n j3)
  have hy := gnorm_cable_le ha w (sym3_tens3 a (ne_zero_of_norm_one ha) n j1 j2 j3)
  rw [gnorm_tens3 h1 h2 h3] at hy
  have hs : 0 < √(n.choose j1 : ℕ) * √(n.choose j2 : ℕ) * √(n.choose j3 : ℕ) := by
    have := choose_pos_real h1; have := choose_pos_real h2; have := choose_pos_real h3
    positivity
  have hle : ‖y (cat3 (lead n j1) (lead n j2) (lead n j3))‖ *
      (√(n.choose j1 : ℕ) * √(n.choose j2 : ℕ) * √(n.choose j3 : ℕ)) ≤ gnorm n y :=
    le_sum3 (fun i1 i2 i3 => ‖y (cat3 (lead n i1) (lead n i2) (lead n i3))‖ *
      (√(n.choose i1 : ℕ) * √(n.choose i2 : ℕ) * √(n.choose i3 : ℕ))) (fun _ _ _ => by positivity) h1 h2 h3
  exact le_of_mul_le_mul_right (hle.trans hy) hs

/-- **The highest-weight sum of the cabled braid has modulus at most `(n + 1)² 3^{n |w|}`** at `|a| = 1`. -/
theorem norm_hwTrace_cable_le (w : List ℤ) :
    ‖hwTrace a n ((tensorCat a (ne_zero_of_norm_one ha)).cable a n w).1‖ ≤
      ((n : ℝ) + 1) ^ 2 * 3 ^ (n * w.length) := by
  unfold hwTrace
  have h0 : 0 ∈ Finset.range (n + 1) := Finset.mem_range.2 (Nat.succ_pos n)
  calc _ ≤ ∑ j2 ∈ Finset.range (n + 1), ∑ j3 ∈ Finset.range (n + 1), (3 : ℝ) ^ (n * w.length) := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j2 h2 =>
          (norm_sum_le _ _).trans (Finset.sum_le_sum fun j3 h3 => ?_))
        rw [norm_mul, norm_mul, norm_w_eq_one ha, norm_w_eq_one ha, one_mul, one_mul]
        exact norm_cable_lead_le ha w h0 h2 h3
    _ = _ := by
        simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        push_cast; ring

end Letter

/-! ### The coloured Jones polynomial on the unit circle -/

/-- **The coloured Jones polynomial of a 3-braid knot word is at most `(n + 1)² 3^{n |w|}` in modulus at every
point `z` of the unit circle with `[k] ≠ 0` for `1 ≤ k ≤ 30n + 8`.** -/
theorem norm_jonesPoly_eval_le (w : List ℤ) (hw : IsKnotWord w) (n : ℕ) (z : ℂˣ) (hz : ‖(z : ℂ)‖ = 1)
    (hq : ∀ k, 1 ≤ k → k ≤ 30 * n + 8 → Engine.qint (z : ℂ) k ≠ 0) :
    ‖LaurentPolynomial.eval₂ (Int.castRingHom ℂ) z (jonesPoly w n)‖ ≤
      (((n + 1) ^ 2 * 3 ^ (n * w.length) : ℕ) : ℝ) := by
  rw [jonesPoly_eval_hw_complex w hw n z hq, norm_mul, norm_frame_eq_one hz, one_mul]
  push_cast
  exact norm_hwTrace_cable_le hz w

/-- **The same on the grid `exp(i) ω^k` of `Coeff/DFT.lean`**, in the form `abs_coeff_le_of_expGrid` consumes: the
grid points lie on the unit circle and no quantum integer vanishes there (`grid_qint_ne_zero`). -/
theorem norm_jonesPoly_eval_expGrid_le (w : List ℤ) (hw : IsKnotWord w) (n : ℕ) {ω : ℂ} {K : ℕ} (hK : 0 < K)
    (hω : IsPrimitiveRoot ω K) (k : ℕ) (z : ℂˣ) (hz : (z : ℂ) = Complex.exp Complex.I * ω ^ k) :
    ‖LaurentPolynomial.eval₂ (Int.castRingHom ℂ) z (jonesPoly w n)‖ ≤
      (((n + 1) ^ 2 * 3 ^ (n * w.length) : ℕ) : ℝ) := by
  refine norm_jonesPoly_eval_le w hw n z ?_ (fun j hj _ => by rw [hz]; exact grid_qint_ne_zero hK hω k j hj)
  rw [hz, norm_mul, norm_pow, norm_exp_I, hω.norm'_eq_one (by omega), one_pow, one_mul]

end JonesRec.Recon.Coeff

#print axioms JonesRec.Recon.Coeff.norm_jonesPoly_eval_le
#print axioms JonesRec.Recon.Coeff.norm_jonesPoly_eval_expGrid_le
#print axioms JonesRec.Recon.Coeff.norm_hwTrace_cable_le
#print axioms JonesRec.Recon.Coeff.norm_cable_lead_le
#print axioms JonesRec.Recon.Coeff.gnorm_cable_le
#print axioms JonesRec.Recon.Coeff.gnorm_cross_le
#print axioms JonesRec.Recon.Coeff.wsum_gam_eq
#print axioms JonesRec.Recon.Coeff.sym3_eq_sum
#print axioms JonesRec.Recon.Coeff.wn_Xab_over
#print axioms JonesRec.Recon.Coeff.wn_Xab_under
#print axioms JonesRec.Recon.Coeff.wsum_S_le
#print axioms JonesRec.Recon.Coeff.wsum_L_le
#print axioms JonesRec.Recon.Coeff.wsum_opAt_le
#print axioms JonesRec.Recon.Coeff.wsum_cs

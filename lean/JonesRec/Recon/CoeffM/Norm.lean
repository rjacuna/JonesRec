import JonesRec.Recon.CoeffM.HighestWeight
import JonesRec.Recon.Coeff.Norm

/-!
# The Γ-weighted norm on `m` cables: `3^n` per cabled crossing

A step of the linear coefficient bound for a braid on `m = k + 1` strands.  `Coeff/Norm.lean` bounds the `(n + 1)²`
coordinates of the 3-strand highest-weight sum by `3^{n |w|}` each.  This file does the same for the `(n + 1)^k`
coordinates of the `m`-strand sum `hwTraceM` of `CoeffM/HighestWeight.lean`, which gives

`|jonesPolyM k w n (z)| ≤ (n + 1)^k · 3^{n |w|}` at every `z` with `|z| = 1` and `[j] ≠ 0` for
`1 ≤ j ≤ 2(k + 1)n + 2` (`norm_jonesPolyM_eval_le`),

for every knot word `w` on `k + 1` strands, in particular on the grid `exp(i) ω^j` of `Coeff/DFT.lean`
(`norm_jonesPolyM_eval_expGrid_le`, the form `abs_coeff_le_of_expGrid` consumes).

**The norm.**  For a vector `x` of the `k + 1` cables let `Γ(x) = Σ_J ‖x(lead J)‖ Γ_J`, `Γ_J = Π_i √C(n, J i)`, over
`J : Fin (k + 1) → Fin (n + 1)` and the leading words `lead J = (0^{n - J i} 1^{J i})_i` (`gnormM`, `gamJ`).  A vector
q-symmetric on every cable (`SymM`) is `Σ_J x(lead J) · u_{J 0} ⊗ ⋯ ⊗ u_{J k}` (`symM_eq_sum`, from
`eq_sum_of_symSlots`), and at every bit-string at most one of these basis vectors is nonzero (the one of the cable
weights), so `Γ(x)` is also the weighted ℓ¹ sum over bit-strings with weight `gamM F = Π_i C(n, weight F_i)^{-1/2}`
(`wsum_gamM_eq`).  On a basis vector the weighted ℓ¹ sum of a product weight factorises over the cables
(`wsum_tensM_weight`), and `u_j` has `C(n, j)` bit-strings of weight `j`, each of modulus `1` at `|a| = 1`
(`wsum_u_weight`); so `Γ(u_J) = Γ_J` (`wsum_gamM_tensM`).

**One cabled crossing, factor `3^n`.**  The letter `±(j + 1)` crosses cables `j` and `j + 1`: the block crossing
`Xab` at `n j`.  The one-sided bounds of `Coeff/Norm.lean`, (α) `wn_Xab_over` and (β) `wn_Xab_under`, hold with any
extra weight `ρ` that ignores the window of the two cables; here `ρ = Π_{i ≠ j, j + 1} √C(n, weight F_i)^{-1}`, which
lets the other `k - 1` cables ride along (`cabs_eq_of_agree_two`).  On a basis vector `u_J` both right-hand sides
factorise, and Cauchy–Schwarz (`wsum_cs`) combines them into `Γ(X u_J) ≤ 3^n Γ_J` (`wsum_gamM_Xab_le`).  By the triangle inequality
over the basis, `Γ(X x) ≤ 3^n Γ(x)` for every `x` q-symmetric on every cable (`gnormM_crossM_le`), and along a valid
word `Γ(cable x) ≤ 3^{n |w|} Γ(x)` (`gnormM_cableM_le`, with `symM_crossM`).

**Diagonal extraction** (`norm_cableM_lead_le`): `‖(cable u_J)(lead J)‖ Γ_J ≤ Γ(cable u_J) ≤ 3^{n |w|} Γ_J`.  The
`(n + 1)^k` terms of `hwTraceM` are such coordinates (with `J 0 = 0`) times pivotal weights of modulus `1`
(`Coeff.norm_w_eq_one`), which gives `(n + 1)^k 3^{n |w|}` (`norm_hwTraceM_cableM_le`); the framing has modulus `1`
(`Coeff.norm_frame_eq_one`), and `jonesPolyM_eval_hw_complex` identifies the value of `jonesPolyM`.

Mathlib supplies the norms on `ℂ`, `Real.sqrt`, `Fintype.prod_sum`, `Finset.mul_prod_erase` and
`IsPrimitiveRoot.norm'_eq_one`; the project supplies the weighted sums and the one-sided bounds (`Coeff/Norm.lean`),
the q-symmetric calculus (`Coeff/Sym.lean`), the cables (`CoeffM/Cable.lean`), the highest-weight formula
(`CoeffM/HighestWeight.lean`) and the grid (`grid_qint_ne_zero`).

**Headlines.** `norm_jonesPolyM_eval_le`, `norm_jonesPolyM_eval_expGrid_le`, `norm_hwTraceM_cableM_le`,
`norm_cableM_lead_le`, `gnormM_cableM_le`, `gnormM_crossM_le`, `wsum_gamM_Xab_le`, `wsum_gamM_eq`,
`wsum_gamM_tensM`, `wsum_tensM_weight`, `symM_eq_sum`.
-/

namespace JonesRec.Recon.CoeffM
open JonesRec.TLC JonesRec.TLC.TLCat JonesRec.TLC.Tensor JonesRec.Recon.Coeff Matrix

/-! ### The expansion of a vector q-symmetric on every cable -/

section Expansion
variable {K : Type*} [Field K] (A : K)

/-- **A vector q-symmetric on every cable is `Σ_J x(lead J) · u_{J 0} ⊗ ⋯ ⊗ u_{J k}`.** -/
theorem symM_eq_sum (hA : A ≠ 0) {n k : ℕ} {x : V K (NS n k)} (hx : SymM A x) :
    x = ∑ J : Fin (k + 1) → Fin (n + 1), x (glue fun i => lead n (J i)) • tensM fun i => u A n (J i) := by
  have hΦ : SymSlots A (fun g : Fin (k + 1) → Fin n → Fin 2 => x (glue g)) := by
    intro i g
    have e : (fun b => x (glue (Function.update g i b))) = restr (n * i) (cabM_le n k i) (glue g) x := by
      funext b
      simp only [restr, setWin_cab, cabs_glue]
    rw [e]
    exact (symOn_iff_restr A (n * i) (cabM_le n k i) x).1 (hx i) _
  funext F
  rw [← glue_cabs F, eq_sum_of_symSlots A hA _ hΦ (cabs F), Finset.sum_apply]
  refine Finset.sum_congr rfl fun J _ => ?_
  simp only [Pi.smul_apply, smul_eq_mul, tensM, cabs_glue]
  ring

/-- The basis vector `u_{J 0} ⊗ ⋯ ⊗ u_{J k}` vanishes off the bit-strings whose cable weights are `J`. -/
theorem tensM_u_eq_zero {n k : ℕ} (J : Fin (k + 1) → Fin (n + 1)) (g : Fin (k + 1) → Fin n → Fin 2)
    (hJ : J ≠ fun i => ⟨weight (g i), Nat.lt_succ_of_le (weight_le (g i))⟩) :
    (tensM fun i => u A n (J i)) (glue g) = 0 := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hJ
  rw [tensM_glue]
  refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
  rw [u_apply, if_neg]
  intro h
  exact hi (Fin.ext h.symm)

end Expansion

/-! ### Weighted sums on the cables -/

section Weights
variable {n k : ℕ}

/-- The Γ-weight of a bit-string of the `k + 1` cables, `Π_i C(n, weight on cable i)^{-1/2}`. -/
noncomputable def gamM (n k : ℕ) (F : Fin (NS n k) → Fin 2) : ℝ := ∏ i, √(cw n (cabs F i))

/-- `Γ_J = Π_i √C(n, J i)`. -/
noncomputable def gamJ {n k : ℕ} (J : Fin (k + 1) → Fin (n + 1)) : ℝ := ∏ i, √((n.choose (J i) : ℕ) : ℝ)

/-- **The Γ-norm** of a vector of the `k + 1` cables, in the coordinates of the leading words:
`Σ_J ‖x(0^{n - J 0} 1^{J 0}, …, 0^{n - J k} 1^{J k})‖ · Γ_J`.  On vectors q-symmetric on every cable it is the norm
`Σ_J |c_J| Γ_J` in the basis `u_{J 0} ⊗ ⋯ ⊗ u_{J k}`. -/
noncomputable def gnormM (n k : ℕ) (x : V ℂ (NS n k)) : ℝ :=
  ∑ J : Fin (k + 1) → Fin (n + 1), ‖x (glue fun i => lead n (J i))‖ * gamJ J

theorem gamM_nonneg (F : Fin (NS n k) → Fin 2) : 0 ≤ gamM n k F :=
  Finset.prod_nonneg fun _ _ => Real.sqrt_nonneg _

theorem choose_fin_pos (j : Fin (n + 1)) : (0 : ℝ) < ((n.choose j : ℕ) : ℝ) := by
  exact_mod_cast Nat.choose_pos (Nat.lt_succ_iff.1 j.isLt)

theorem gamJ_pos (J : Fin (k + 1) → Fin (n + 1)) : 0 < gamJ J :=
  Finset.prod_pos fun i _ => Real.sqrt_pos.2 (choose_fin_pos (J i))

theorem gnormM_nonneg (x : V ℂ (NS n k)) : 0 ≤ gnormM n k x :=
  Finset.sum_nonneg fun J _ => mul_nonneg (norm_nonneg _) (gamJ_pos J).le

/-- One term of the Γ-norm is at most the Γ-norm. -/
theorem coord_le_gnormM (x : V ℂ (NS n k)) (J : Fin (k + 1) → Fin (n + 1)) :
    ‖x (glue fun i => lead n (J i))‖ * gamJ J ≤ gnormM n k x :=
  Finset.single_le_sum (f := fun J => ‖x (glue fun i => lead n (J i))‖ * gamJ J)
    (fun J _ => mul_nonneg (norm_nonneg _) (gamJ_pos J).le) (Finset.mem_univ J)

/-- A product over the cables, with the two cables `a ≠ b` taken out. -/
theorem prod_split {M : Type*} [CommMonoid M] {a b : Fin (k + 1)} (hab : a ≠ b) (f : Fin (k + 1) → M) :
    ∏ i, f i = f a * f b * ∏ i ∈ (Finset.univ.erase a).erase b, f i := by
  rw [← Finset.mul_prod_erase Finset.univ f (Finset.mem_univ a),
    ← Finset.mul_prod_erase (Finset.univ.erase a) f (Finset.mem_erase.2 ⟨hab.symm, Finset.mem_univ b⟩), mul_assoc]

/-- A product of three kinds of factors: at `a`, at `b`, and at the other cables. -/
theorem prod_sel {M : Type*} [CommMonoid M] {a b : Fin (k + 1)} (hab : a ≠ b) (fa fb fS : Fin (k + 1) → M) :
    ∏ i, (if i = a then fa i else if i = b then fb i else fS i) =
      fa a * fb b * ∏ i ∈ (Finset.univ.erase a).erase b, fS i := by
  rw [prod_split hab, if_pos rfl, if_neg (Ne.symm hab), if_pos rfl]
  congr 1
  refine Finset.prod_congr rfl fun i hi => ?_
  obtain ⟨hib, hia⟩ := Finset.mem_erase.1 hi
  rw [if_neg (Finset.ne_of_mem_erase hia), if_neg hib]

section Unit
variable {a : ℂ} (ha : ‖a‖ = 1)
include ha

/-- At `|a| = 1`, `u_j` has modulus `1` on the bit-strings of weight `j` and vanishes elsewhere. -/
theorem norm_u_apply (j : ℕ) (f : Fin n → Fin 2) : ‖u a n j f‖ = if weight f = j then 1 else 0 := by
  rw [u_apply]
  split_ifs <;> simp [ha]

/-- **A weight depending on the bit weight, on `u_j`**: `Σ_f ‖u_j f‖ φ(weight f) = C(n, j) φ(j)`. -/
theorem wsum_u_weight (φ : ℕ → ℝ) (j : ℕ) :
    wsum (fun f : Fin n → Fin 2 => φ (weight f)) (u a n j) = ((n.choose j : ℕ) : ℝ) * φ j := by
  unfold wsum
  have e : ∀ f : Fin n → Fin 2, ‖u a n j f‖ * φ (weight f) = if weight f = j then φ j else 0 := fun f => by
    rw [norm_u_apply ha]
    split_ifs with h
    · rw [h, one_mul]
    · rw [zero_mul]
  rw [Finset.sum_congr rfl fun f _ => e f, ← Finset.sum_filter, Finset.sum_const, card_weight_eq, nsmul_eq_mul]

/-- **Product weights factorise on basis vectors**: for a weight `Π_i φ_i(weight on cable i)`,
`Σ_F ‖(u_{J 0} ⊗ ⋯ ⊗ u_{J k}) F‖ Π_i φ_i(…) = Π_i C(n, J i) φ_i(J i)`. -/
theorem wsum_tensM_weight (φ : Fin (k + 1) → ℕ → ℝ) (J : Fin (k + 1) → ℕ) :
    wsum (fun F => ∏ i, φ i (weight (cabs F i))) (tensM fun i => u a n (J i)) =
      ∏ i, ((n.choose (J i) : ℕ) : ℝ) * φ i (J i) := by
  unfold wsum
  rw [sum_glue]
  simp only [tensM_glue, cabs_glue, norm_prod, ← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun i (f : Fin n → Fin 2) => ‖u a n (J i) f‖ * φ i (weight f))]
  exact Finset.prod_congr rfl fun i _ => wsum_u_weight ha (φ i) (J i)

/-- **The Γ-weighted sum of a basis vector is `Γ_J`.** -/
theorem wsum_gamM_tensM (J : Fin (k + 1) → Fin (n + 1)) :
    wsum (gamM n k) (tensM fun i => u a n (J i)) = gamJ J :=
  (wsum_tensM_weight ha (fun _ c => √(((n.choose c : ℕ) : ℝ)⁻¹)) (fun i => (J i : ℕ))).trans
    (Finset.prod_congr rfl fun _ _ => mul_sqrt_inv (Nat.cast_nonneg _))

/-- At every bit-string, the modulus of a vector q-symmetric on every cable is the sum of the moduli of its terms in
the basis `u_{J 0} ⊗ ⋯ ⊗ u_{J k}` (at most one of them is nonzero). -/
theorem norm_symM_apply {x : V ℂ (NS n k)} (hx : SymM a x) (F : Fin (NS n k) → Fin 2) :
    ‖x F‖ = ∑ J : Fin (k + 1) → Fin (n + 1),
      ‖x (glue fun i => lead n (J i))‖ * ‖(tensM fun i => u a n (J i)) F‖ := by
  have ha0 := ne_zero_of_norm_one ha
  conv_lhs => rw [symM_eq_sum a ha0 hx]
  rw [Finset.sum_apply, ← glue_cabs F]
  set J0 : Fin (k + 1) → Fin (n + 1) := fun i => ⟨weight (cabs F i), Nat.lt_succ_of_le (weight_le _)⟩
  rw [Finset.sum_eq_single J0 (fun J _ hJ => by
      rw [Pi.smul_apply, tensM_u_eq_zero a J (cabs F) (by simpa using hJ), smul_zero]) (by simp),
    Finset.sum_eq_single J0 (fun J _ hJ => by
      rw [tensM_u_eq_zero a J (cabs F) (by simpa using hJ), norm_zero, mul_zero]) (by simp),
    Pi.smul_apply, smul_eq_mul, norm_mul]

/-- **On vectors q-symmetric on every cable, the Γ-weighted ℓ¹ sum over bit-strings is the Γ-norm.** -/
theorem wsum_gamM_eq {x : V ℂ (NS n k)} (hx : SymM a x) : wsum (gamM n k) x = gnormM n k x := by
  unfold wsum gnormM
  rw [Finset.sum_congr rfl fun F _ => by rw [norm_symM_apply ha hx F, Finset.sum_mul], Finset.sum_comm]
  refine Finset.sum_congr rfl fun J _ => ?_
  rw [← wsum_gamM_tensM ha J, wsum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun F _ => by ring

end Unit

end Weights

/-! ### A cabled crossing costs `3^n` in the Γ-norm -/

section Crossing
variable {n k : ℕ}

theorem win_congr_p {N p p' m : ℕ} (hp : p = p') (h : p + m ≤ N) (h' : p' + m ≤ N) (F : Fin N → Fin 2) :
    win p h F = win p' h' F := by
  subst hp; rfl

/-- Two bit-strings that agree off the cables `j`, `j + 1` agree on every other cable. -/
theorem cabs_eq_of_agree_two {j : ℕ} {i : Fin (k + 1)} (hi1 : (i : ℕ) ≠ j) (hi2 : (i : ℕ) ≠ j + 1)
    {F G : Fin (NS n k) → Fin 2} (h : Agree (n * j) (n + n) F G) : cabs F i = cabs G i := by
  funext t
  refine h _ ?_
  rw [idxM_val]
  have ht := t.isLt
  rcases Nat.lt_or_gt_of_ne hi1 with h1 | h1
  · have := mul_add_le_mul (n := n) (show (i : ℕ) + 1 ≤ j by omega); omega
  · have := Nat.mul_le_mul_left n (show j + 2 ≤ (i : ℕ) by omega)
    rw [mul_add] at this; omega

section Unit
variable {a : ℂ} (ha : ‖a‖ = 1)
include ha

/-- **A cabled crossing of cables `j`, `j + 1` on a basis vector**: `Γ(X (u_{J 0} ⊗ ⋯ ⊗ u_{J k})) ≤ 3^n Γ_J`, by
Cauchy–Schwarz from the one-sided bounds (α) and (β), the other cables riding along in the weight `ρ`. -/
theorem wsum_gamM_Xab_le {B : ℂ} (hB : B = a ∨ B = a⁻¹) (j : ℕ) (hj : j + 1 ≤ k) (J : Fin (k + 1) → Fin (n + 1)) :
    wsum (gamM n k) (((tensorCat a (ne_zero_of_norm_one ha)).Xab B (NS n k) (n * j) n n).1 *ᵥ
      tensM fun i => u a n (J i)) ≤ 3 ^ n * gamJ J := by
  have ha0 := ne_zero_of_norm_one ha
  set ia : Fin (k + 1) := ⟨j, by omega⟩
  set ib : Fin (k + 1) := ⟨j + 1, by omega⟩
  have hab : ia ≠ ib := fun h => by simp [ia, ib, Fin.ext_iff] at h
  set S := (Finset.univ.erase ia).erase ib
  have hmemS : ∀ i ∈ S, (i : ℕ) ≠ j ∧ (i : ℕ) ≠ j + 1 := fun i hi => by
    obtain ⟨hib', hia'⟩ := Finset.mem_erase.1 hi
    have hia'' := Finset.ne_of_mem_erase hia'
    exact ⟨fun h => hia'' (Fin.ext h), fun h => hib' (Fin.ext h)⟩
  set x : V ℂ (NS n k) := tensM fun i => u a n (J i)
  have hx : SymM a x := symM_tensM a fun i => isSym_u a ha0 n (J i)
  set ρ : (Fin (NS n k) → Fin 2) → ℝ := fun F => ∏ i ∈ S, √(cw n (cabs F i))
  have hρ0 : ∀ F, 0 ≤ ρ F := fun F => Finset.prod_nonneg fun _ _ => Real.sqrt_nonneg _
  have hρ : OffWin (n * j) (n + n) ρ := fun F G hFG => Finset.prod_congr rfl fun i hi => by
    rw [cabs_eq_of_agree_two (hmemS i hi).1 (hmemS i hi).2 hFG]
  have hk : n * j + n ≤ NS n k := cabM_le n k ia
  have hjb : n * j + n = n * (ib : ℕ) := by simp only [ib]; ring
  have hN : n * j + n + n ≤ NS n k := by rw [hjb]; exact cabM_le n k ib
  have hα := wn_Xab_over ha hB ρ hρ0 (k := n * j) (b := n) n hρ hk hN (x := x)
    (SymOn.congr_p a hjb.symm (hx ib))
  have hβ := wn_Xab_under ha hB ρ hρ0 (r := n) n (n * j) hρ hk hN (x := x) (hx ia)
  have wa : ∀ F, win (n * j) hk F = cabs F ia := fun F => win_cab ia F
  have wb : ∀ F, win (n * j + n) hN F = cabs F ib := fun F =>
    (win_congr_p hjb hN (cabM_le n k ib) F).trans (win_cab ib F)
  have hgam : gamM n k = fun F => ρ F * √(cw n (win (n * j + n) hN F)) * √(cw n (win (n * j) hk F)) := by
    funext F; rw [wa, wb]; unfold gamM; rw [prod_split hab]; ring
  rw [hgam]
  refine (wsum_cs ρ _ _ hρ0 (fun F => cw_nonneg _) (fun F => cw_nonneg _) _ (by positivity)
    (wsum_nonneg _ (fun F => mul_nonneg (hρ0 F) (cw_nonneg _)) _) hβ hα).trans_eq ?_
  congr 1
  set P : ℝ := ∏ i ∈ S, √((n.choose (J i) : ℕ) : ℝ)
  have hP0 : 0 ≤ P := Finset.prod_nonneg fun _ _ => Real.sqrt_nonneg _
  have hSq : ∀ i ∈ S, ((n.choose (J i) : ℕ) : ℝ) * √(((n.choose (J i) : ℕ) : ℝ)⁻¹) = √((n.choose (J i) : ℕ) : ℝ) :=
    fun i _ => mul_sqrt_inv (Nat.cast_nonneg _)
  have eA : wn ρ (n * j) hk x = ((n.choose (J ib) : ℕ) : ℝ) * P := by
    have e1 := wsum_tensM_weight ha (n := n) (fun i c => if i = ia then ((n.choose c : ℕ) : ℝ)⁻¹ else
      if i = ib then 1 else √(((n.choose c : ℕ) : ℝ)⁻¹)) (fun i => (J i : ℕ))
    have e2 : wn ρ (n * j) hk x = wsum (fun F => ∏ i, (fun i c => if i = ia then ((n.choose c : ℕ) : ℝ)⁻¹ else
        if i = ib then 1 else √(((n.choose c : ℕ) : ℝ)⁻¹)) i (weight (cabs F i))) x := by
      unfold wn; congr 1; funext F;
      rw [prod_sel hab, wa]; simp only [cw, ρ]; ring
    rw [e2, e1]
    simp only [mul_ite]
    rw [prod_sel hab, mul_inv_cancel₀ (choose_fin_pos (J ia)).ne', mul_one, one_mul, Finset.prod_congr rfl hSq]
  have eB : wn ρ (n * j + n) hN x = ((n.choose (J ia) : ℕ) : ℝ) * P := by
    have e1 := wsum_tensM_weight ha (n := n) (fun i c => if i = ia then 1 else
      if i = ib then ((n.choose c : ℕ) : ℝ)⁻¹ else √(((n.choose c : ℕ) : ℝ)⁻¹)) (fun i => (J i : ℕ))
    have e2 : wn ρ (n * j + n) hN x = wsum (fun F => ∏ i, (fun i c => if i = ia then 1 else
        if i = ib then ((n.choose c : ℕ) : ℝ)⁻¹ else √(((n.choose c : ℕ) : ℝ)⁻¹)) i (weight (cabs F i))) x := by
      unfold wn; congr 1; funext F;
      rw [prod_sel hab, wb]; simp only [cw, ρ]; ring
    rw [e2, e1]
    simp only [mul_ite]
    rw [prod_sel hab, mul_inv_cancel₀ (choose_fin_pos (J ib)).ne', mul_one, mul_one, Finset.prod_congr rfl hSq]
  show √(wn ρ (n * j) hk x * wn ρ (n * j + n) hN x) = gamJ J
  rw [eA, eB, show ((n.choose (J ib) : ℕ) : ℝ) * P * (((n.choose (J ia) : ℕ) : ℝ) * P) =
      (((n.choose (J ia) : ℕ) : ℝ) * ((n.choose (J ib) : ℕ) : ℝ)) * (P * P) by ring,
    Real.sqrt_mul (by positivity), Real.sqrt_mul_self hP0, Real.sqrt_mul (Nat.cast_nonneg _)]
  unfold gamJ
  rw [prod_split hab]

/-- **A cabled letter on a basis vector** costs at most `3^n` in the Γ-norm. -/
theorem wsum_gamM_crossM_le (l : ℤ) (hl : 1 ≤ l.natAbs ∧ l.natAbs ≤ k) (J : Fin (k + 1) → Fin (n + 1)) :
    wsum (gamM n k) (((tensorCat a (ne_zero_of_norm_one ha)).crossM a n k l).1 *ᵥ
      tensM fun i => u a n (J i)) ≤ 3 ^ n * gamJ J := by
  have hB : (if 0 < l then a else a⁻¹) = a ∨ (if 0 < l then a else a⁻¹) = a⁻¹ := by
    split_ifs
    · exact Or.inl rfl
    · exact Or.inr rfl
  unfold TLCat.crossM
  generalize (if 0 < l then a else a⁻¹) = B at hB
  obtain ⟨j, hj⟩ : ∃ j, l.natAbs = j + 1 := ⟨l.natAbs - 1, by omega⟩
  rw [hj, Nat.add_sub_cancel]
  exact wsum_gamM_Xab_le ha hB j (by omega) J

/-- **A cabled letter costs at most `3^n` in the Γ-norm**, on every vector q-symmetric on every cable. -/
theorem gnormM_crossM_le (l : ℤ) (hl : 1 ≤ l.natAbs ∧ l.natAbs ≤ k) {x : V ℂ (NS n k)} (hx : SymM a x) :
    gnormM n k (((tensorCat a (ne_zero_of_norm_one ha)).crossM a n k l).1 *ᵥ x) ≤ 3 ^ n * gnormM n k x := by
  rw [← wsum_gamM_eq ha (symM_crossM a (ne_zero_of_norm_one ha) n k l hl hx)]
  conv_lhs => rw [symM_eq_sum a (ne_zero_of_norm_one ha) hx]
  simp only [mulVec_sum, mulVec_smul]
  refine (wsum_sum_smul_le _ gamM_nonneg _ _ _).trans ?_
  unfold gnormM
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun J _ => ?_
  calc _ ≤ ‖x (glue fun i => lead n (J i))‖ * (3 ^ n * gamJ J) :=
        mul_le_mul_of_nonneg_left (wsum_gamM_crossM_le ha l hl J) (norm_nonneg _)
    _ = _ := by ring

/-- **The cabled braid of a valid word costs at most `3^{n |w|}` in the Γ-norm.** -/
theorem gnormM_cableM_le : ∀ (w : List ℤ), Valid k w → ∀ {x : V ℂ (NS n k)}, SymM a x →
    gnormM n k (((tensorCat a (ne_zero_of_norm_one ha)).cableM a n k w).1 *ᵥ x) ≤
      3 ^ (n * w.length) * gnormM n k x
  | [], _, x, _ => by
    show gnormM n k ((1 : M ℂ (NS n k) (NS n k)) *ᵥ x) ≤ _
    rw [one_mulVec, List.length_nil, mul_zero, pow_zero, one_mul]
  | l :: w, hv, x, hx => by
    show gnormM n k (((tensorCat a (ne_zero_of_norm_one ha)).cableM a n k w *
      (tensorCat a (ne_zero_of_norm_one ha)).crossM a n k l).1 *ᵥ x) ≤ _
    rw [tensorCat_mul_val, ← mulVec_mulVec]
    refine (gnormM_cableM_le w hv.tail (symM_crossM a (ne_zero_of_norm_one ha) n k l hv.head hx)).trans ?_
    rw [List.length_cons, mul_add, mul_one, pow_add, mul_assoc]
    exact mul_le_mul_of_nonneg_left (gnormM_crossM_le ha l hv.head hx) (by positivity)

/-- **Diagonal extraction**: the coordinate of `cable (u_{J 0} ⊗ ⋯ ⊗ u_{J k})` on the leading words of the same
weights has modulus at most `3^{n |w|}`, since `‖y(lead J)‖ Γ_J ≤ Γ(y) ≤ 3^{n |w|} Γ(u_J) = 3^{n |w|} Γ_J`. -/
theorem norm_cableM_lead_le (w : List ℤ) (hv : Valid k w) (J : Fin (k + 1) → Fin (n + 1)) :
    ‖(((tensorCat a (ne_zero_of_norm_one ha)).cableM a n k w).1 *ᵥ tensM fun i => u a n (J i))
      (glue fun i => lead n (J i))‖ ≤ 3 ^ (n * w.length) := by
  have hs := symM_tensM a fun i => isSym_u a (ne_zero_of_norm_one ha) n (J i)
  have hy : gnormM n k (((tensorCat a (ne_zero_of_norm_one ha)).cableM a n k w).1 *ᵥ tensM fun i => u a n (J i)) ≤
      3 ^ (n * w.length) * gamJ J := by
    have h := gnormM_cableM_le ha w hv hs
    rwa [← wsum_gamM_eq ha hs, wsum_gamM_tensM ha J] at h
  have hle := coord_le_gnormM (((tensorCat a (ne_zero_of_norm_one ha)).cableM a n k w).1 *ᵥ
    tensM fun i => u a n (J i)) J
  exact le_of_mul_le_mul_right (hle.trans hy) (gamJ_pos J)

/-- **The highest-weight sum of the cabled braid has modulus at most `(n + 1)^k 3^{n |w|}`** at `|a| = 1`. -/
theorem norm_hwTraceM_cableM_le (w : List ℤ) (hv : Valid k w) :
    ‖hwTraceM a n k ((tensorCat a (ne_zero_of_norm_one ha)).cableM a n k w).1‖ ≤
      ((n : ℝ) + 1) ^ k * 3 ^ (n * w.length) := by
  unfold hwTraceM
  calc _ ≤ ∑ _J : Fin k → Fin (n + 1), (3 : ℝ) ^ (n * w.length) := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun J _ => ?_)
        rw [norm_mul, norm_prod, Finset.prod_eq_one (fun p _ => norm_w_eq_one ha n _), one_mul]
        have e1 : (Fin.cons (u a n 0) fun p => u a n (J p) : Fin (k + 1) → V ℂ n) =
            fun i => u a n ((Fin.cons 0 J : Fin (k + 1) → Fin (n + 1)) i) := by
          funext i; refine Fin.cases ?_ (fun p => ?_) i <;> simp
        have e2 : (Fin.cons (lead n 0) fun p => lead n (J p) : Fin (k + 1) → Fin n → Fin 2) =
            fun i => lead n ((Fin.cons 0 J : Fin (k + 1) → Fin (n + 1)) i) := by
          funext i; refine Fin.cases ?_ (fun p => ?_) i <;> simp
        rw [e1, e2]
        exact norm_cableM_lead_le ha w hv _
    _ = _ := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul]
        push_cast; ring

end Unit

end Crossing

/-! ### The coloured Jones polynomial on the unit circle -/

/-- **The coloured Jones polynomial of a knot word on `k + 1` strands is at most `(n + 1)^k 3^{n |w|}` in modulus at
every point `z` of the unit circle with `[j] ≠ 0` for `1 ≤ j ≤ 2(k + 1)n + 2`.** -/
theorem norm_jonesPolyM_eval_le (k : ℕ) (w : List ℤ) (hv : Valid k w) (hw : IsKnotWordM k w) (n : ℕ) (z : ℂˣ)
    (hz : ‖(z : ℂ)‖ = 1) (hq : ∀ j, 1 ≤ j → j ≤ 2 * (k + 1) * n + 2 → Engine.qint (z : ℂ) j ≠ 0) :
    ‖LaurentPolynomial.eval₂ (Int.castRingHom ℂ) z (jonesPolyM k w n)‖ ≤
      (((n + 1) ^ k * 3 ^ (n * w.length) : ℕ) : ℝ) := by
  rw [jonesPolyM_eval_hw_complex k w hv hw n z hq, norm_mul, norm_frame_eq_one hz, one_mul]
  push_cast
  exact norm_hwTraceM_cableM_le hz w hv

/-- **The same on the grid `exp(i) ω^j` of `Coeff/DFT.lean`**, in the form `abs_coeff_le_of_expGrid` consumes: the
grid points lie on the unit circle and no quantum integer vanishes there (`grid_qint_ne_zero`). -/
theorem norm_jonesPolyM_eval_expGrid_le (k : ℕ) (w : List ℤ) (hv : Valid k w) (hw : IsKnotWordM k w) (n : ℕ)
    {ω : ℂ} {K : ℕ} (hK : 0 < K) (hω : IsPrimitiveRoot ω K) (i : ℕ) (z : ℂˣ)
    (hz : (z : ℂ) = Complex.exp Complex.I * ω ^ i) :
    ‖LaurentPolynomial.eval₂ (Int.castRingHom ℂ) z (jonesPolyM k w n)‖ ≤
      (((n + 1) ^ k * 3 ^ (n * w.length) : ℕ) : ℝ) := by
  refine norm_jonesPolyM_eval_le k w hv hw n z ?_ (fun j hj _ => by rw [hz]; exact grid_qint_ne_zero hK hω i j hj)
  rw [hz, norm_mul, norm_pow, norm_exp_I, hω.norm'_eq_one (by omega), one_pow, one_mul]

end JonesRec.Recon.CoeffM

#print axioms JonesRec.Recon.CoeffM.norm_jonesPolyM_eval_le
#print axioms JonesRec.Recon.CoeffM.norm_jonesPolyM_eval_expGrid_le
#print axioms JonesRec.Recon.CoeffM.norm_hwTraceM_cableM_le
#print axioms JonesRec.Recon.CoeffM.norm_cableM_lead_le
#print axioms JonesRec.Recon.CoeffM.gnormM_cableM_le
#print axioms JonesRec.Recon.CoeffM.gnormM_crossM_le
#print axioms JonesRec.Recon.CoeffM.wsum_gamM_Xab_le
#print axioms JonesRec.Recon.CoeffM.wsum_gamM_eq
#print axioms JonesRec.Recon.CoeffM.wsum_gamM_tensM
#print axioms JonesRec.Recon.CoeffM.wsum_tensM_weight
#print axioms JonesRec.Recon.CoeffM.symM_eq_sum

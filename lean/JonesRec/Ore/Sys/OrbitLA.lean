import JonesRec.Ore.Pluecker
import JonesRec.Ore.Sys.Wedge
import JonesRec.Ore.Sys.Trop

/-!
# The system route: the linear algebra of the crude Cauchy–Binet bounds (S7′, part 1)

`Λˢ` (`wedgeMat`) is the unital multiplicative functor of `Sys/Wedge.lean` (Cauchy–Binet, `det_mul_eq_sum_incr`).

* `compInv P n`: the inverse of the column companion `comp P n` when `p₀ pₙ ≠ 0` (`comp_mul_compInv`):
  first column `(-p_{i+1} / p₀)_i`, and `1` at `(i, i + 1)`.
* `val_det_le_prod`: the nonarchimedean Hadamard bound `v (det M) ≤ ∏_t max_a v (M a t)`.
* **Crude Cauchy–Binet** (E.md §4.3, §6.6): every `s × s` minor of `comp P n` has `v ≤ v (pₙ)⁻¹`, and every minor of
  `compInv P n` has `v ≤ v (p₀)⁻¹`, for any valuation `v` with `v (pᵢ) ≤ 1` (polynomial coefficients at a finite
  place): each matrix has only one column with a denominator, and a minor meets it at most once
  (`val_wedge_comp_le`, `val_wedge_compInv_le`).  No Smith form is used.

**Headlines** (namespace `JonesRec.Ore.Sys`): `incr_eq_of_mem`, `compInv`, **`comp_mul_compInv`**,
`val_det_le_prod`, **`val_wedge_comp_le`**, **`val_wedge_compInv_le`**.

Landed from the L7 pilot S6 (`OrbitLA.lean`) with the pilot's own `wedgeMat_mul`, `wedgeMat_one`, `wedgeMat_map`
removed (they are `Sys/Wedge.lean`'s, whose `wedgeMat_map` has the opposite orientation; `Sys/OrbitVal.lean` uses
`← wedgeMat_map`) and the duplicate `val_units_smul'` replaced by `Sys/Trop.lean`'s `val_units_smul`.
-/

namespace JonesRec.Ore.Sys

open SkewPolynomial Multiplicative JonesRec.Ore JonesRec.Ore.DCurv Finset

/-! ## `Λˢ` is a unital multiplicative functor -/

section Wedge

variable {R : Type*} [CommRing R]

/-- Two `s`-subsets with `I` contained in `J` are equal. -/
lemma incr_eq_of_mem {s n : ℕ} (I J : Incr s n) (h : ∀ a, ∃ t, J.1 t = I.1 a) : I = J := by
  classical
  have hsub : Finset.image I.1 univ ⊆ Finset.image J.1 univ := by
    intro x hx
    obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 hx
    obtain ⟨t, ht⟩ := h a
    exact Finset.mem_image.2 ⟨t, mem_univ _, ht⟩
  have hcard : (Finset.image J.1 univ).card ≤ (Finset.image I.1 univ).card := by
    rw [Finset.card_image_of_injective _ I.2.injective, Finset.card_image_of_injective _ J.2.injective]
  have heq := Finset.eq_of_subset_of_card_le hsub hcard
  have hr : Set.range I.1 = Set.range J.1 := by
    have := congrArg (fun S : Finset (Fin n) => (S : Set (Fin n))) heq
    simpa [Finset.coe_image] using this
  exact Subtype.ext ((I.2.range_inj J.2).1 hr)

end Wedge

/-! ## The inverse of the column companion -/

section CompInv

variable {F : Type*} [Field F]

/-- The inverse of `comp P n` (for `p₀ pₙ ≠ 0`): column `0` is `(-p_{i+1} / p₀)_i` (with `p_n` at `i = n - 1`),
and `compInv i (i + 1) = 1`. -/
noncomputable def compInv (P : SkewPolynomial F) (n : ℕ) : Matrix (Fin n) (Fin n) F :=
  Matrix.of fun i j => if (j : ℕ) = 0 then -(P.coeff ((i : ℕ) + 1) / P.coeff 0)
    else (if (i : ℕ) + 1 = j then 1 else 0)

theorem comp_mul_compInv (P : SkewPolynomial F) (m : ℕ) (h0 : P.coeff 0 ≠ 0) (hn : P.coeff (m + 1) ≠ 0) :
    comp P (m + 1) * compInv P (m + 1) = 1 := by
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_castSucc]
  simp only [comp, compInv, Matrix.of_apply, Fin.val_castSucc, Fin.val_last, lt_irrefl, if_false,
    show ∀ t : Fin m, (t : ℕ) + 1 < m + 1 from fun t => by omega, if_true]
  by_cases hj : (j : ℕ) = 0
  · have hj' : j = 0 := Fin.ext hj
    subst hj'
    by_cases hi : (i : ℕ) = 0
    · have hi' : i = 0 := Fin.ext hi
      subst hi'
      simp only [Fin.val_zero, if_true]
      rw [Finset.sum_eq_zero fun t _ => by rw [if_neg (by omega)]; ring, Matrix.one_apply_eq, zero_add]
      field_simp
    · rw [Finset.sum_eq_single ⟨(i : ℕ) - 1, by omega⟩]
      · have e : ((⟨(i : ℕ) - 1, by omega⟩ : Fin m) : ℕ) + 1 = i := by simp; omega
        have hi0 : i ≠ 0 := fun h => hi (by rw [h]; rfl)
        simp only [Fin.val_zero, if_true, e, Matrix.one_apply_ne hi0]
        field_simp
        ring
      · intro t _ ht
        have : ¬ ((i : ℕ) = (t : ℕ) + 1) := fun h => ht (Fin.ext (by simp; omega))
        simp [this]
      · simp
  · have hlast : m + 1 ≠ (j : ℕ) := by have := j.isLt; omega
    rw [Finset.sum_eq_single ⟨(j : ℕ) - 1, by have := j.isLt; omega⟩]
    · have e1 : ((⟨(j : ℕ) - 1, by have := j.isLt; omega⟩ : Fin m) : ℕ) + 1 = j := by simp; omega
      by_cases hij : i = j
      · subst hij; simp [e1, hj, hlast]
      · have hij' : (i : ℕ) ≠ j := fun h => hij (Fin.ext h)
        simp [e1, hj, hlast, hij', Matrix.one_apply_ne hij]
    · intro t _ ht
      have : (t : ℕ) + 1 ≠ j := fun h => ht (Fin.ext (by simp; omega))
      simp [hj, this]
    · simp

end CompInv

/-! ## Nonarchimedean Hadamard and the crude Cauchy–Binet bounds -/

section Crude

variable {F : Type*} [Field F] {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀]

/-- **Nonarchimedean Hadamard**: column bounds bound the determinant. -/
theorem val_det_le_prod (v : Valuation F Γ₀) {ι : Type*} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι F)
    (b : ι → Γ₀) (h : ∀ a t, v (M a t) ≤ b t) : v M.det ≤ ∏ t, b t := by
  rw [Matrix.det_apply]
  refine Valuation.map_sum_le v fun π _ => ?_
  rw [val_units_smul, map_prod]
  exact Finset.prod_le_prod' fun t _ => h (π t) t

/-- At most one factor `λ ≥ 1`, the others `1`. -/
lemma prod_ite_le {s m : ℕ} (J : Fin s → Fin m) (hJ : Function.Injective J) (c0 : Fin m) (lam : Γ₀)
    (hlam : 1 ≤ lam) : ∏ t, (if J t = c0 then lam else 1) ≤ lam := by
  classical
  by_cases h : ∃ t0, J t0 = c0
  · obtain ⟨t0, ht0⟩ := h
    rw [Finset.prod_eq_single t0 (fun t _ ht => if_neg (fun h' => ht (hJ (h'.trans ht0.symm))))
      (fun h' => absurd (mem_univ t0) h'), if_pos ht0]
  · push Not at h
    rw [Finset.prod_eq_one fun t _ => if_neg (h t)]
    exact hlam

/-- **Crude Cauchy–Binet for `comp`**: `v (Λˢ(comp P n)_{I,J}) ≤ v (pₙ)⁻¹` when `v (pᵢ) ≤ 1`. -/
theorem val_wedge_comp_le (v : Valuation F Γ₀) (P : SkewPolynomial F) (n s : ℕ)
    (hint : ∀ i, v (P.coeff i) ≤ 1) (hpn : P.coeff n ≠ 0) (I J : Incr s n) :
    v (wedgeMat (comp P n) s I J) ≤ (v (P.coeff n))⁻¹ := by
  classical
  have hvn : v (P.coeff n) ≠ 0 := (Valuation.ne_zero_iff v).2 hpn
  have hlam : 1 ≤ (v (P.coeff n))⁻¹ := one_le_inv₀ (zero_lt_iff.2 hvn) |>.2 (hint n)
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rcases Nat.eq_zero_or_pos s with rfl | hs
    · simp only [wedgeMat, Matrix.of_apply, Matrix.det_isEmpty, Valuation.map_one]; exact hlam
    · exact (I.1 ⟨0, hs⟩).elim0
  refine le_trans (val_det_le_prod v _
    (fun t => if J.1 t = ⟨n - 1, by omega⟩ then (v (P.coeff n))⁻¹ else 1) fun a t => ?_)
    (prod_ite_le J.1 J.2.injective _ _ hlam)
  simp only [Matrix.submatrix_apply, comp]
  by_cases hl : (J.1 t : ℕ) + 1 < n
  · rw [if_neg (fun h => by rw [h] at hl; simp at hl; omega)]
    simp only [Matrix.of_apply, if_pos hl]
    split_ifs <;> simp
  · rw [if_pos (Fin.ext (by simp; have := (J.1 t).isLt; omega))]
    simp only [Matrix.of_apply, if_neg hl, Valuation.map_neg, map_div₀]
    rw [div_eq_mul_inv]; exact mul_le_of_le_one_left' (hint _)

/-- **Crude Cauchy–Binet for `compInv`**: `v (Λˢ(compInv P n)_{I,J}) ≤ v (p₀)⁻¹` when `v (pᵢ) ≤ 1`. -/
theorem val_wedge_compInv_le (v : Valuation F Γ₀) (P : SkewPolynomial F) (n s : ℕ)
    (hint : ∀ i, v (P.coeff i) ≤ 1) (hp0 : P.coeff 0 ≠ 0) (I J : Incr s n) :
    v (wedgeMat (compInv P n) s I J) ≤ (v (P.coeff 0))⁻¹ := by
  classical
  have hv0 : v (P.coeff 0) ≠ 0 := (Valuation.ne_zero_iff v).2 hp0
  have hlam : 1 ≤ (v (P.coeff 0))⁻¹ := one_le_inv₀ (zero_lt_iff.2 hv0) |>.2 (hint 0)
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rcases Nat.eq_zero_or_pos s with rfl | hs
    · simp only [wedgeMat, Matrix.of_apply, Matrix.det_isEmpty, Valuation.map_one]; exact hlam
    · exact (I.1 ⟨0, hs⟩).elim0
  refine le_trans (val_det_le_prod v _
    (fun t => if J.1 t = ⟨0, hn⟩ then (v (P.coeff 0))⁻¹ else 1) fun a t => ?_)
    (prod_ite_le J.1 J.2.injective _ _ hlam)
  simp only [Matrix.submatrix_apply, compInv, Matrix.of_apply]
  by_cases hl : (J.1 t : ℕ) = 0
  · rw [if_pos (Fin.ext hl), if_pos hl, Valuation.map_neg, map_div₀]
    rw [div_eq_mul_inv]; exact mul_le_of_le_one_left' (hint _)
  · rw [if_neg (fun h => hl (by rw [h]))]
    split_ifs <;> simp [hlam]

end Crude

end JonesRec.Ore.Sys

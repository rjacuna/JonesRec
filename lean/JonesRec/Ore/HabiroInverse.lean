import JonesRec.Ore.Germ

/-! Finite inverse of a Newton (hence Habiro) triangular transform.
No recurrence or all-index annihilation assumption is used. -/
namespace JonesRec.Ore.HabiroInverse
noncomputable section
open Polynomial
variable {K : Type*} [Field K]

def basis (v : ℕ → K) (j : ℕ) : K[X] :=
  ∏ i ∈ Finset.range j, (X - C (v i))

theorem basis_monic (v : ℕ → K) (j : ℕ) : (basis v j).Monic :=
  monic_prod_X_sub_C v (Finset.range j)

theorem basis_natDegree (v : ℕ → K) (j : ℕ) : (basis v j).natDegree = j := by
  simp [basis, natDegree_prod_of_monic, monic_X_sub_C]

theorem basis_eval_zero (v : ℕ → K) {i j : ℕ} (h : i < j) :
    (basis v j).eval (v i) = 0 := by
  simp only [basis, eval_prod, eval_sub, eval_X, eval_C]
  exact Finset.prod_eq_zero (Finset.mem_range.mpr h) (sub_self _)

def expansion (v c : ℕ → K) (k : ℕ) : K[X] :=
  ∑ j ∈ Finset.range (k + 1), C (c j) * basis v j

theorem expansion_coeff (v c : ℕ → K) (k : ℕ) :
    (expansion v c k).coeff k = c k := by
  rw [expansion, Finset.sum_range_succ, coeff_add, finsetSum_coeff]
  have hz : ∑ j ∈ Finset.range k, (C (c j) * basis v j).coeff k = 0 := by
    apply Finset.sum_eq_zero
    intro j hj
    rw [coeff_C_mul, coeff_eq_zero_of_natDegree_lt]
    · simp
    · rw [basis_natDegree]; exact Finset.mem_range.mp hj
  rw [hz, zero_add, coeff_C_mul]
  have hc : (basis v k).coeff k = 1 := by
    simpa only [basis_natDegree] using (basis_monic v k).coeff_natDegree
  rw [hc, mul_one]

theorem expansion_degree (v c : ℕ → K) (k : ℕ) :
    (expansion v c k).degree < ((k + 1 : ℕ) : WithBot ℕ) := by
  apply lt_of_le_of_lt (degree_sum_le _ _)
  apply (Finset.sup_lt_iff (by simp)).mpr
  intro j hj
  apply lt_of_le_of_lt (degree_mul_le _ _)
  have hd : (basis v j).degree = (j : WithBot ℕ) := by
    rw [degree_eq_natDegree (basis_monic v j).ne_zero, basis_natDegree]
  rw [hd]
  calc
    _ ≤ (0 : WithBot ℕ) + j := add_le_add degree_C_le le_rfl
    _ < (k + 1 : ℕ) := by
      rw [zero_add]
      exact_mod_cast Finset.mem_range.mp hj

theorem expansion_eval (v c : ℕ → K) {i k : ℕ} (hi : i ≤ k) :
    (expansion v c k).eval (v i) =
      ∑ j ∈ Finset.range (i + 1), c j * (basis v j).eval (v i) := by
  simp only [expansion, eval_finsetSum, eval_mul, eval_C]
  symm
  apply Finset.sum_subset (Finset.range_mono (by omega))
  intro j hj hji
  rw [basis_eval_zero v (by simp only [Finset.mem_range] at hji; omega), mul_zero]

/-- All entries through k suffice to invert the triangular transform at k. -/
theorem inverse (v c F : ℕ → K) (k : ℕ)
    (hv : Set.InjOn v (Finset.range (k + 1)))
    (hF : ∀ i ≤ k, F i = ∑ j ∈ Finset.range (i + 1), c j * (basis v j).eval (v i)) :
    c k = ∑ i ∈ Finset.range (k + 1),
      F i / ∏ j ∈ (Finset.range (k + 1)).erase i, (v i - v j) := by
  have h := Lagrange.coeff_eq_sum hv (by simpa using expansion_degree v c k)
  simp only [Finset.card_range, Nat.add_sub_cancel, expansion_coeff] at h
  rw [h]
  apply Finset.sum_congr rfl
  intro i hi
  rw [expansion_eval v c (by have := Finset.mem_range.mp hi; omega),
    ← hF i (by have := Finset.mem_range.mp hi; omega)]

#print axioms inverse

def node (q : K) (n : ℕ) : K := q ^ (n + 1) + (q ^ (n + 1))⁻¹

theorem node_injective (q : K) [QGeneric q] : Function.Injective (node q) := by
  intro i j h
  have ha := pow_ne_zero (i + 1) (QGeneric.ne_zero (q := q))
  have hb := pow_ne_zero (j + 1) (QGeneric.ne_zero (q := q))
  unfold node at h
  have hz : (q ^ (i + 1) - q ^ (j + 1)) *
      (q ^ (i + 1) * q ^ (j + 1) - 1) = 0 := by
    field_simp at h
    linear_combination h
  rcases mul_eq_zero.mp hz with h | h
  · have := qpow_injective q (sub_eq_zero.mp h)
    omega
  · have hpow : q ^ ((i + 1) + (j + 1)) = 1 := by
      rw [pow_add]; exact sub_eq_zero.mp h
    exact False.elim (QGeneric.pow_ne_one _ (by omega) hpow)

theorem habiro_inverse (q : K) [QGeneric q] (c F : ℕ → K) (k : ℕ)
    (hF : ∀ i ≤ k, F i = ∑ j ∈ Finset.range (i + 1),
      c j * (basis (node q) j).eval (node q i)) :
    c k = ∑ i ∈ Finset.range (k + 1),
      F i / ∏ j ∈ (Finset.range (k + 1)).erase i, (node q i - node q j) :=
  inverse (node q) c F k (node_injective q).injOn hF

#print axioms habiro_inverse

def coefficients (v F : ℕ → K) (n : ℕ) : K :=
  (F n - ∑ i : Fin n, coefficients v F i * (basis v i).eval (v n)) /
    (basis v n).eval (v n)
termination_by n

theorem diagonal_ne_zero (v : ℕ → K) (hv : Function.Injective v) (n : ℕ) :
    (basis v n).eval (v n) ≠ 0 := by
  classical
  simp only [basis, eval_prod, eval_sub, eval_X, eval_C]
  apply Finset.prod_ne_zero_iff.mpr
  intro i hi
  apply sub_ne_zero.mpr
  intro h
  have := hv h
  have := Finset.mem_range.mp hi
  omega

theorem coefficients_spec (v F : ℕ → K) (hv : Function.Injective v) (n : ℕ) :
    F n = ∑ j ∈ Finset.range (n + 1), coefficients v F j * (basis v j).eval (v n) := by
  rw [Finset.sum_range_succ]
  have hstep : coefficients v F n * (basis v n).eval (v n) =
      F n - ∑ i ∈ Finset.range n, coefficients v F i * (basis v i).eval (v n) := by
    rw [coefficients, div_mul_cancel₀ _ (diagonal_ne_zero v hv n)]
    congr 1
    exact Fin.sum_univ_eq_sum_range (fun i => coefficients v F i * (basis v i).eval (v n)) n
  rw [hstep]
  ring

/-- The inverse is a presentation of the triangularly defined C for any J. -/
theorem source (q : K) [QGeneric q] (F : ℕ → K) (k : ℕ) :
    coefficients (node q) F k = ∑ i ∈ Finset.range (k + 1),
      F i / ∏ j ∈ (Finset.range (k + 1)).erase i, (node q i - node q j) := by
  apply habiro_inverse
  intro i _
  exact coefficients_spec _ _ (node_injective q) i

#print axioms source

def summand (q : K) (F : ℕ → K) (k i : ℕ) : K :=
  if i ≤ k then F i / ∏ j ∈ (Finset.range (k + 1)).erase i, (node q i - node q j)
  else 0

theorem inverse_denominator_ne_zero (q : K) [QGeneric q] (k i : ℕ) :
    (∏ j ∈ (Finset.range (k + 1)).erase i, (node q i - node q j)) ≠ 0 := by
  classical
  apply Finset.prod_ne_zero_iff.mpr
  intro j hj
  apply sub_ne_zero.mpr
  intro h
  exact (Finset.mem_erase.mp hj).1 ((node_injective q h).symm)

/-- Cleared outer shift on the common support. The new endpoint is separate. -/
theorem summand_step (q : K) [QGeneric q] (F : ℕ → K) (k i : ℕ) (hi : i ≤ k) :
    (node q i - node q (k + 1)) * summand q F (k + 1) i = summand q F k i := by
  classical
  have hd := inverse_denominator_ne_zero q k i
  have hn : node q i - node q (k + 1) ≠ 0 := by
    apply sub_ne_zero.mpr
    intro h
    have := node_injective q h
    omega
  have hset : (Finset.range (k + 1 + 1)).erase i =
      insert (k + 1) ((Finset.range (k + 1)).erase i) := by
    rw [Finset.range_add_one, Finset.erase_insert_of_ne (by omega)]
  simp only [summand, if_pos hi, if_pos (show i ≤ k + 1 by omega), hset]
  rw [Finset.prod_insert (by simp)]
  field_simp

theorem summand_outside (q : K) (F : ℕ → K) (k i : ℕ) (hi : k < i) :
    summand q F k i = 0 := by simp [summand, Nat.not_le.mpr hi]

theorem source_bounded (q : K) [QGeneric q] (F : ℕ → K) (k B : ℕ)
    (hB : k < B) :
    coefficients (node q) F k = ∑ i ∈ Finset.range B, summand q F k i := by
  classical
  rw [source]
  have hsmall : (∑ i ∈ Finset.range (k + 1), summand q F k i) =
      ∑ i ∈ Finset.range (k + 1),
        F i / ∏ j ∈ (Finset.range (k + 1)).erase i, (node q i - node q j) := by
    apply Finset.sum_congr rfl
    intro i hi
    rw [summand, if_pos (by have := Finset.mem_range.mp hi; omega)]
  rw [← hsmall]
  apply Finset.sum_subset (Finset.range_mono (by omega))
  intro i _ hi
  rw [summand, if_neg (by simp only [Finset.mem_range] at hi; omega)]

#print axioms source_bounded
end
end JonesRec.Ore.HabiroInverse

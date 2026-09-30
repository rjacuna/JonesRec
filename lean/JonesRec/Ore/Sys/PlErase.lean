import JonesRec.Ore.Pluecker

/-!
# S2: the Plücker vector determines the right factor

`G` of exact order `s`, `s < n`, in the coordinates of `JonesRec/Ore/Pluecker.lean`.  The `s`-subsets
`[0, s] ∖ {i}` (`eraseIncr`) of `Fin n` see only the first `s + 1` columns of `projMat G s n`, which are
`e_0, …, e_{s-1}` and `Eˢ mod D G = -(g_l / g_s)_l` (`coords_monomial_self`).

**Headlines** (namespace `JonesRec.Ore.Sys`).
* `pl_erase_eq`: **`pl_{[0,s]∖{i}} = (-1)^(s-i) g_i / g_s`** (`i = s` is `pl_first`).
* `plOp_pl`: `∑_{i ≤ s} (-1)^(s-i) pl_{[0,s]∖{i}} Eⁱ = g_s⁻¹ G`, so `G` is determined by `s + 1` Plücker coordinates
  (`plOp v` reads the operator off any vector `v` indexed by `s`-subsets; `plOp_smul`).
* `eq_C_mul_of_pl_eq`: right factors of the same order with proportional Plücker vectors (`pl G' = c • pl G`, any
  `c ∈ F`) are proportional: `c = 1` and `G' = (g'_s / g_s) G`.  This is the step "`pl_G ∝ pl_R` ⇒ `G = u R`" of the
  `resolved` classes (MINCERT_FORMAT.md §5.4).
-/

namespace JonesRec.Ore.Sys

open SkewPolynomial Multiplicative JonesRec.Ore JonesRec.Ore.DCurv

variable {F : Type*} [Field F] [MulSemiringAction (Multiplicative ℕ) F]

lemma val_succAbove {m : ℕ} (p : Fin (m + 1)) (j : Fin m) :
    ((p.succAbove j : Fin (m + 1)) : ℕ) = if (j : ℕ) < p then (j : ℕ) else j + 1 := by
  unfold Fin.succAbove
  split_ifs with h1 h2 h2
  · rfl
  · exact absurd (Fin.lt_def.1 h1) h2
  · exact absurd (Fin.lt_def.2 h2) h1
  · rfl

/-- The `s`-subset `[0, s] ∖ {i}` of `Fin n` (for `s < n`). -/
def eraseIncr {s n : ℕ} (hsn : s < n) (i : Fin (s + 1)) : Incr s n :=
  ⟨fun j => Fin.castLE hsn (i.succAbove j), (Fin.strictMono_castLE hsn).comp (Fin.strictMono_succAbove i)⟩

lemma val_eraseIncr {s n : ℕ} (hsn : s < n) (i : Fin (s + 1)) (j : Fin s) :
    (((eraseIncr hsn i).1 j : Fin n) : ℕ) = if (j : ℕ) < i then (j : ℕ) else j + 1 := by
  simp only [eraseIncr, Fin.val_castLE, val_succAbove]

variable {G : SkewPolynomial F} {s n : ℕ}

/-- `Eˢ mod D G = -∑_l (g_l / g_s) Eˡ`. -/
lemma coords_monomial_self (hG : ExactOrd G s) (l : Fin s) :
    coords G s (monomial s 1) l = -(G.coeff l / G.coeff s) := by
  have hR : OrdLT (monomial s 1 - C (G.coeff s)⁻¹ * G) s := by
    intro i hi
    rw [SkewPolynomial.coeff_sub, coeff_C_mul', coeff_monomial]
    rcases Nat.eq_or_lt_of_le hi with rfl | hlt
    · rw [if_pos rfl, inv_mul_cancel₀ hG.2, sub_self]
    · rw [if_neg (by omega), hG.1 i hlt, mul_zero, sub_zero]
  have hrem : rem G s (monomial s 1) = monomial s 1 - C (G.coeff s)⁻¹ * G :=
    rem_unique hG (Q := C (G.coeff s)⁻¹) (by abel) hR
  have hl := l.isLt
  simp only [coords, hrem, SkewPolynomial.coeff_sub, coeff_C_mul', coeff_monomial]
  rw [if_neg (by omega), zero_sub, div_eq_inv_mul]

/-- Columns `< s` of `projMat` are unit vectors. -/
lemma projMat_apply_lt (hG : ExactOrd G s) (l : Fin s) (c : Fin n) (hc : (c : ℕ) < s) :
    projMat G s n l c = if (c : ℕ) = l then 1 else 0 := by
  simp only [projMat, Matrix.of_apply, coords, rem_of_ordLT hG (ordLT_monomial hc _), coeff_monomial]

/-- Column `s` of `projMat` is `-(g_l / g_s)_l`. -/
lemma projMat_apply_eq (hG : ExactOrd G s) (l : Fin s) (c : Fin n) (hc : (c : ℕ) = s) :
    projMat G s n l c = -(G.coeff l / G.coeff s) := by
  simp only [projMat, Matrix.of_apply, hc]
  exact coords_monomial_self hG l

/-- **S2.**  `pl_{[0,s]∖{i}} = (-1)^(s-i) g_i / g_s`. -/
theorem pl_erase_eq (hG : ExactOrd G s) (hsn : s < n) (i : Fin (s + 1)) :
    pl G s n (eraseIncr hsn i) = (-1) ^ (s - i) * (G.coeff i / G.coeff s) := by
  have hi := i.isLt
  by_cases his : (i : ℕ) = s
  · -- the first `s` columns: the identity
    have h1 : (projMat G s n).submatrix id (eraseIncr hsn i).1 = 1 := by
      ext a b
      have hb := b.isLt
      have hv : (((eraseIncr hsn i).1 b : Fin n) : ℕ) = b := by
        rw [val_eraseIncr, if_pos (by omega)]
      rw [Matrix.submatrix_apply, id, projMat_apply_lt hG a _ (by omega), hv, Matrix.one_apply]
      by_cases hab : a = b
      · subst hab; simp
      · rw [if_neg (fun h => hab (Fin.ext h.symm)), if_neg hab]
    rw [pl, h1, Matrix.det_one, his, Nat.sub_self, pow_zero, one_mul, div_self hG.2]
  · -- `i < s`: expand along row `i`
    obtain ⟨t, rfl⟩ : ∃ t, s = t + 1 := ⟨s - 1, by omega⟩
    set A := (projMat G (t + 1) n).submatrix id (eraseIncr hsn i).1 with hA
    set i' : Fin (t + 1) := ⟨i, by omega⟩
    have hrow : ∀ b : Fin (t + 1), b ≠ Fin.last t → A i' b = 0 := by
      intro b hb
      have hb' : (b : ℕ) < t := by
        have := b.isLt; have : (b : ℕ) ≠ t := fun h => hb (Fin.ext h); omega
      have hlt : (((eraseIncr hsn i).1 b : Fin n) : ℕ) < t + 1 := by
        rw [val_eraseIncr]; split_ifs <;> omega
      rw [hA, Matrix.submatrix_apply, id, projMat_apply_lt hG _ _ hlt, if_neg]
      rw [val_eraseIncr]
      simp only [i']
      split_ifs <;> omega
    have hlast : A i' (Fin.last t) = -(G.coeff i / G.coeff (t + 1)) := by
      have hv : (((eraseIncr hsn i).1 (Fin.last t) : Fin n) : ℕ) = t + 1 := by
        rw [val_eraseIncr, if_neg (by simp; omega)]; simp
      rw [hA, Matrix.submatrix_apply, id, projMat_apply_eq hG _ _ hv]
    have hminor : A.submatrix i'.succAbove (Fin.last t).succAbove = 1 := by
      ext a b
      have ha := a.isLt
      have hb := b.isLt
      have hv : (((eraseIncr hsn i).1 ((Fin.last t).succAbove b) : Fin n) : ℕ) =
          if (b : ℕ) < i then (b : ℕ) else b + 1 := by
        rw [val_eraseIncr, Fin.succAbove_last, Fin.val_castSucc]
      have hlt : (((eraseIncr hsn i).1 ((Fin.last t).succAbove b) : Fin n) : ℕ) < t + 1 := by
        rw [hv]; split_ifs <;> omega
      rw [hA, Matrix.submatrix_apply, Matrix.submatrix_apply, id, projMat_apply_lt hG _ _ hlt, hv,
        val_succAbove, Matrix.one_apply]
      simp only [i']
      by_cases hab : a = b
      · subst hab; rw [if_pos (by split_ifs <;> rfl), if_pos rfl]
      · have hab' : (a : ℕ) ≠ b := fun h => hab (Fin.ext h)
        rw [if_neg (by split_ifs <;> omega), if_neg hab]
    rw [pl, ← hA, Matrix.det_succ_row A i', Finset.sum_eq_single (Fin.last t)]
    · rw [hlast, hminor, Matrix.det_one, mul_one, Fin.val_last]
      simp only [i']
      have hpow : ((-1 : F) ^ ((i : ℕ) + t)) * (-1) = (-1) ^ (t + 1 - i) := by
        rw [← pow_succ]
        have : (i : ℕ) + t + 1 = (t + 1 - i) + 2 * i := by omega
        rw [this, pow_add, pow_mul, neg_one_sq, one_pow, mul_one]
      rw [← hpow]; ring
    · intro b _ hb
      rw [hrow b hb, mul_zero, zero_mul]
    · simp

/-- The operator `∑_{i ≤ s} (-1)^(s-i) v_{[0,s]∖{i}} Eⁱ` read off a vector indexed by `s`-subsets. -/
noncomputable def plOp (hsn : s < n) (v : Incr s n → F) : SkewPolynomial F :=
  ∑ i : Fin (s + 1), monomial (i : ℕ) ((-1) ^ (s - i) * v (eraseIncr hsn i))

omit [MulSemiringAction (Multiplicative ℕ) F] in
lemma coeff_plOp (hsn : s < n) (v : Incr s n → F) (j : ℕ) :
    (plOp hsn v).coeff j = if h : j < s + 1 then (-1) ^ (s - j) * v (eraseIncr hsn ⟨j, h⟩) else 0 := by
  classical
  rw [plOp, coeff_finset_sum]
  simp only [coeff_monomial]
  split_ifs with h
  · rw [Finset.sum_eq_single ⟨j, h⟩]
    · simp
    · intro b _ hb
      rw [if_neg]; intro h'; exact hb (Fin.ext h')
    · simp
  · refine Finset.sum_eq_zero fun b _ => ?_
    rw [if_neg]; intro h'; exact h (h' ▸ b.2)

/-- **The Plücker vector determines `G`**: `∑_{i ≤ s} (-1)^(s-i) pl_{[0,s]∖{i}} Eⁱ = g_s⁻¹ G`. -/
theorem plOp_pl (hG : ExactOrd G s) (hsn : s < n) : plOp hsn (pl G s n) = C (G.coeff s)⁻¹ * G := by
  refine SkewPolynomial.ext fun j => ?_
  rw [coeff_plOp, coeff_C_mul']
  split_ifs with h
  · rw [pl_erase_eq hG hsn, ← mul_assoc, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul, div_eq_inv_mul]
  · rw [hG.1 j (by omega), mul_zero]

lemma plOp_smul (hsn : s < n) (c : F) (v : Incr s n → F) : plOp hsn (c • v) = C c * plOp hsn v :=
  SkewPolynomial.ext fun j => by
    rw [coeff_C_mul', coeff_plOp, coeff_plOp]
    split_ifs
    · simp only [Pi.smul_apply, smul_eq_mul]; ring
    · rw [mul_zero]

/-- **Proportional Plücker vectors give proportional right factors.**  If `G`, `G'` both have exact order `s < n`
and `pl G' = c • pl G`, then `c = 1` and `G' = (g'_s / g_s) G`. -/
theorem eq_C_mul_of_pl_eq {G' : SkewPolynomial F} (hG : ExactOrd G s) (hG' : ExactOrd G' s) (hsn : s < n)
    (c : F) (h : ∀ I, pl G' s n I = c * pl G s n I) : G' = C (G'.coeff s / G.coeff s) * G := by
  have hc : c = 1 := by
    have := h (eraseIncr hsn (Fin.last s))
    rw [pl_erase_eq hG hsn, pl_erase_eq hG' hsn, Fin.val_last, div_self hG.2, div_self hG'.2] at this
    simpa using this.symm
  subst hc
  refine SkewPolynomial.ext fun j => ?_
  rw [coeff_C_mul']
  by_cases hj : j < s + 1
  · have := h (eraseIncr hsn ⟨j, hj⟩)
    rw [pl_erase_eq hG hsn, pl_erase_eq hG' hsn, one_mul] at this
    have h1 : G'.coeff j / G'.coeff s = G.coeff j / G.coeff s :=
      mul_left_cancel₀ (pow_ne_zero _ (neg_ne_zero.2 one_ne_zero)) this
    field_simp [hG.2, hG'.2] at h1 ⊢
    linear_combination h1
  · rw [hG.1 j (by omega), hG'.1 j (by omega), mul_zero]

end JonesRec.Ore.Sys

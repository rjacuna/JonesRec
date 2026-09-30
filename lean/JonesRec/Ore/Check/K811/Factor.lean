import JonesRec.Ore.Check.K811.Ahat
import JonesRec.Ore.Check.K811.Ident00
import JonesRec.Ore.Check.K811.Ident01
import JonesRec.Ore.Check.K811.Ident02
import JonesRec.Ore.Check.K811.Ident03
import JonesRec.Ore.Check.K811.Ident04
import JonesRec.Ore.Check.K811.Ident05
import JonesRec.Ore.Check.K811.Ident06
import JonesRec.Ore.Check.K811.Ident07
import JonesRec.Ore.Check.K811.Ident08
import JonesRec.Ore.Check.K811.Ident09
import JonesRec.Ore.Check.K811.Ident10
import JonesRec.Ore.Check.K811.Ident11
import JonesRec.Ore.Check.K811.Ident12
import JonesRec.Ore.Check.K811.Ident13

/-!
# `Â(8_11)` at `q = 2`: the factorisation `D · Â₂ = X' · R` (L3)

At `q = 2`, `Â₂ = X R` with `X = x₀ + x₁ E` of order `1` over `ℚ(x)` and `R` of order `12` with integer polynomial
coefficients (`JonesRec/Ore/Check/K811/RData.lean`).  With `D ∈ ℤ[x]` the common denominator of `x₀, x₁` and
`X' = D X = c₀ + c₁ E`, the identity is `C D · Â₂ = X' · R` in `Dg 2` (`specAt_eq`), coefficientwise
`D aⱼ = c₀ rⱼ + c₁ rⱼ₋₁(2x)` in `ℤ[x]` (`ident`).  Each coefficient identity is one kernel check at `x = 2^1760`
(`kron00`, …, `kron13`, `Ident00.lean`, …; `ListPoly.kronCheck_spec`), which evaluates the row of `Â` at `q = 2` from
its `q`-coefficients.

**Headlines** (namespace `JonesRec.Ore.Check.K811`).
* `specAt_eq : C Dsc * specAt 2 Ahat = Xop * Rop`.
* `Ahat_exactOrd : ExactOrd Ahat.1 13`, `specAt_lc`, `specAt_tc` (`lc` and `tc` of `Â₂` are nonzero).
* `Rop_exactOrd : ExactOrd Rop 12`, `coeff_Rop` (the coefficients of `R` are the lists `Rl i`: the hypothesis `hRc`
  of `no_rightFactor_of_dcurv`), `Xop_exactOrd : ExactOrd Xop 1`, `Dsc_ne_zero`.
-/

namespace JonesRec.Ore.Check.K811

open Polynomial JonesRec.Ore JonesRec.Ore.ListPoly JonesRec.Ore.DCurv

/-- Row `j` of `Â` at `q = 2`, as a coefficient list in `x`. -/
noncomputable def A2 (j : ℕ) : List ℤ := rowVals 2 (rows.getD j (0, []))

lemma Rl_of_le {j : ℕ} (hj : 13 ≤ j) : Rl j = [] :=
  List.getD_eq_default _ _ (by rw [show Rlist.length = 13 from rfl]; exact hj)

lemma Rs_of_le {j : ℕ} (hj : 14 ≤ j) : Rs j = [] := by
  obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
  exact Rl_of_le (by omega)

theorem kron (j : ℕ) (hj : j < 14) : kronCheck Kexp Dl (A2 j) c0l (Rl j) c1l (sigL 1 (Rs j)) = true := by
  interval_cases j
  · exact kron00
  · exact kron01
  · exact kron02
  · exact kron03
  · exact kron04
  · exact kron05
  · exact kron06
  · exact kron07
  · exact kron08
  · exact kron09
  · exact kron10
  · exact kron11
  · exact kron12
  · exact kron13

/-- **`D aⱼ = c₀ rⱼ + c₁ rⱼ₋₁(2x)`** in `ℤ[x]`, for every `j` (`aⱼ` = row `j` of `Â₂`). -/
theorem ident (j : ℕ) : polyOfList Dl * polyOfList (A2 j) =
    polyOfList c0l * polyOfList (Rl j) + polyOfList c1l * (polyOfList (Rs j)).comp (C 2 * X) := by
  rcases Nat.lt_or_ge j 14 with hj | hj
  · have h := kronCheck_spec (kron j hj)
    simpa only [polyOfList_sigL, C_1, one_mul] using h
  · have hA : A2 j = [] := by rw [A2, rows_getD_of_le hj]; rfl
    simp [hA, Rl_of_le (show 13 ≤ j by omega), Rs_of_le hj, polyOfList]

/-! ## The operators at `q = 2` -/

/-- `R`, the cofactor of order `12`. -/
noncomputable def Rop : Dg ((2 : ℤ) : ℚ) := opL 2 Rlist 0

/-- `X' = D X = c₀ + c₁ E`. -/
noncomputable def Xop : Dg ((2 : ℤ) : ℚ) := opL 2 [c0l, c1l] 0

/-- The scalar `D`. -/
noncomputable def Dsc : QRat ℚ ((2 : ℤ) : ℚ) := ιZx 2 (polyOfList Dl)

lemma coeff_Rop (j : ℕ) : Rop.coeff j = ιZx 2 (polyOfList (Rl j)) := coeff_opL_zero 2 Rlist j

lemma coeff_specAt_Ahat (j : ℕ) :
    (specAt 2 Ahat).coeff j = QRat.ofRat (2 : ℚ) (ιZ1 (polyOfList (A2 j))) :=
  coeff_specAt_opQ 2 2 (by norm_num) rows _ j

lemma smul_ιZx (a : ℤ[X]) :
    (Multiplicative.ofAdd 1 • ιZx 2 a : QRat ℚ ((2 : ℤ) : ℚ)) = ιZx 2 (a.comp (C 2 * X)) := by
  rw [ιZx, QRat.smul_one_ofRat, qShift_ιZ1 (by norm_num)]; rfl

lemma Xop_eq : Xop = SkewPolynomial.monomial 0 (ιZx 2 (polyOfList c0l)) +
    SkewPolynomial.monomial 1 (ιZx 2 (polyOfList c1l)) := by
  simp [Xop, opL]

/-- The second term of `(X' R)ⱼ`: `c₁ · σ(r_{j-1})`, and `0` at `j = 0`. -/
lemma second_term (j : ℕ) : (if 1 ≤ j then ιZx 2 (polyOfList c1l) *
      (Multiplicative.ofAdd 1 • Rop.coeff (j - 1) : QRat ℚ ((2 : ℤ) : ℚ)) else 0) =
    ιZx 2 (polyOfList c1l) * ιZx 2 ((polyOfList (Rs j)).comp (C 2 * X)) := by
  cases j with
  | zero => simp [Rs, polyOfList, ιZx_zero]
  | succ k => rw [if_pos (by omega), Nat.add_sub_cancel, coeff_Rop, smul_ιZx]; rfl

/-- **(L3) `C D · Â₂ = X' · R`** in `Dg 2`. -/
theorem specAt_eq : SkewPolynomial.C Dsc * (specAt 2 Ahat : Dg ((2 : ℤ) : ℚ)) = Xop * Rop := by
  refine SkewPolynomial.ext fun j => ?_
  rw [GaussData.coeff_C_mul, coeff_specAt_Ahat, Xop_eq, add_mul, SkewPolynomial.coeff_add, coeff_monomial_mul,
    coeff_monomial_mul, if_pos (Nat.zero_le j), Nat.sub_zero, second_term, coeff_Rop, ofAdd_zero, one_smul]
  have h := congrArg (fun a => QRat.ofRat ((2 : ℤ) : ℚ) (ιZ1 a)) (ident j)
  simp only [map_mul, map_add] at h
  exact h

/-! ## Orders, leading and trailing coefficients -/

lemma c0l_ne : polyOfList c0l ≠ 0 := polyOfList_ne_zero (k := 0) (by decide +kernel)
lemma c1l_ne : polyOfList c1l ≠ 0 := polyOfList_ne_zero (k := 0) (by decide +kernel)
lemma Dl_ne : polyOfList Dl ≠ 0 := polyOfList_ne_zero (k := 153) (by decide +kernel)
lemma R0_ne : polyOfList (Rl 0) ≠ 0 := polyOfList_ne_zero (k := 184) (by decide +kernel)
lemma R12_ne : polyOfList (Rl 12) ≠ 0 := polyOfList_ne_zero (k := 160) (by decide +kernel)
lemma sigR12_ne : (polyOfList (Rl 12)).comp (C 2 * X) ≠ 0 := by
  have h := polyOfList_sigL 1 (Rl 12)
  rw [C_1, one_mul] at h
  rw [← h]; exact polyOfList_ne_zero (k := 160) (by decide +kernel)

lemma A2_13_ne : polyOfList (A2 13) ≠ 0 := by
  intro h0
  have h := ident 13
  have e1 : Rl 13 = [] := Rl_of_le le_rfl
  have e2 : Rs 13 = Rl 12 := rfl
  simp only [h0, e1, e2, polyOfList, mul_zero, zero_add] at h
  exact mul_ne_zero c1l_ne sigR12_ne h.symm

lemma A2_0_ne : polyOfList (A2 0) ≠ 0 := by
  intro h0
  have h := ident 0
  have e2 : Rs 0 = [] := rfl
  simp only [h0, e2, polyOfList, zero_comp, mul_zero, add_zero] at h
  exact mul_ne_zero c0l_ne R0_ne h.symm

/-- The leading coefficient of `Â₂` is nonzero. -/
theorem specAt_lc : (specAt 2 Ahat).coeff 13 ≠ 0 := by
  rw [coeff_specAt_Ahat]; exact (QRat.ofRat _).map_ne_zero_iff.2 (ιZ1_ne_zero A2_13_ne)

/-- The trailing coefficient of `Â₂` is nonzero. -/
theorem specAt_tc : (specAt 2 Ahat).coeff 0 ≠ 0 := by
  rw [coeff_specAt_Ahat]; exact (QRat.ofRat _).map_ne_zero_iff.2 (ιZ1_ne_zero A2_0_ne)

/-- **`Â(8_11)` has exact order `13`.** -/
theorem Ahat_exactOrd : ExactOrd Ahat.1 13 := by
  refine ⟨fun i hi => ?_, fun h => specAt_lc ?_⟩
  · show (opQ rows 0).coeff i = 0
    rw [coeff_opQ_zero, rows_getD_of_le hi, rowZ_nil, ιZ_zero]
  · rw [specAt, coeff_redMap, h, redq_zero, map_zero]

theorem Dsc_ne_zero : Dsc ≠ 0 := ιZx_ne_zero Dl_ne

theorem Rop_exactOrd : ExactOrd Rop 12 := by
  refine ⟨fun i hi => ?_, ?_⟩
  · rw [coeff_Rop, Rl_of_le hi]; exact ιZx_zero 2
  · rw [coeff_Rop]; exact ιZx_ne_zero R12_ne

theorem Xop_exactOrd : ExactOrd Xop 1 := by
  refine ⟨fun i hi => ?_, ?_⟩
  · rw [Xop, coeff_opL_zero, List.getD_eq_default _ _ (by simp; omega)]
    simp [polyOfList, ιZx_zero]
  · rw [Xop, coeff_opL_zero]; exact ιZx_ne_zero c1l_ne

/-- The trailing coefficient of `C D · Â₂` is nonzero. -/
theorem specAt_scaled_tc : (SkewPolynomial.C Dsc * (specAt 2 Ahat : Dg ((2 : ℤ) : ℚ))).coeff 0 ≠ 0 := by
  rw [GaussData.coeff_C_mul]; exact mul_ne_zero Dsc_ne_zero specAt_tc

end JonesRec.Ore.Check.K811

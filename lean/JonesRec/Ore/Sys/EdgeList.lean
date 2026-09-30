import JonesRec.Ore.Sys.EdgeInst
import JonesRec.Ore.ListPoly

/-!
# The system route: edge data of an operator given by integer coefficient lists (S4, the S11 interface)

For `P = opL g ls 0 ∈ Dg g` (`Ore/ListPoly.lean`), the initial form and the admissibility at `0` and `∞` are finite
computations on the lists.  Certificate slope `γ` at `∞` is slope `-γ` of `dgInf` (expansion in `t = 1/x`).  A tiny
example at the end checks `IsNu` and the edge polynomial of a concrete operator by `decide`.

**Headlines** (namespace `JonesRec.Ore.Sys`).
* `dg0_adm_opL`, `dgInf_adm_opL`: admissibility as a finite check on the coefficient lists.
* `dg0_coeff_inForm_opL`, `dgInf_coeff_inForm_opL`, and **`dg0_inForm_opL_vals`**, **`dgInf_inForm_opL_vals`**: the
  initial form as `∑_b C (vals_b · g^{γ C(b,2)}) X^b` for a table `vals` of the integer entries on the line, checked
  by one `decide`; `…_sum` forms.

Landed from the L7 pilot S4 (`EdgeList.lean`) without change of statement.
-/

namespace JonesRec.Ore.Sys

open JonesRec.Ore JonesRec.Ore.DCurv JonesRec.Ore.ListPoly

variable (g : ℤ) (hg : (g : ℚ) ≠ 0)

/-- The coefficient of `x^i` (`i ∈ ℤ`) of an integer list polynomial, as a rational. -/
def cz (l : List ℤ) (i : ℤ) : ℚ := if i < 0 then 0 else (l.getD i.natAbs 0 : ℚ)

theorem dg0_co_opL (ls : List (List ℤ)) (b : ℕ) (i : ℤ) :
    (dg0 g hg).co ((opL g ls 0).coeff b) i = cz (ls.getD b []) i := by
  rw [coeff_opL_zero, dg0_co_ιZx, coeff_polyOfList, cz]

theorem dgInf_co_opL (ls : List (List ℤ)) (b : ℕ) (i : ℤ) :
    (dgInf g hg).co ((opL g ls 0).coeff b) i = cz (ls.getD b []) (-i) := by
  rw [coeff_opL_zero, dgInf_co_ιZx, coeff_polyOfList, cz]
  by_cases h : 0 < i
  · rw [if_pos h, if_pos (by omega)]
  · rw [if_neg h, if_neg (by omega), Int.natAbs_neg]

/-- **The initial form at `0`** of a list operator. -/
theorem dg0_coeff_inForm_opL (ls : List (List ℤ)) (γ ν : ℤ) (b : ℕ) :
    ((dg0 g hg).inForm γ ν (opL g ls 0)).coeff b =
      cz (ls.getD b []) (ν - γ * b) * (g : ℚ) ^ (γ * (b.choose 2 : ℤ)) := by
  rw [Expansion.coeff_inForm, dg0_co_opL]; rfl

/-- **The initial form at `∞`** (Lean slope `γ` = certificate slope `-γ`). -/
theorem dgInf_coeff_inForm_opL (ls : List (List ℤ)) (γ ν : ℤ) (b : ℕ) :
    ((dgInf g hg).inForm γ ν (opL g ls 0)).coeff b =
      cz (ls.getD b []) (γ * b - ν) * ((g : ℚ)⁻¹) ^ (γ * (b.choose 2 : ℤ)) := by
  rw [Expansion.coeff_inForm, dgInf_co_opL, neg_sub]; rfl

lemma cz_eq_zero_of_length (l : List ℤ) {i : ℤ} (h : (l.length : ℤ) ≤ i) : cz l i = 0 := by
  rw [cz, if_neg (by omega), List.getD_eq_default _ _ (by omega)]; simp

/-- **Admissibility at `0` from a finite check.** -/
theorem dg0_adm_opL (ls : List (List ℤ)) (γ ν : ℤ)
    (h : ∀ b < ls.length, ∀ i < (ls.getD b []).length, (i : ℤ) < ν - γ * b → (ls.getD b []).getD i 0 = 0) :
    (dg0 g hg).Adm γ ν (opL g ls 0) := by
  intro b i hi
  rw [dg0_co_opL]
  by_cases hb : b < ls.length
  · by_cases hi0 : i < 0
    · rw [cz, if_pos hi0]
    · by_cases hil : (i.natAbs : ℕ) < (ls.getD b []).length
      · rw [cz, if_neg hi0, h b hb i.natAbs hil (by omega)]; simp
      · exact cz_eq_zero_of_length _ (by omega)
  · rw [List.getD_eq_default _ _ (by omega)]; rw [cz]; split_ifs <;> simp

/-- **Admissibility at `∞` from a finite check.** -/
theorem dgInf_adm_opL (ls : List (List ℤ)) (γ ν : ℤ)
    (h : ∀ b < ls.length, ∀ j < (ls.getD b []).length, (γ * b - ν : ℤ) < j → (ls.getD b []).getD j 0 = 0) :
    (dgInf g hg).Adm γ ν (opL g ls 0) := by
  intro b i hi
  rw [dgInf_co_opL]
  by_cases hb : b < ls.length
  · by_cases hi0 : -i < 0
    · rw [cz, if_pos hi0]
    · by_cases hil : ((-i).natAbs : ℕ) < (ls.getD b []).length
      · rw [cz, if_neg hi0, h b hb (-i).natAbs hil (by omega)]; simp
      · exact cz_eq_zero_of_length _ (by omega)
  · rw [List.getD_eq_default _ _ (by omega)]; rw [cz]; split_ifs <;> simp

/-! ## The initial form as a finite sum, from a table of integer entries (the S11 route for `hedge`) -/

section Vals

open Polynomial

/-- The initial form of a list operator as a finite sum. -/
theorem dg0_inForm_opL_sum (ls : List (List ℤ)) (γ ν : ℤ) :
    (dg0 g hg).inForm γ ν (opL g ls 0) = ∑ b ∈ Finset.range ls.length,
      C (cz (ls.getD b []) (ν - γ * b) * (g : ℚ) ^ (γ * (b.choose 2 : ℤ))) * X ^ b := by
  ext j
  rw [dg0_coeff_inForm_opL, finsetSum_coeff]
  simp only [coeff_C_mul_X_pow]
  rw [Finset.sum_ite_eq]
  split_ifs with h
  · rfl
  · rw [List.getD_eq_default _ _ (by simpa using h)]; simp [cz]

/-- **The initial form from a kernel-checkable table** `vals` of the integer entries on the line `i = ν - γ b`. -/
theorem dg0_inForm_opL_vals (ls : List (List ℤ)) (γ ν : ℤ) (vals : List ℤ) (hlen : vals.length = ls.length)
    (hv : ∀ b < ls.length,
      (if ν - γ * b < 0 then 0 else (ls.getD b []).getD (ν - γ * b).toNat 0) = vals.getD b 0) :
    (dg0 g hg).inForm γ ν (opL g ls 0) = ∑ b ∈ Finset.range vals.length,
      C ((vals.getD b 0 : ℚ) * (g : ℚ) ^ (γ * (b.choose 2 : ℤ))) * X ^ b := by
  rw [dg0_inForm_opL_sum, hlen]
  refine Finset.sum_congr rfl fun b hb => ?_
  have h := hv b (Finset.mem_range.1 hb)
  suffices hc : cz (ls.getD b []) (ν - γ * b) = (vals.getD b 0 : ℚ) by rw [hc]
  unfold cz
  split_ifs at h ⊢ with h1
  · rw [← h]; simp
  · have e : (ν - γ * (b : ℤ)).natAbs = (ν - γ * b).toNat := by omega
    rw [← h, e]

/-- The initial form at `∞` of a list operator as a finite sum. -/
theorem dgInf_inForm_opL_sum (ls : List (List ℤ)) (γ ν : ℤ) :
    (dgInf g hg).inForm γ ν (opL g ls 0) = ∑ b ∈ Finset.range ls.length,
      C (cz (ls.getD b []) (γ * b - ν) * ((g : ℚ)⁻¹) ^ (γ * (b.choose 2 : ℤ))) * X ^ b := by
  ext j
  rw [dgInf_coeff_inForm_opL, finsetSum_coeff]
  simp only [coeff_C_mul_X_pow]
  rw [Finset.sum_ite_eq]
  split_ifs with h
  · rfl
  · rw [List.getD_eq_default _ _ (by simpa using h)]; simp [cz]

/-- **The initial form at `∞` from a kernel-checkable table** `vals` (entries on the line `i = γ b - ν`). -/
theorem dgInf_inForm_opL_vals (ls : List (List ℤ)) (γ ν : ℤ) (vals : List ℤ) (hlen : vals.length = ls.length)
    (hv : ∀ b < ls.length,
      (if γ * b - ν < 0 then 0 else (ls.getD b []).getD (γ * b - ν).toNat 0) = vals.getD b 0) :
    (dgInf g hg).inForm γ ν (opL g ls 0) = ∑ b ∈ Finset.range vals.length,
      C ((vals.getD b 0 : ℚ) * ((g : ℚ)⁻¹) ^ (γ * (b.choose 2 : ℤ))) * X ^ b := by
  rw [dgInf_inForm_opL_sum, hlen]
  refine Finset.sum_congr rfl fun b hb => ?_
  have h := hv b (Finset.mem_range.1 hb)
  suffices hc : cz (ls.getD b []) (γ * b - ν) = (vals.getD b 0 : ℚ) by rw [hc]
  unfold cz
  split_ifs at h ⊢ with h1
  · rw [← h]; simp
  · have e : (γ * (b : ℤ) - ν).natAbs = (γ * b - ν).toNat := by omega
    rw [← h, e]

end Vals

/-! ## A tiny example: `P = (x² + x³) + 3x E + 5 E²` at `q = 2`, slope `1` at `0`

Points `(b, ord p_b) = (0, 2), (1, 1), (2, 0)`: one edge of slope `-1`, so `γ = 1`, `ν = 2`, and
`χ(T) = 1 + 3 T + 5 · 2^(C(2,2)) T² = 1 + 3T + 10T²` (the certificate's formula). -/

example : (dg0 2 (by norm_num)).IsNu 1 2 (opL 2 [[0, 0, 1, 1], [0, 3], [5]] 0) ∧
    (dg0 2 (by norm_num)).edge 1 (opL 2 [[0, 0, 1, 1], [0, 3], [5]] 0) =
      Polynomial.C 1 + Polynomial.C 3 * Polynomial.X + Polynomial.C 10 * Polynomial.X ^ 2 := by
  have hadm : (dg0 2 (by norm_num)).Adm 1 2 (opL 2 [[0, 0, 1, 1], [0, 3], [5]] 0) :=
    dg0_adm_opL 2 _ _ _ _ (by decide)
  have hform : (dg0 2 (by norm_num)).inForm 1 2 (opL 2 [[0, 0, 1, 1], [0, 3], [5]] 0) =
      Polynomial.C 1 + Polynomial.C 3 * Polynomial.X + Polynomial.C 10 * Polynomial.X ^ 2 := by
    ext b
    rw [dg0_coeff_inForm_opL]
    rcases b with _ | _ | _ | b
    · simp [cz]
    · simp [cz, Polynomial.coeff_one]
    · simp [cz, Polynomial.coeff_X_pow, Polynomial.coeff_one]; norm_num
    · have h3 : ([[0, 0, 1, 1], [0, 3], [5]] : List (List ℤ)).getD (b + 3) [] = [] :=
        List.getD_eq_default _ _ (by simp)
      rw [h3]
      simp only [cz, List.getD_nil, Int.cast_zero, ite_self, zero_mul]
      simp [Polynomial.coeff_one]
  have hnu : (dg0 2 (by norm_num)).IsNu 1 2 (opL 2 [[0, 0, 1, 1], [0, 3], [5]] 0) := ⟨hadm, by
    rw [hform]; intro h
    have := congrArg (fun p => Polynomial.coeff p 0) h
    simp at this⟩
  exact ⟨hnu, by rw [((dg0 2 _).edge_of_isNu hnu).2, hform]⟩

end JonesRec.Ore.Sys

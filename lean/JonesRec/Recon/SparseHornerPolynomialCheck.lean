import JonesRec.Recon.SparseHornerPolynomial

namespace JonesRec.Recon.SparseHornerPolynomialCheck
open SparseHornerPolynomial

/-- (2 W + 1) H² + (3 W² + 4), with H = W³ and W = 4. -/
def groups : List (ℕ × List (ℕ × ℕ)) :=
  [(2, [(1,2),(0,1)]), (0, [(2,3),(0,4)])]

theorem nested_packed_binding : (nestedDenote 3 groups).eval 4 = 36916 := by
  exact (nestedShiftEval_correct_of_check 2 3 groups (by decide)).symm.trans (by decide)

theorem nested_mass : (nestedDenote 3 groups).eval 1 = 10 := by
  rw [nestedDenote_eval_one]
  decide

theorem bad_outer_order :
    descending ([(0, [(1,2)]), (2, [(0,1)])] : List (ℕ × List (ℕ × ℕ))) = false := by
  decide

theorem bad_inner_order : descending ([(0,1), (2,3)] : List (ℕ × ℕ)) = false := by
  decide

def signedGroups : List (ℕ × List (ℕ × ℤ)) :=
  [(1, [(2,-3),(0,2)]), (0, [(1,5),(0,-7)])]

theorem signed_split_packed :
    nestedShiftEval 1 3 (positiveGroups signedGroups) = 26 ∧
    nestedShiftEval 1 3 (negativeGroups signedGroups) = 103 := by decide

theorem signed_guards : nestedDescending (positiveGroups signedGroups) = true ∧
    nestedDescending (negativeGroups signedGroups) = true := by
  constructor <;> apply (nestedDescending_mapGroups _ _).trans <;> decide

theorem signed_mass_check : signedMass signedGroups = 17 := by decide

theorem signed_semantics : (nestedDenote 3 signedGroups).eval 2 = -77 := by
  rw [nestedDenote_signed_split]
  norm_num [signedGroups, positiveGroups, negativeGroups, mapGroups, nestedDenote, denote]

theorem power_packed_binding : (nestedDenote 3 groups).eval 4 = 36916 := by
  exact (nestedPowerEval_correct_of_check 2 3 groups (by decide)).symm.trans (by decide)

theorem signed_power_packed :
    nestedPowerEval 1 3 (positiveGroups signedGroups) = 26 ∧
    nestedPowerEval 1 3 (negativeGroups signedGroups) = 103 := by decide

end JonesRec.Recon.SparseHornerPolynomialCheck

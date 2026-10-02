import JonesRec.Recon.PackedNatCandidate
import JonesRec.Recon.SparseHornerPolynomial

namespace JonesRec.Recon.PackedNatCandidateCheck
open SparseHornerPolynomial

def original : List (ℕ × List (ℕ × ℤ)) :=
  [(2,[(3,-2),(1,5),(0,1)]),(0,[(2,3),(0,-7)])]

/-- Elaborates to a Nat literal, not a call to the Horner evaluator. -/
def packedPositive : ℕ := packed_nat_candidate%
  (nestedPowerEval 8 4 (positiveGroups original))

def packedNegative : ℕ := packed_nat_candidate%
  (nestedPowerEval 8 4 (negativeGroups original))

/-- The candidate-generation evaluator is absent from this kernel proof. -/
theorem positive_binding : packedPositive = nestedPowerEval 8 4 (positiveGroups original) := by
  decide

theorem negative_binding : packedNegative = nestedPowerEval 8 4 (negativeGroups original) := by
  decide

theorem positive_semantics :
    packedPositive = (nestedDenote 4 (positiveGroups original)).eval (2^8) :=
  positive_binding.trans (nestedPowerEval_correct_of_check _ _ _ (by decide))

theorem negative_semantics :
    packedNegative = (nestedDenote 4 (negativeGroups original)).eval (2^8) :=
  negative_binding.trans (nestedPowerEval_correct_of_check _ _ _ (by decide))

/-- A one-unit corrupted candidate fails the independent binding check. -/
theorem bad_candidate_rejected :
    decide (packedPositive+1 = nestedPowerEval 8 4 (positiveGroups original)) = false := by
  decide

end JonesRec.Recon.PackedNatCandidateCheck

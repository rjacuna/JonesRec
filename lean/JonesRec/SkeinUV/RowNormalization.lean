import JonesRec.SkeinUV.Columns

/-! The algebraic part of SlideReducer's row/lc normalization. A production
row's t-monomial and regularity checks are stronger than mere nonzeroness;
those specialization obligations remain separate. -/
namespace JonesRec.SkeinUV
open Polynomial
noncomputable section
variable {K M : Type*} [Field K] [AddCommGroup M] [Module K M]

def normalizeRow (p : K[X]) : K[X] := C p.leadingCoeff⁻¹ * p

theorem normalizeRow_monic (p : K[X]) (hp : p ≠ 0) : (normalizeRow p).Monic := by
  apply monic_C_mul_of_mul_leadingCoeff_eq_one
  exact inv_mul_cancel₀ (leadingCoeff_ne_zero.mpr hp)

theorem normalizeRow_degree (p : K[X]) (hp : p ≠ 0) :
    (normalizeRow p).natDegree = p.natDegree := by
  apply natDegree_C_mul
  exact inv_ne_zero (leadingCoeff_ne_zero.mpr hp)

theorem normalizeRow_relation (meaning : K[X] →ₗ[K] M) (p : K[X])
    (hp : meaning p = 0) : meaning (normalizeRow p) = 0 := by
  rw [normalizeRow, ← smul_eq_C_mul, map_smul, hp, smul_zero]

end
end JonesRec.SkeinUV
#print axioms JonesRec.SkeinUV.normalizeRow_monic
#print axioms JonesRec.SkeinUV.normalizeRow_relation

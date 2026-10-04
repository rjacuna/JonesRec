import JonesRec.Skein.K811PhysicalLocal08SourceAliases
import JonesRec.Skein.K811PhysicalLocal08QuotientAliases
import JonesRec.Skein.K811PhysicalFirstRow44
import JonesRec.Holonomic.PhysicalSecondSelectedM811.R08
namespace JonesRec.Skein.K811PhysicalLocal08Actual
open K811PhysicalLocal08SourceAliases K811PhysicalLocal08QuotientAliases
open K811PhysicalSecondLocal08Data811 K811PhysicalFirstCompactAliases
open K811PhysicalFirstRow44 K811PhysicalColorRowLiterals
open Holonomic.PhysicalSecondPrimitiveData811 Holonomic.ThirdSourceMoments811
open Holonomic.PhysicalCoupledColorDecomposition811
set_option maxHeartbeats 0
set_option maxRecDepth 100000
noncomputable section
variable {K : Type*} [Field K] [Algebra ℚ K]
/-- Actual coordinate8 interior coefficient identity. The k2 shift matrix is the
proved finite-source matrix; the first row is the genuine color coefficient. -/
theorem actual_coordinate8 (v : K) [Ore.QGeneric v] (hv : Transcendental ℚ v)
    (n k2 k3 : ℕ) (hk : k2<n) :
    originalFirstRow44 v (v^n) ((v^k2)^2) ((v^k3)^2) 8 =
      literalQuotient130 v (v^n) ((v^k3)^2) 18 * literalShape v (v^n) ((v^k2)^2) 1 +
      literalQuotient130 v (v^n) ((v^k3)^2) 62 * literalShape v (v^n) ((v^k2)^2) 2 +
      literalQuotient130 v (v^n) ((v^k3)^2) 94 * literalShape v (v^n) ((v^k2)^2) 3 +
      originalPrimitive2 v (v^n) (v^2*((v^k2)^2)) ((v^k3)^2) *
        Holonomic.SecondSourceAssembly811.serializedMatrix v n k2 k3 8 8 -
      originalPrimitive2 v (v^n) ((v^k2)^2) ((v^k3)^2) := by
  have h := K811PhysicalSecondLocal08Assembly811.literal_coefficient_at v hv n k2 k3 hk
  have hm : Holonomic.PhysicalSecondSelectedM811.Data.named12 v (v^n) ((v^k2)^2) ((v^k3)^2) =
      Holonomic.SecondSourceAssembly811.serializedMatrix v n k2 k3 8 8 := by
    rw [← Holonomic.PhysicalSecondSelectedM811.R08.actual_matrix_at v n k2 k3 hk 8]
    change Holonomic.PhysicalSecondSelectedM811.Data.named12 _ _ _ _ = Holonomic.PhysicalSecondSelectedM811.Data.value11 _ _ _ _
    exact (Holonomic.PhysicalSecondSelectedM811.Bindings.binding12 _ _ _ _
      (Holonomic.PhysicalSecondSelectedM811.Guards.regular_at v n k2 k3 hk)).symm
  have hc : originalFirstRow44 v (v^n) ((v^k2)^2) ((v^k3)^2) 8 = compact0 v (v^n) ((v^k2)^2) ((v^k3)^2) := by
    rw [actual_first44]
    rfl
  rw [hc]
  change originalNode2 _ _ _ _ = _
  simp only [originalSignedTerms,Fin.sum_univ_succ,Matrix.cons_val_succ,Matrix.cons_val_zero,Matrix.cons_val,originalNode5,originalNode8,originalNode11,originalNode25,
    quotient18_alias,quotient62_alias,quotient94_alias,shape1_alias,shape2_alias,shape3_alias,
    primitive_shifted_alias,primitive_old_alias,matrix_alias _ _ _ _
      (Holonomic.PhysicalSecondSelectedM811.Guards.regular_at v n k2 k3 hk),hm] at h
  linear_combination -h
#print axioms actual_coordinate8
end
end JonesRec.Skein.K811PhysicalLocal08Actual

import JonesRec.Holonomic.ThirdSourceTensorR2C4Actual811
import JonesRec.Holonomic.ThirdSourceTensorR2C5Actual811
import JonesRec.Holonomic.ThirdSourceTensorTopFamilySupport811
import JonesRec.Holonomic.ThirdSourceTensorCoreFinite811

namespace JonesRec.Holonomic.ThirdSourceTensorTopFamilyAssembly811
open ThirdSourceTensorCanonicalBinding811 ThirdSourceTensorSelectedBinding811
open scoped Matrix BigOperators
noncomputable section
variable {K : Type*} [Field K] [Algebra ℚ K]
set_option maxHeartbeats 2000000
abbrev E (i : Fin 4) (v N Y Z : K) : K := ThirdSourceTensorR2C4Actual811.coefficient i v N Y Z
abbrev O (i : Fin 5) (v N Y Z : K) : K := ThirdSourceTensorR2C5Actual811.coefficient i v N Y Z

theorem linear_even_binding (v N Y Z : K) :
    E 2 v N Y Z = O 1 v N Y Z := by rfl
theorem zero_even_binding (v N Y Z : K) :
    E 3 v N Y Z = O 3 v N Y Z := by rfl

def combinedRow (v N Y Z : K) (s : Fin 22) : K :=
    E 0 v N Y Z * coreSelected v N Y 31 s +
    E 1 v N Y Z * coreSelected v N Y 47 s +
    O 0 v N Y Z * coreSelected v N Y 48 s +
    E 2 v N Y Z * coreWeight 0 v N Y Z 4 s +
    O 2 v N Y Z * coreWeight 0 v N Y Z 5 s +
    E 3 v N Y Z * coreWeight 1 v N Y Z 4 s +
    O 4 v N Y Z * coreWeight 1 v N Y Z 5 s

def targetRow (v N Y Z : K) (s : Fin 22) : K :=
    (if s=4 then ThirdSourceTensorNodeAffine811.a1 v N Z / Y else 0) +
    (if s=5 then ThirdSourceTensorNodeAffine811.b1 v N Z / Y else 0)

theorem actual_coefficient_row (v N Y Z : K)
    (hOuter : ThirdSourceIndex811.Regular v N 1 Z)
    (hMoment : ThirdSourceMoments811.Regular v N Y) (hY : Y ≠ 0)
    (hProjection : ThirdSourceGuard811.ProjectionRegular v N Z) :
    combinedRow v N Y Z = targetRow v N Y Z := by
  have h0 : coreWeight 0 v N Y Z 5 4 = 0 :=
    coreWeight_lower_leaf_zero 0 v N Y Z 5 4 (by decide) (by decide)
  have h1 : coreWeight 1 v N Y Z 5 4 = 0 :=
    coreWeight_lower_leaf_zero 1 v N Y Z 5 4 (by decide) (by decide)
  have b31 : coreSelected v N Y 31 = fun s => if s=4 then ThirdSourceMoments811.literalShape v N Y 2 else 0 := by rfl
  have b47 : coreSelected v N Y 47 = fun s => if s=4 then ThirdSourceMoments811.literalShape v N Y 3 else 0 := by rfl
  have b48 : coreSelected v N Y 48 = fun s => if s=5 then ThirdSourceMoments811.literalShape v N Y 3 else 0 := by rfl
  funext s
  fin_cases s
  · have h04 : coreWeight 0 v N Y Z 4 0 = 0 :=
      ThirdSourceTensorTopFamilySupport811.actual_core_family_off 0 0 0 0 v N Y Z (by decide)
    have h05 : coreWeight 0 v N Y Z 5 0 = 0 :=
      ThirdSourceTensorTopFamilySupport811.actual_core_family_off 0 0 1 0 v N Y Z (by decide)
    have h14 : coreWeight 1 v N Y Z 4 0 = 0 :=
      ThirdSourceTensorTopFamilySupport811.actual_core_family_off 1 0 0 0 v N Y Z (by decide)
    have h15 : coreWeight 1 v N Y Z 5 0 = 0 :=
      ThirdSourceTensorTopFamilySupport811.actual_core_family_off 1 0 1 0 v N Y Z (by decide)
    simp [combinedRow,targetRow,b31,b47,b48,h04,h05,h14,h15]
  · have h04 : coreWeight 0 v N Y Z 4 1 = 0 :=
      ThirdSourceTensorTopFamilySupport811.actual_core_family_off 0 0 0 1 v N Y Z (by decide)
    have h05 : coreWeight 0 v N Y Z 5 1 = 0 :=
      ThirdSourceTensorTopFamilySupport811.actual_core_family_off 0 0 1 1 v N Y Z (by decide)
    have h14 : coreWeight 1 v N Y Z 4 1 = 0 :=
      ThirdSourceTensorTopFamilySupport811.actual_core_family_off 1 0 0 1 v N Y Z (by decide)
    have h15 : coreWeight 1 v N Y Z 5 1 = 0 :=
      ThirdSourceTensorTopFamilySupport811.actual_core_family_off 1 0 1 1 v N Y Z (by decide)
    simp [combinedRow,targetRow,b31,b47,b48,h04,h05,h14,h15]
  · have h04 : coreWeight 0 v N Y Z 4 2 = 0 :=
      ThirdSourceTensorTopFamilySupport811.actual_core_family_off 0 0 0 2 v N Y Z (by decide)
    have h05 : coreWeight 0 v N Y Z 5 2 = 0 :=
      ThirdSourceTensorTopFamilySupport811.actual_core_family_off 0 0 1 2 v N Y Z (by decide)
    have h14 : coreWeight 1 v N Y Z 4 2 = 0 :=
      ThirdSourceTensorTopFamilySupport811.actual_core_family_off 1 0 0 2 v N Y Z (by decide)
    have h15 : coreWeight 1 v N Y Z 5 2 = 0 :=
      ThirdSourceTensorTopFamilySupport811.actual_core_family_off 1 0 1 2 v N Y Z (by decide)
    simp [combinedRow,targetRow,b31,b47,b48,h04,h05,h14,h15]
  · have h04 : coreWeight 0 v N Y Z 4 3 = 0 :=
      ThirdSourceTensorTopFamilySupport811.actual_core_family_off 0 0 0 3 v N Y Z (by decide)
    have h05 : coreWeight 0 v N Y Z 5 3 = 0 :=
      ThirdSourceTensorTopFamilySupport811.actual_core_family_off 0 0 1 3 v N Y Z (by decide)
    have h14 : coreWeight 1 v N Y Z 4 3 = 0 :=
      ThirdSourceTensorTopFamilySupport811.actual_core_family_off 1 0 0 3 v N Y Z (by decide)
    have h15 : coreWeight 1 v N Y Z 5 3 = 0 :=
      ThirdSourceTensorTopFamilySupport811.actual_core_family_off 1 0 1 3 v N Y Z (by decide)
    simp [combinedRow,targetRow,b31,b47,b48,h04,h05,h14,h15]
  · simpa [combinedRow,targetRow,h0,h1,b31,b47,b48,E,O] using
      ThirdSourceTensorR2C4Actual811.actual_balance v N Y Z hOuter hMoment hY hProjection.frame
  · simpa [combinedRow,targetRow,linear_even_binding,zero_even_binding,b31,b47,b48] using
      ThirdSourceTensorR2C5Actual811.actual_balance v N Y Z hOuter hMoment hY hProjection
  · have h04 : coreWeight 0 v N Y Z 4 6 = 0 :=
      ThirdSourceTensorTopFamilySupport811.actual_core_family_off 0 0 0 6 v N Y Z (by decide)
    have h05 : coreWeight 0 v N Y Z 5 6 = 0 :=
      ThirdSourceTensorTopFamilySupport811.actual_core_family_off 0 0 1 6 v N Y Z (by decide)
    have h14 : coreWeight 1 v N Y Z 4 6 = 0 :=
      ThirdSourceTensorTopFamilySupport811.actual_core_family_off 1 0 0 6 v N Y Z (by decide)
    have h15 : coreWeight 1 v N Y Z 5 6 = 0 :=
      ThirdSourceTensorTopFamilySupport811.actual_core_family_off 1 0 1 6 v N Y Z (by decide)
    simp [combinedRow,targetRow,b31,b47,b48,h04,h05,h14,h15]
  · have h04 : coreWeight 0 v N Y Z 4 7 = 0 :=
      ThirdSourceTensorTopFamilySupport811.actual_core_family_off 0 0 0 7 v N Y Z (by decide)
    have h05 : coreWeight 0 v N Y Z 5 7 = 0 :=
      ThirdSourceTensorTopFamilySupport811.actual_core_family_off 0 0 1 7 v N Y Z (by decide)
    have h14 : coreWeight 1 v N Y Z 4 7 = 0 :=
      ThirdSourceTensorTopFamilySupport811.actual_core_family_off 1 0 0 7 v N Y Z (by decide)
    have h15 : coreWeight 1 v N Y Z 5 7 = 0 :=
      ThirdSourceTensorTopFamilySupport811.actual_core_family_off 1 0 1 7 v N Y Z (by decide)
    simp [combinedRow,targetRow,b31,b47,b48,h04,h05,h14,h15]
  · have h04 : coreWeight 0 v N Y Z 4 8 = 0 :=
      ThirdSourceTensorTopFamilySupport811.actual_core_family_off 0 0 0 8 v N Y Z (by decide)
    have h05 : coreWeight 0 v N Y Z 5 8 = 0 :=
      ThirdSourceTensorTopFamilySupport811.actual_core_family_off 0 0 1 8 v N Y Z (by decide)
    have h14 : coreWeight 1 v N Y Z 4 8 = 0 :=
      ThirdSourceTensorTopFamilySupport811.actual_core_family_off 1 0 0 8 v N Y Z (by decide)
    have h15 : coreWeight 1 v N Y Z 5 8 = 0 :=
      ThirdSourceTensorTopFamilySupport811.actual_core_family_off 1 0 1 8 v N Y Z (by decide)
    simp [combinedRow,targetRow,b31,b47,b48,h04,h05,h14,h15]
  · have h04 : coreWeight 0 v N Y Z 4 9 = 0 :=
      ThirdSourceTensorTopFamilySupport811.actual_core_family_off 0 0 0 9 v N Y Z (by decide)
    have h05 : coreWeight 0 v N Y Z 5 9 = 0 :=
      ThirdSourceTensorTopFamilySupport811.actual_core_family_off 0 0 1 9 v N Y Z (by decide)
    have h14 : coreWeight 1 v N Y Z 4 9 = 0 :=
      ThirdSourceTensorTopFamilySupport811.actual_core_family_off 1 0 0 9 v N Y Z (by decide)
    have h15 : coreWeight 1 v N Y Z 5 9 = 0 :=
      ThirdSourceTensorTopFamilySupport811.actual_core_family_off 1 0 1 9 v N Y Z (by decide)
    simp [combinedRow,targetRow,b31,b47,b48,h04,h05,h14,h15]
  · have h04 : coreWeight 0 v N Y Z 4 10 = 0 :=
      ThirdSourceTensorTopFamilySupport811.actual_core_family_off 0 0 0 10 v N Y Z (by decide)
    have h05 : coreWeight 0 v N Y Z 5 10 = 0 :=
      ThirdSourceTensorTopFamilySupport811.actual_core_family_off 0 0 1 10 v N Y Z (by decide)
    have h14 : coreWeight 1 v N Y Z 4 10 = 0 :=
      ThirdSourceTensorTopFamilySupport811.actual_core_family_off 1 0 0 10 v N Y Z (by decide)
    have h15 : coreWeight 1 v N Y Z 5 10 = 0 :=
      ThirdSourceTensorTopFamilySupport811.actual_core_family_off 1 0 1 10 v N Y Z (by decide)
    simp [combinedRow,targetRow,b31,b47,b48,h04,h05,h14,h15]
  · have h04 : coreWeight 0 v N Y Z 4 11 = 0 :=
      ThirdSourceTensorTopFamilySupport811.actual_core_family_off 0 0 0 11 v N Y Z (by decide)
    have h05 : coreWeight 0 v N Y Z 5 11 = 0 :=
      ThirdSourceTensorTopFamilySupport811.actual_core_family_off 0 0 1 11 v N Y Z (by decide)
    have h14 : coreWeight 1 v N Y Z 4 11 = 0 :=
      ThirdSourceTensorTopFamilySupport811.actual_core_family_off 1 0 0 11 v N Y Z (by decide)
    have h15 : coreWeight 1 v N Y Z 5 11 = 0 :=
      ThirdSourceTensorTopFamilySupport811.actual_core_family_off 1 0 1 11 v N Y Z (by decide)
    simp [combinedRow,targetRow,b31,b47,b48,h04,h05,h14,h15]
  · have h04 : coreWeight 0 v N Y Z 4 12 = 0 :=
      ThirdSourceTensorTopFamilySupport811.actual_core_family_off 0 0 0 12 v N Y Z (by decide)
    have h05 : coreWeight 0 v N Y Z 5 12 = 0 :=
      ThirdSourceTensorTopFamilySupport811.actual_core_family_off 0 0 1 12 v N Y Z (by decide)
    have h14 : coreWeight 1 v N Y Z 4 12 = 0 :=
      ThirdSourceTensorTopFamilySupport811.actual_core_family_off 1 0 0 12 v N Y Z (by decide)
    have h15 : coreWeight 1 v N Y Z 5 12 = 0 :=
      ThirdSourceTensorTopFamilySupport811.actual_core_family_off 1 0 1 12 v N Y Z (by decide)
    simp [combinedRow,targetRow,b31,b47,b48,h04,h05,h14,h15]
  · have h04 : coreWeight 0 v N Y Z 4 13 = 0 :=
      ThirdSourceTensorTopFamilySupport811.actual_core_family_off 0 0 0 13 v N Y Z (by decide)
    have h05 : coreWeight 0 v N Y Z 5 13 = 0 :=
      ThirdSourceTensorTopFamilySupport811.actual_core_family_off 0 0 1 13 v N Y Z (by decide)
    have h14 : coreWeight 1 v N Y Z 4 13 = 0 :=
      ThirdSourceTensorTopFamilySupport811.actual_core_family_off 1 0 0 13 v N Y Z (by decide)
    have h15 : coreWeight 1 v N Y Z 5 13 = 0 :=
      ThirdSourceTensorTopFamilySupport811.actual_core_family_off 1 0 1 13 v N Y Z (by decide)
    simp [combinedRow,targetRow,b31,b47,b48,h04,h05,h14,h15]
  · have h04 : coreWeight 0 v N Y Z 4 14 = 0 :=
      ThirdSourceTensorTopFamilySupport811.actual_core_family_off 0 0 0 14 v N Y Z (by decide)
    have h05 : coreWeight 0 v N Y Z 5 14 = 0 :=
      ThirdSourceTensorTopFamilySupport811.actual_core_family_off 0 0 1 14 v N Y Z (by decide)
    have h14 : coreWeight 1 v N Y Z 4 14 = 0 :=
      ThirdSourceTensorTopFamilySupport811.actual_core_family_off 1 0 0 14 v N Y Z (by decide)
    have h15 : coreWeight 1 v N Y Z 5 14 = 0 :=
      ThirdSourceTensorTopFamilySupport811.actual_core_family_off 1 0 1 14 v N Y Z (by decide)
    simp [combinedRow,targetRow,b31,b47,b48,h04,h05,h14,h15]
  · have h04 : coreWeight 0 v N Y Z 4 15 = 0 :=
      ThirdSourceTensorTopFamilySupport811.actual_core_family_off 0 0 0 15 v N Y Z (by decide)
    have h05 : coreWeight 0 v N Y Z 5 15 = 0 :=
      ThirdSourceTensorTopFamilySupport811.actual_core_family_off 0 0 1 15 v N Y Z (by decide)
    have h14 : coreWeight 1 v N Y Z 4 15 = 0 :=
      ThirdSourceTensorTopFamilySupport811.actual_core_family_off 1 0 0 15 v N Y Z (by decide)
    have h15 : coreWeight 1 v N Y Z 5 15 = 0 :=
      ThirdSourceTensorTopFamilySupport811.actual_core_family_off 1 0 1 15 v N Y Z (by decide)
    simp [combinedRow,targetRow,b31,b47,b48,h04,h05,h14,h15]
  · have h04 : coreWeight 0 v N Y Z 4 16 = 0 :=
      ThirdSourceTensorTopFamilySupport811.actual_core_family_off 0 0 0 16 v N Y Z (by decide)
    have h05 : coreWeight 0 v N Y Z 5 16 = 0 :=
      ThirdSourceTensorTopFamilySupport811.actual_core_family_off 0 0 1 16 v N Y Z (by decide)
    have h14 : coreWeight 1 v N Y Z 4 16 = 0 :=
      ThirdSourceTensorTopFamilySupport811.actual_core_family_off 1 0 0 16 v N Y Z (by decide)
    have h15 : coreWeight 1 v N Y Z 5 16 = 0 :=
      ThirdSourceTensorTopFamilySupport811.actual_core_family_off 1 0 1 16 v N Y Z (by decide)
    simp [combinedRow,targetRow,b31,b47,b48,h04,h05,h14,h15]
  · have h04 : coreWeight 0 v N Y Z 4 17 = 0 :=
      ThirdSourceTensorTopFamilySupport811.actual_core_family_off 0 0 0 17 v N Y Z (by decide)
    have h05 : coreWeight 0 v N Y Z 5 17 = 0 :=
      ThirdSourceTensorTopFamilySupport811.actual_core_family_off 0 0 1 17 v N Y Z (by decide)
    have h14 : coreWeight 1 v N Y Z 4 17 = 0 :=
      ThirdSourceTensorTopFamilySupport811.actual_core_family_off 1 0 0 17 v N Y Z (by decide)
    have h15 : coreWeight 1 v N Y Z 5 17 = 0 :=
      ThirdSourceTensorTopFamilySupport811.actual_core_family_off 1 0 1 17 v N Y Z (by decide)
    simp [combinedRow,targetRow,b31,b47,b48,h04,h05,h14,h15]
  · have h04 : coreWeight 0 v N Y Z 4 18 = 0 :=
      ThirdSourceTensorTopFamilySupport811.actual_core_family_off 0 0 0 18 v N Y Z (by decide)
    have h05 : coreWeight 0 v N Y Z 5 18 = 0 :=
      ThirdSourceTensorTopFamilySupport811.actual_core_family_off 0 0 1 18 v N Y Z (by decide)
    have h14 : coreWeight 1 v N Y Z 4 18 = 0 :=
      ThirdSourceTensorTopFamilySupport811.actual_core_family_off 1 0 0 18 v N Y Z (by decide)
    have h15 : coreWeight 1 v N Y Z 5 18 = 0 :=
      ThirdSourceTensorTopFamilySupport811.actual_core_family_off 1 0 1 18 v N Y Z (by decide)
    simp [combinedRow,targetRow,b31,b47,b48,h04,h05,h14,h15]
  · have h04 : coreWeight 0 v N Y Z 4 19 = 0 :=
      ThirdSourceTensorTopFamilySupport811.actual_core_family_off 0 0 0 19 v N Y Z (by decide)
    have h05 : coreWeight 0 v N Y Z 5 19 = 0 :=
      ThirdSourceTensorTopFamilySupport811.actual_core_family_off 0 0 1 19 v N Y Z (by decide)
    have h14 : coreWeight 1 v N Y Z 4 19 = 0 :=
      ThirdSourceTensorTopFamilySupport811.actual_core_family_off 1 0 0 19 v N Y Z (by decide)
    have h15 : coreWeight 1 v N Y Z 5 19 = 0 :=
      ThirdSourceTensorTopFamilySupport811.actual_core_family_off 1 0 1 19 v N Y Z (by decide)
    simp [combinedRow,targetRow,b31,b47,b48,h04,h05,h14,h15]
  · have h04 : coreWeight 0 v N Y Z 4 20 = 0 :=
      ThirdSourceTensorTopFamilySupport811.actual_core_family_off 0 0 0 20 v N Y Z (by decide)
    have h05 : coreWeight 0 v N Y Z 5 20 = 0 :=
      ThirdSourceTensorTopFamilySupport811.actual_core_family_off 0 0 1 20 v N Y Z (by decide)
    have h14 : coreWeight 1 v N Y Z 4 20 = 0 :=
      ThirdSourceTensorTopFamilySupport811.actual_core_family_off 1 0 0 20 v N Y Z (by decide)
    have h15 : coreWeight 1 v N Y Z 5 20 = 0 :=
      ThirdSourceTensorTopFamilySupport811.actual_core_family_off 1 0 1 20 v N Y Z (by decide)
    simp [combinedRow,targetRow,b31,b47,b48,h04,h05,h14,h15]
  · have h04 : coreWeight 0 v N Y Z 4 21 = 0 :=
      ThirdSourceTensorTopFamilySupport811.actual_core_family_off 0 0 0 21 v N Y Z (by decide)
    have h05 : coreWeight 0 v N Y Z 5 21 = 0 :=
      ThirdSourceTensorTopFamilySupport811.actual_core_family_off 0 0 1 21 v N Y Z (by decide)
    have h14 : coreWeight 1 v N Y Z 4 21 = 0 :=
      ThirdSourceTensorTopFamilySupport811.actual_core_family_off 1 0 0 21 v N Y Z (by decide)
    have h15 : coreWeight 1 v N Y Z 5 21 = 0 :=
      ThirdSourceTensorTopFamilySupport811.actual_core_family_off 1 0 1 21 v N Y Z (by decide)
    simp [combinedRow,targetRow,b31,b47,b48,h04,h05,h14,h15]
#print axioms linear_even_binding
#print axioms zero_even_binding
#print axioms actual_coefficient_row
end
end JonesRec.Holonomic.ThirdSourceTensorTopFamilyAssembly811

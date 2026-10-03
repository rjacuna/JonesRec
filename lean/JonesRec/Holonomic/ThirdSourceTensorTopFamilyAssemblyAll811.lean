import JonesRec.Holonomic.ThirdSourceTensorR2C4Actual811
import JonesRec.Holonomic.ThirdSourceTensorR2C5Actual811
import JonesRec.Holonomic.ThirdSourceTensorTopFamilySupport811
import JonesRec.Holonomic.ThirdSourceTensorCoreFinite811

namespace JonesRec.Holonomic.ThirdSourceTensorTopFamilyAssemblyAll811
open ThirdSourceTensorCanonicalBinding811 ThirdSourceTensorSelectedBinding811
open scoped Matrix BigOperators
noncomputable section
variable {K : Type*} [Field K] [Algebra ℚ K]
set_option autoImplicit false
set_option maxHeartbeats 2000000
abbrev E (i : Fin 4) (v N Y Z : K) : K := ThirdSourceTensorR2C4Actual811.coefficient i v N Y Z
abbrev O (i : Fin 5) (v N Y Z : K) : K := ThirdSourceTensorR2C5Actual811.coefficient i v N Y Z

theorem linear_even_binding (v N Y Z : K) :
    E 2 v N Y Z = O 1 v N Y Z := by rfl
theorem zero_even_binding (v N Y Z : K) :
    E 3 v N Y Z = O 3 v N Y Z := by rfl

def combinedRow (family : Fin 6) (v N Y Z : K) (s : Fin 22) : K :=
    E 0 v N Y Z * coreSelected v N Y (ThirdSourceTensorR2C4Actual811.familySelected1 family) s +
    E 1 v N Y Z * coreSelected v N Y (ThirdSourceTensorR2C4Actual811.familySelected2 family) s +
    O 0 v N Y Z * coreSelected v N Y (ThirdSourceTensorR2C5Actual811.selectedRow family) s +
    E 2 v N Y Z * coreWeight 0 v N Y Z (ThirdSourceTensorR2C5Actual811.evenColumn family) s +
    O 2 v N Y Z * coreWeight 0 v N Y Z (ThirdSourceTensorR2C5Actual811.oddColumn family) s +
    E 3 v N Y Z * coreWeight 1 v N Y Z (ThirdSourceTensorR2C5Actual811.evenColumn family) s +
    O 4 v N Y Z * coreWeight 1 v N Y Z (ThirdSourceTensorR2C5Actual811.oddColumn family) s

def targetRow (family : Fin 6) (v N Y Z : K) (s : Fin 22) : K :=
    (if s=ThirdSourceTensorR2C5Actual811.evenColumn family then ThirdSourceTensorNodeAffine811.a1 v N Z / Y else 0) +
    (if s=ThirdSourceTensorR2C5Actual811.oddColumn family then ThirdSourceTensorNodeAffine811.b1 v N Z / Y else 0)

theorem actual_coefficient_row (family : Fin 6) (v N Y Z : K)
    (hOuter : ThirdSourceIndex811.Regular v N 1 Z)
    (hMoment : ThirdSourceMoments811.Regular v N Y) (hY : Y ≠ 0)
    (hProjection : ThirdSourceGuard811.ProjectionRegular v N Z) :
    combinedRow family v N Y Z = targetRow family v N Y Z := by
  fin_cases family
  · have h0 : coreWeight 0 v N Y Z 5 4 = 0 := coreWeight_lower_leaf_zero 0 v N Y Z 5 4 (by decide) (by decide)
    have h1 : coreWeight 1 v N Y Z 5 4 = 0 := coreWeight_lower_leaf_zero 1 v N Y Z 5 4 (by decide) (by decide)
    have b31 : coreSelected v N Y 31 = fun s => if s=4 then ThirdSourceMoments811.literalShape v N Y 2 else 0 := by rfl
    have b47 : coreSelected v N Y 47 = fun s => if s=4 then ThirdSourceMoments811.literalShape v N Y 3 else 0 := by rfl
    have b48 : coreSelected v N Y 48 = fun s => if s=5 then ThirdSourceMoments811.literalShape v N Y 3 else 0 := by rfl
    funext s
    fin_cases s
    · have h00 : coreWeight 0 v N Y Z 4 0 = 0 :=
        ThirdSourceTensorTopFamilySupport811.actual_core_family_off 0 0 0 0 v N Y Z (by decide)
      have h01 : coreWeight 0 v N Y Z 5 0 = 0 :=
        ThirdSourceTensorTopFamilySupport811.actual_core_family_off 0 0 1 0 v N Y Z (by decide)
      have h10 : coreWeight 1 v N Y Z 4 0 = 0 :=
        ThirdSourceTensorTopFamilySupport811.actual_core_family_off 1 0 0 0 v N Y Z (by decide)
      have h11 : coreWeight 1 v N Y Z 5 0 = 0 :=
        ThirdSourceTensorTopFamilySupport811.actual_core_family_off 1 0 1 0 v N Y Z (by decide)
      simp [combinedRow,targetRow,ThirdSourceTensorR2C4Actual811.familyColumn,ThirdSourceTensorR2C4Actual811.familySelected1,ThirdSourceTensorR2C4Actual811.familySelected2,ThirdSourceTensorR2C5Actual811.selectedRow,ThirdSourceTensorR2C5Actual811.evenColumn,ThirdSourceTensorR2C5Actual811.oddColumn,b31,b47,b48,h00,h01,h10,h11]
    · have h00 : coreWeight 0 v N Y Z 4 1 = 0 :=
        ThirdSourceTensorTopFamilySupport811.actual_core_family_off 0 0 0 1 v N Y Z (by decide)
      have h01 : coreWeight 0 v N Y Z 5 1 = 0 :=
        ThirdSourceTensorTopFamilySupport811.actual_core_family_off 0 0 1 1 v N Y Z (by decide)
      have h10 : coreWeight 1 v N Y Z 4 1 = 0 :=
        ThirdSourceTensorTopFamilySupport811.actual_core_family_off 1 0 0 1 v N Y Z (by decide)
      have h11 : coreWeight 1 v N Y Z 5 1 = 0 :=
        ThirdSourceTensorTopFamilySupport811.actual_core_family_off 1 0 1 1 v N Y Z (by decide)
      simp [combinedRow,targetRow,ThirdSourceTensorR2C4Actual811.familyColumn,ThirdSourceTensorR2C4Actual811.familySelected1,ThirdSourceTensorR2C4Actual811.familySelected2,ThirdSourceTensorR2C5Actual811.selectedRow,ThirdSourceTensorR2C5Actual811.evenColumn,ThirdSourceTensorR2C5Actual811.oddColumn,b31,b47,b48,h00,h01,h10,h11]
    · have h00 : coreWeight 0 v N Y Z 4 2 = 0 :=
        ThirdSourceTensorTopFamilySupport811.actual_core_family_off 0 0 0 2 v N Y Z (by decide)
      have h01 : coreWeight 0 v N Y Z 5 2 = 0 :=
        ThirdSourceTensorTopFamilySupport811.actual_core_family_off 0 0 1 2 v N Y Z (by decide)
      have h10 : coreWeight 1 v N Y Z 4 2 = 0 :=
        ThirdSourceTensorTopFamilySupport811.actual_core_family_off 1 0 0 2 v N Y Z (by decide)
      have h11 : coreWeight 1 v N Y Z 5 2 = 0 :=
        ThirdSourceTensorTopFamilySupport811.actual_core_family_off 1 0 1 2 v N Y Z (by decide)
      simp [combinedRow,targetRow,ThirdSourceTensorR2C4Actual811.familyColumn,ThirdSourceTensorR2C4Actual811.familySelected1,ThirdSourceTensorR2C4Actual811.familySelected2,ThirdSourceTensorR2C5Actual811.selectedRow,ThirdSourceTensorR2C5Actual811.evenColumn,ThirdSourceTensorR2C5Actual811.oddColumn,b31,b47,b48,h00,h01,h10,h11]
    · have h00 : coreWeight 0 v N Y Z 4 3 = 0 :=
        ThirdSourceTensorTopFamilySupport811.actual_core_family_off 0 0 0 3 v N Y Z (by decide)
      have h01 : coreWeight 0 v N Y Z 5 3 = 0 :=
        ThirdSourceTensorTopFamilySupport811.actual_core_family_off 0 0 1 3 v N Y Z (by decide)
      have h10 : coreWeight 1 v N Y Z 4 3 = 0 :=
        ThirdSourceTensorTopFamilySupport811.actual_core_family_off 1 0 0 3 v N Y Z (by decide)
      have h11 : coreWeight 1 v N Y Z 5 3 = 0 :=
        ThirdSourceTensorTopFamilySupport811.actual_core_family_off 1 0 1 3 v N Y Z (by decide)
      simp [combinedRow,targetRow,ThirdSourceTensorR2C4Actual811.familyColumn,ThirdSourceTensorR2C4Actual811.familySelected1,ThirdSourceTensorR2C4Actual811.familySelected2,ThirdSourceTensorR2C5Actual811.selectedRow,ThirdSourceTensorR2C5Actual811.evenColumn,ThirdSourceTensorR2C5Actual811.oddColumn,b31,b47,b48,h00,h01,h10,h11]
    · simpa [combinedRow,targetRow,ThirdSourceTensorR2C4Actual811.familyColumn,ThirdSourceTensorR2C4Actual811.familySelected1,ThirdSourceTensorR2C4Actual811.familySelected2,ThirdSourceTensorR2C5Actual811.selectedRow,ThirdSourceTensorR2C5Actual811.evenColumn,ThirdSourceTensorR2C5Actual811.oddColumn,h0,h1,b31,b47,b48,E,O] using
        ThirdSourceTensorR2C4Actual811.actual_sixfold_balance 0 v N Y Z hOuter hMoment hY hProjection.frame
    · simpa [combinedRow,targetRow,ThirdSourceTensorR2C4Actual811.familyColumn,ThirdSourceTensorR2C4Actual811.familySelected1,ThirdSourceTensorR2C4Actual811.familySelected2,ThirdSourceTensorR2C5Actual811.selectedRow,ThirdSourceTensorR2C5Actual811.evenColumn,ThirdSourceTensorR2C5Actual811.oddColumn,linear_even_binding,zero_even_binding,b31,b47,b48] using
        ThirdSourceTensorR2C5Actual811.actual_sixfold_balance 0 v N Y Z hOuter hMoment hY hProjection
    · have h00 : coreWeight 0 v N Y Z 4 6 = 0 :=
        ThirdSourceTensorTopFamilySupport811.actual_core_family_off 0 0 0 6 v N Y Z (by decide)
      have h01 : coreWeight 0 v N Y Z 5 6 = 0 :=
        ThirdSourceTensorTopFamilySupport811.actual_core_family_off 0 0 1 6 v N Y Z (by decide)
      have h10 : coreWeight 1 v N Y Z 4 6 = 0 :=
        ThirdSourceTensorTopFamilySupport811.actual_core_family_off 1 0 0 6 v N Y Z (by decide)
      have h11 : coreWeight 1 v N Y Z 5 6 = 0 :=
        ThirdSourceTensorTopFamilySupport811.actual_core_family_off 1 0 1 6 v N Y Z (by decide)
      simp [combinedRow,targetRow,ThirdSourceTensorR2C4Actual811.familyColumn,ThirdSourceTensorR2C4Actual811.familySelected1,ThirdSourceTensorR2C4Actual811.familySelected2,ThirdSourceTensorR2C5Actual811.selectedRow,ThirdSourceTensorR2C5Actual811.evenColumn,ThirdSourceTensorR2C5Actual811.oddColumn,b31,b47,b48,h00,h01,h10,h11]
    · have h00 : coreWeight 0 v N Y Z 4 7 = 0 :=
        ThirdSourceTensorTopFamilySupport811.actual_core_family_off 0 0 0 7 v N Y Z (by decide)
      have h01 : coreWeight 0 v N Y Z 5 7 = 0 :=
        ThirdSourceTensorTopFamilySupport811.actual_core_family_off 0 0 1 7 v N Y Z (by decide)
      have h10 : coreWeight 1 v N Y Z 4 7 = 0 :=
        ThirdSourceTensorTopFamilySupport811.actual_core_family_off 1 0 0 7 v N Y Z (by decide)
      have h11 : coreWeight 1 v N Y Z 5 7 = 0 :=
        ThirdSourceTensorTopFamilySupport811.actual_core_family_off 1 0 1 7 v N Y Z (by decide)
      simp [combinedRow,targetRow,ThirdSourceTensorR2C4Actual811.familyColumn,ThirdSourceTensorR2C4Actual811.familySelected1,ThirdSourceTensorR2C4Actual811.familySelected2,ThirdSourceTensorR2C5Actual811.selectedRow,ThirdSourceTensorR2C5Actual811.evenColumn,ThirdSourceTensorR2C5Actual811.oddColumn,b31,b47,b48,h00,h01,h10,h11]
    · have h00 : coreWeight 0 v N Y Z 4 8 = 0 :=
        ThirdSourceTensorTopFamilySupport811.actual_core_family_off 0 0 0 8 v N Y Z (by decide)
      have h01 : coreWeight 0 v N Y Z 5 8 = 0 :=
        ThirdSourceTensorTopFamilySupport811.actual_core_family_off 0 0 1 8 v N Y Z (by decide)
      have h10 : coreWeight 1 v N Y Z 4 8 = 0 :=
        ThirdSourceTensorTopFamilySupport811.actual_core_family_off 1 0 0 8 v N Y Z (by decide)
      have h11 : coreWeight 1 v N Y Z 5 8 = 0 :=
        ThirdSourceTensorTopFamilySupport811.actual_core_family_off 1 0 1 8 v N Y Z (by decide)
      simp [combinedRow,targetRow,ThirdSourceTensorR2C4Actual811.familyColumn,ThirdSourceTensorR2C4Actual811.familySelected1,ThirdSourceTensorR2C4Actual811.familySelected2,ThirdSourceTensorR2C5Actual811.selectedRow,ThirdSourceTensorR2C5Actual811.evenColumn,ThirdSourceTensorR2C5Actual811.oddColumn,b31,b47,b48,h00,h01,h10,h11]
    · have h00 : coreWeight 0 v N Y Z 4 9 = 0 :=
        ThirdSourceTensorTopFamilySupport811.actual_core_family_off 0 0 0 9 v N Y Z (by decide)
      have h01 : coreWeight 0 v N Y Z 5 9 = 0 :=
        ThirdSourceTensorTopFamilySupport811.actual_core_family_off 0 0 1 9 v N Y Z (by decide)
      have h10 : coreWeight 1 v N Y Z 4 9 = 0 :=
        ThirdSourceTensorTopFamilySupport811.actual_core_family_off 1 0 0 9 v N Y Z (by decide)
      have h11 : coreWeight 1 v N Y Z 5 9 = 0 :=
        ThirdSourceTensorTopFamilySupport811.actual_core_family_off 1 0 1 9 v N Y Z (by decide)
      simp [combinedRow,targetRow,ThirdSourceTensorR2C4Actual811.familyColumn,ThirdSourceTensorR2C4Actual811.familySelected1,ThirdSourceTensorR2C4Actual811.familySelected2,ThirdSourceTensorR2C5Actual811.selectedRow,ThirdSourceTensorR2C5Actual811.evenColumn,ThirdSourceTensorR2C5Actual811.oddColumn,b31,b47,b48,h00,h01,h10,h11]
    · have h00 : coreWeight 0 v N Y Z 4 10 = 0 :=
        ThirdSourceTensorTopFamilySupport811.actual_core_family_off 0 0 0 10 v N Y Z (by decide)
      have h01 : coreWeight 0 v N Y Z 5 10 = 0 :=
        ThirdSourceTensorTopFamilySupport811.actual_core_family_off 0 0 1 10 v N Y Z (by decide)
      have h10 : coreWeight 1 v N Y Z 4 10 = 0 :=
        ThirdSourceTensorTopFamilySupport811.actual_core_family_off 1 0 0 10 v N Y Z (by decide)
      have h11 : coreWeight 1 v N Y Z 5 10 = 0 :=
        ThirdSourceTensorTopFamilySupport811.actual_core_family_off 1 0 1 10 v N Y Z (by decide)
      simp [combinedRow,targetRow,ThirdSourceTensorR2C4Actual811.familyColumn,ThirdSourceTensorR2C4Actual811.familySelected1,ThirdSourceTensorR2C4Actual811.familySelected2,ThirdSourceTensorR2C5Actual811.selectedRow,ThirdSourceTensorR2C5Actual811.evenColumn,ThirdSourceTensorR2C5Actual811.oddColumn,b31,b47,b48,h00,h01,h10,h11]
    · have h00 : coreWeight 0 v N Y Z 4 11 = 0 :=
        ThirdSourceTensorTopFamilySupport811.actual_core_family_off 0 0 0 11 v N Y Z (by decide)
      have h01 : coreWeight 0 v N Y Z 5 11 = 0 :=
        ThirdSourceTensorTopFamilySupport811.actual_core_family_off 0 0 1 11 v N Y Z (by decide)
      have h10 : coreWeight 1 v N Y Z 4 11 = 0 :=
        ThirdSourceTensorTopFamilySupport811.actual_core_family_off 1 0 0 11 v N Y Z (by decide)
      have h11 : coreWeight 1 v N Y Z 5 11 = 0 :=
        ThirdSourceTensorTopFamilySupport811.actual_core_family_off 1 0 1 11 v N Y Z (by decide)
      simp [combinedRow,targetRow,ThirdSourceTensorR2C4Actual811.familyColumn,ThirdSourceTensorR2C4Actual811.familySelected1,ThirdSourceTensorR2C4Actual811.familySelected2,ThirdSourceTensorR2C5Actual811.selectedRow,ThirdSourceTensorR2C5Actual811.evenColumn,ThirdSourceTensorR2C5Actual811.oddColumn,b31,b47,b48,h00,h01,h10,h11]
    · have h00 : coreWeight 0 v N Y Z 4 12 = 0 :=
        ThirdSourceTensorTopFamilySupport811.actual_core_family_off 0 0 0 12 v N Y Z (by decide)
      have h01 : coreWeight 0 v N Y Z 5 12 = 0 :=
        ThirdSourceTensorTopFamilySupport811.actual_core_family_off 0 0 1 12 v N Y Z (by decide)
      have h10 : coreWeight 1 v N Y Z 4 12 = 0 :=
        ThirdSourceTensorTopFamilySupport811.actual_core_family_off 1 0 0 12 v N Y Z (by decide)
      have h11 : coreWeight 1 v N Y Z 5 12 = 0 :=
        ThirdSourceTensorTopFamilySupport811.actual_core_family_off 1 0 1 12 v N Y Z (by decide)
      simp [combinedRow,targetRow,ThirdSourceTensorR2C4Actual811.familyColumn,ThirdSourceTensorR2C4Actual811.familySelected1,ThirdSourceTensorR2C4Actual811.familySelected2,ThirdSourceTensorR2C5Actual811.selectedRow,ThirdSourceTensorR2C5Actual811.evenColumn,ThirdSourceTensorR2C5Actual811.oddColumn,b31,b47,b48,h00,h01,h10,h11]
    · have h00 : coreWeight 0 v N Y Z 4 13 = 0 :=
        ThirdSourceTensorTopFamilySupport811.actual_core_family_off 0 0 0 13 v N Y Z (by decide)
      have h01 : coreWeight 0 v N Y Z 5 13 = 0 :=
        ThirdSourceTensorTopFamilySupport811.actual_core_family_off 0 0 1 13 v N Y Z (by decide)
      have h10 : coreWeight 1 v N Y Z 4 13 = 0 :=
        ThirdSourceTensorTopFamilySupport811.actual_core_family_off 1 0 0 13 v N Y Z (by decide)
      have h11 : coreWeight 1 v N Y Z 5 13 = 0 :=
        ThirdSourceTensorTopFamilySupport811.actual_core_family_off 1 0 1 13 v N Y Z (by decide)
      simp [combinedRow,targetRow,ThirdSourceTensorR2C4Actual811.familyColumn,ThirdSourceTensorR2C4Actual811.familySelected1,ThirdSourceTensorR2C4Actual811.familySelected2,ThirdSourceTensorR2C5Actual811.selectedRow,ThirdSourceTensorR2C5Actual811.evenColumn,ThirdSourceTensorR2C5Actual811.oddColumn,b31,b47,b48,h00,h01,h10,h11]
    · have h00 : coreWeight 0 v N Y Z 4 14 = 0 :=
        ThirdSourceTensorTopFamilySupport811.actual_core_family_off 0 0 0 14 v N Y Z (by decide)
      have h01 : coreWeight 0 v N Y Z 5 14 = 0 :=
        ThirdSourceTensorTopFamilySupport811.actual_core_family_off 0 0 1 14 v N Y Z (by decide)
      have h10 : coreWeight 1 v N Y Z 4 14 = 0 :=
        ThirdSourceTensorTopFamilySupport811.actual_core_family_off 1 0 0 14 v N Y Z (by decide)
      have h11 : coreWeight 1 v N Y Z 5 14 = 0 :=
        ThirdSourceTensorTopFamilySupport811.actual_core_family_off 1 0 1 14 v N Y Z (by decide)
      simp [combinedRow,targetRow,ThirdSourceTensorR2C4Actual811.familyColumn,ThirdSourceTensorR2C4Actual811.familySelected1,ThirdSourceTensorR2C4Actual811.familySelected2,ThirdSourceTensorR2C5Actual811.selectedRow,ThirdSourceTensorR2C5Actual811.evenColumn,ThirdSourceTensorR2C5Actual811.oddColumn,b31,b47,b48,h00,h01,h10,h11]
    · have h00 : coreWeight 0 v N Y Z 4 15 = 0 :=
        ThirdSourceTensorTopFamilySupport811.actual_core_family_off 0 0 0 15 v N Y Z (by decide)
      have h01 : coreWeight 0 v N Y Z 5 15 = 0 :=
        ThirdSourceTensorTopFamilySupport811.actual_core_family_off 0 0 1 15 v N Y Z (by decide)
      have h10 : coreWeight 1 v N Y Z 4 15 = 0 :=
        ThirdSourceTensorTopFamilySupport811.actual_core_family_off 1 0 0 15 v N Y Z (by decide)
      have h11 : coreWeight 1 v N Y Z 5 15 = 0 :=
        ThirdSourceTensorTopFamilySupport811.actual_core_family_off 1 0 1 15 v N Y Z (by decide)
      simp [combinedRow,targetRow,ThirdSourceTensorR2C4Actual811.familyColumn,ThirdSourceTensorR2C4Actual811.familySelected1,ThirdSourceTensorR2C4Actual811.familySelected2,ThirdSourceTensorR2C5Actual811.selectedRow,ThirdSourceTensorR2C5Actual811.evenColumn,ThirdSourceTensorR2C5Actual811.oddColumn,b31,b47,b48,h00,h01,h10,h11]
    · have h00 : coreWeight 0 v N Y Z 4 16 = 0 :=
        ThirdSourceTensorTopFamilySupport811.actual_core_family_off 0 0 0 16 v N Y Z (by decide)
      have h01 : coreWeight 0 v N Y Z 5 16 = 0 :=
        ThirdSourceTensorTopFamilySupport811.actual_core_family_off 0 0 1 16 v N Y Z (by decide)
      have h10 : coreWeight 1 v N Y Z 4 16 = 0 :=
        ThirdSourceTensorTopFamilySupport811.actual_core_family_off 1 0 0 16 v N Y Z (by decide)
      have h11 : coreWeight 1 v N Y Z 5 16 = 0 :=
        ThirdSourceTensorTopFamilySupport811.actual_core_family_off 1 0 1 16 v N Y Z (by decide)
      simp [combinedRow,targetRow,ThirdSourceTensorR2C4Actual811.familyColumn,ThirdSourceTensorR2C4Actual811.familySelected1,ThirdSourceTensorR2C4Actual811.familySelected2,ThirdSourceTensorR2C5Actual811.selectedRow,ThirdSourceTensorR2C5Actual811.evenColumn,ThirdSourceTensorR2C5Actual811.oddColumn,b31,b47,b48,h00,h01,h10,h11]
    · have h00 : coreWeight 0 v N Y Z 4 17 = 0 :=
        ThirdSourceTensorTopFamilySupport811.actual_core_family_off 0 0 0 17 v N Y Z (by decide)
      have h01 : coreWeight 0 v N Y Z 5 17 = 0 :=
        ThirdSourceTensorTopFamilySupport811.actual_core_family_off 0 0 1 17 v N Y Z (by decide)
      have h10 : coreWeight 1 v N Y Z 4 17 = 0 :=
        ThirdSourceTensorTopFamilySupport811.actual_core_family_off 1 0 0 17 v N Y Z (by decide)
      have h11 : coreWeight 1 v N Y Z 5 17 = 0 :=
        ThirdSourceTensorTopFamilySupport811.actual_core_family_off 1 0 1 17 v N Y Z (by decide)
      simp [combinedRow,targetRow,ThirdSourceTensorR2C4Actual811.familyColumn,ThirdSourceTensorR2C4Actual811.familySelected1,ThirdSourceTensorR2C4Actual811.familySelected2,ThirdSourceTensorR2C5Actual811.selectedRow,ThirdSourceTensorR2C5Actual811.evenColumn,ThirdSourceTensorR2C5Actual811.oddColumn,b31,b47,b48,h00,h01,h10,h11]
    · have h00 : coreWeight 0 v N Y Z 4 18 = 0 :=
        ThirdSourceTensorTopFamilySupport811.actual_core_family_off 0 0 0 18 v N Y Z (by decide)
      have h01 : coreWeight 0 v N Y Z 5 18 = 0 :=
        ThirdSourceTensorTopFamilySupport811.actual_core_family_off 0 0 1 18 v N Y Z (by decide)
      have h10 : coreWeight 1 v N Y Z 4 18 = 0 :=
        ThirdSourceTensorTopFamilySupport811.actual_core_family_off 1 0 0 18 v N Y Z (by decide)
      have h11 : coreWeight 1 v N Y Z 5 18 = 0 :=
        ThirdSourceTensorTopFamilySupport811.actual_core_family_off 1 0 1 18 v N Y Z (by decide)
      simp [combinedRow,targetRow,ThirdSourceTensorR2C4Actual811.familyColumn,ThirdSourceTensorR2C4Actual811.familySelected1,ThirdSourceTensorR2C4Actual811.familySelected2,ThirdSourceTensorR2C5Actual811.selectedRow,ThirdSourceTensorR2C5Actual811.evenColumn,ThirdSourceTensorR2C5Actual811.oddColumn,b31,b47,b48,h00,h01,h10,h11]
    · have h00 : coreWeight 0 v N Y Z 4 19 = 0 :=
        ThirdSourceTensorTopFamilySupport811.actual_core_family_off 0 0 0 19 v N Y Z (by decide)
      have h01 : coreWeight 0 v N Y Z 5 19 = 0 :=
        ThirdSourceTensorTopFamilySupport811.actual_core_family_off 0 0 1 19 v N Y Z (by decide)
      have h10 : coreWeight 1 v N Y Z 4 19 = 0 :=
        ThirdSourceTensorTopFamilySupport811.actual_core_family_off 1 0 0 19 v N Y Z (by decide)
      have h11 : coreWeight 1 v N Y Z 5 19 = 0 :=
        ThirdSourceTensorTopFamilySupport811.actual_core_family_off 1 0 1 19 v N Y Z (by decide)
      simp [combinedRow,targetRow,ThirdSourceTensorR2C4Actual811.familyColumn,ThirdSourceTensorR2C4Actual811.familySelected1,ThirdSourceTensorR2C4Actual811.familySelected2,ThirdSourceTensorR2C5Actual811.selectedRow,ThirdSourceTensorR2C5Actual811.evenColumn,ThirdSourceTensorR2C5Actual811.oddColumn,b31,b47,b48,h00,h01,h10,h11]
    · have h00 : coreWeight 0 v N Y Z 4 20 = 0 :=
        ThirdSourceTensorTopFamilySupport811.actual_core_family_off 0 0 0 20 v N Y Z (by decide)
      have h01 : coreWeight 0 v N Y Z 5 20 = 0 :=
        ThirdSourceTensorTopFamilySupport811.actual_core_family_off 0 0 1 20 v N Y Z (by decide)
      have h10 : coreWeight 1 v N Y Z 4 20 = 0 :=
        ThirdSourceTensorTopFamilySupport811.actual_core_family_off 1 0 0 20 v N Y Z (by decide)
      have h11 : coreWeight 1 v N Y Z 5 20 = 0 :=
        ThirdSourceTensorTopFamilySupport811.actual_core_family_off 1 0 1 20 v N Y Z (by decide)
      simp [combinedRow,targetRow,ThirdSourceTensorR2C4Actual811.familyColumn,ThirdSourceTensorR2C4Actual811.familySelected1,ThirdSourceTensorR2C4Actual811.familySelected2,ThirdSourceTensorR2C5Actual811.selectedRow,ThirdSourceTensorR2C5Actual811.evenColumn,ThirdSourceTensorR2C5Actual811.oddColumn,b31,b47,b48,h00,h01,h10,h11]
    · have h00 : coreWeight 0 v N Y Z 4 21 = 0 :=
        ThirdSourceTensorTopFamilySupport811.actual_core_family_off 0 0 0 21 v N Y Z (by decide)
      have h01 : coreWeight 0 v N Y Z 5 21 = 0 :=
        ThirdSourceTensorTopFamilySupport811.actual_core_family_off 0 0 1 21 v N Y Z (by decide)
      have h10 : coreWeight 1 v N Y Z 4 21 = 0 :=
        ThirdSourceTensorTopFamilySupport811.actual_core_family_off 1 0 0 21 v N Y Z (by decide)
      have h11 : coreWeight 1 v N Y Z 5 21 = 0 :=
        ThirdSourceTensorTopFamilySupport811.actual_core_family_off 1 0 1 21 v N Y Z (by decide)
      simp [combinedRow,targetRow,ThirdSourceTensorR2C4Actual811.familyColumn,ThirdSourceTensorR2C4Actual811.familySelected1,ThirdSourceTensorR2C4Actual811.familySelected2,ThirdSourceTensorR2C5Actual811.selectedRow,ThirdSourceTensorR2C5Actual811.evenColumn,ThirdSourceTensorR2C5Actual811.oddColumn,b31,b47,b48,h00,h01,h10,h11]
  · have h0 : coreWeight 0 v N Y Z 7 6 = 0 := coreWeight_lower_leaf_zero 0 v N Y Z 7 6 (by decide) (by decide)
    have h1 : coreWeight 1 v N Y Z 7 6 = 0 := coreWeight_lower_leaf_zero 1 v N Y Z 7 6 (by decide) (by decide)
    have b31 : coreSelected v N Y 32 = fun s => if s=6 then ThirdSourceMoments811.literalShape v N Y 2 else 0 := by rfl
    have b47 : coreSelected v N Y 49 = fun s => if s=6 then ThirdSourceMoments811.literalShape v N Y 3 else 0 := by rfl
    have b48 : coreSelected v N Y 50 = fun s => if s=7 then ThirdSourceMoments811.literalShape v N Y 3 else 0 := by rfl
    funext s
    fin_cases s
    · have h00 : coreWeight 0 v N Y Z 6 0 = 0 :=
        ThirdSourceTensorTopFamilySupport811.actual_core_family_off 0 1 0 0 v N Y Z (by decide)
      have h01 : coreWeight 0 v N Y Z 7 0 = 0 :=
        ThirdSourceTensorTopFamilySupport811.actual_core_family_off 0 1 1 0 v N Y Z (by decide)
      have h10 : coreWeight 1 v N Y Z 6 0 = 0 :=
        ThirdSourceTensorTopFamilySupport811.actual_core_family_off 1 1 0 0 v N Y Z (by decide)
      have h11 : coreWeight 1 v N Y Z 7 0 = 0 :=
        ThirdSourceTensorTopFamilySupport811.actual_core_family_off 1 1 1 0 v N Y Z (by decide)
      simp [combinedRow,targetRow,ThirdSourceTensorR2C4Actual811.familyColumn,ThirdSourceTensorR2C4Actual811.familySelected1,ThirdSourceTensorR2C4Actual811.familySelected2,ThirdSourceTensorR2C5Actual811.selectedRow,ThirdSourceTensorR2C5Actual811.evenColumn,ThirdSourceTensorR2C5Actual811.oddColumn,b31,b47,b48,h00,h01,h10,h11]
    · have h00 : coreWeight 0 v N Y Z 6 1 = 0 :=
        ThirdSourceTensorTopFamilySupport811.actual_core_family_off 0 1 0 1 v N Y Z (by decide)
      have h01 : coreWeight 0 v N Y Z 7 1 = 0 :=
        ThirdSourceTensorTopFamilySupport811.actual_core_family_off 0 1 1 1 v N Y Z (by decide)
      have h10 : coreWeight 1 v N Y Z 6 1 = 0 :=
        ThirdSourceTensorTopFamilySupport811.actual_core_family_off 1 1 0 1 v N Y Z (by decide)
      have h11 : coreWeight 1 v N Y Z 7 1 = 0 :=
        ThirdSourceTensorTopFamilySupport811.actual_core_family_off 1 1 1 1 v N Y Z (by decide)
      simp [combinedRow,targetRow,ThirdSourceTensorR2C4Actual811.familyColumn,ThirdSourceTensorR2C4Actual811.familySelected1,ThirdSourceTensorR2C4Actual811.familySelected2,ThirdSourceTensorR2C5Actual811.selectedRow,ThirdSourceTensorR2C5Actual811.evenColumn,ThirdSourceTensorR2C5Actual811.oddColumn,b31,b47,b48,h00,h01,h10,h11]
    · have h00 : coreWeight 0 v N Y Z 6 2 = 0 :=
        ThirdSourceTensorTopFamilySupport811.actual_core_family_off 0 1 0 2 v N Y Z (by decide)
      have h01 : coreWeight 0 v N Y Z 7 2 = 0 :=
        ThirdSourceTensorTopFamilySupport811.actual_core_family_off 0 1 1 2 v N Y Z (by decide)
      have h10 : coreWeight 1 v N Y Z 6 2 = 0 :=
        ThirdSourceTensorTopFamilySupport811.actual_core_family_off 1 1 0 2 v N Y Z (by decide)
      have h11 : coreWeight 1 v N Y Z 7 2 = 0 :=
        ThirdSourceTensorTopFamilySupport811.actual_core_family_off 1 1 1 2 v N Y Z (by decide)
      simp [combinedRow,targetRow,ThirdSourceTensorR2C4Actual811.familyColumn,ThirdSourceTensorR2C4Actual811.familySelected1,ThirdSourceTensorR2C4Actual811.familySelected2,ThirdSourceTensorR2C5Actual811.selectedRow,ThirdSourceTensorR2C5Actual811.evenColumn,ThirdSourceTensorR2C5Actual811.oddColumn,b31,b47,b48,h00,h01,h10,h11]
    · have h00 : coreWeight 0 v N Y Z 6 3 = 0 :=
        ThirdSourceTensorTopFamilySupport811.actual_core_family_off 0 1 0 3 v N Y Z (by decide)
      have h01 : coreWeight 0 v N Y Z 7 3 = 0 :=
        ThirdSourceTensorTopFamilySupport811.actual_core_family_off 0 1 1 3 v N Y Z (by decide)
      have h10 : coreWeight 1 v N Y Z 6 3 = 0 :=
        ThirdSourceTensorTopFamilySupport811.actual_core_family_off 1 1 0 3 v N Y Z (by decide)
      have h11 : coreWeight 1 v N Y Z 7 3 = 0 :=
        ThirdSourceTensorTopFamilySupport811.actual_core_family_off 1 1 1 3 v N Y Z (by decide)
      simp [combinedRow,targetRow,ThirdSourceTensorR2C4Actual811.familyColumn,ThirdSourceTensorR2C4Actual811.familySelected1,ThirdSourceTensorR2C4Actual811.familySelected2,ThirdSourceTensorR2C5Actual811.selectedRow,ThirdSourceTensorR2C5Actual811.evenColumn,ThirdSourceTensorR2C5Actual811.oddColumn,b31,b47,b48,h00,h01,h10,h11]
    · have h00 : coreWeight 0 v N Y Z 6 4 = 0 :=
        ThirdSourceTensorTopFamilySupport811.actual_core_family_off 0 1 0 4 v N Y Z (by decide)
      have h01 : coreWeight 0 v N Y Z 7 4 = 0 :=
        ThirdSourceTensorTopFamilySupport811.actual_core_family_off 0 1 1 4 v N Y Z (by decide)
      have h10 : coreWeight 1 v N Y Z 6 4 = 0 :=
        ThirdSourceTensorTopFamilySupport811.actual_core_family_off 1 1 0 4 v N Y Z (by decide)
      have h11 : coreWeight 1 v N Y Z 7 4 = 0 :=
        ThirdSourceTensorTopFamilySupport811.actual_core_family_off 1 1 1 4 v N Y Z (by decide)
      simp [combinedRow,targetRow,ThirdSourceTensorR2C4Actual811.familyColumn,ThirdSourceTensorR2C4Actual811.familySelected1,ThirdSourceTensorR2C4Actual811.familySelected2,ThirdSourceTensorR2C5Actual811.selectedRow,ThirdSourceTensorR2C5Actual811.evenColumn,ThirdSourceTensorR2C5Actual811.oddColumn,b31,b47,b48,h00,h01,h10,h11]
    · have h00 : coreWeight 0 v N Y Z 6 5 = 0 :=
        ThirdSourceTensorTopFamilySupport811.actual_core_family_off 0 1 0 5 v N Y Z (by decide)
      have h01 : coreWeight 0 v N Y Z 7 5 = 0 :=
        ThirdSourceTensorTopFamilySupport811.actual_core_family_off 0 1 1 5 v N Y Z (by decide)
      have h10 : coreWeight 1 v N Y Z 6 5 = 0 :=
        ThirdSourceTensorTopFamilySupport811.actual_core_family_off 1 1 0 5 v N Y Z (by decide)
      have h11 : coreWeight 1 v N Y Z 7 5 = 0 :=
        ThirdSourceTensorTopFamilySupport811.actual_core_family_off 1 1 1 5 v N Y Z (by decide)
      simp [combinedRow,targetRow,ThirdSourceTensorR2C4Actual811.familyColumn,ThirdSourceTensorR2C4Actual811.familySelected1,ThirdSourceTensorR2C4Actual811.familySelected2,ThirdSourceTensorR2C5Actual811.selectedRow,ThirdSourceTensorR2C5Actual811.evenColumn,ThirdSourceTensorR2C5Actual811.oddColumn,b31,b47,b48,h00,h01,h10,h11]
    · simpa [combinedRow,targetRow,ThirdSourceTensorR2C4Actual811.familyColumn,ThirdSourceTensorR2C4Actual811.familySelected1,ThirdSourceTensorR2C4Actual811.familySelected2,ThirdSourceTensorR2C5Actual811.selectedRow,ThirdSourceTensorR2C5Actual811.evenColumn,ThirdSourceTensorR2C5Actual811.oddColumn,h0,h1,b31,b47,b48,E,O] using
        ThirdSourceTensorR2C4Actual811.actual_sixfold_balance 1 v N Y Z hOuter hMoment hY hProjection.frame
    · simpa [combinedRow,targetRow,ThirdSourceTensorR2C4Actual811.familyColumn,ThirdSourceTensorR2C4Actual811.familySelected1,ThirdSourceTensorR2C4Actual811.familySelected2,ThirdSourceTensorR2C5Actual811.selectedRow,ThirdSourceTensorR2C5Actual811.evenColumn,ThirdSourceTensorR2C5Actual811.oddColumn,linear_even_binding,zero_even_binding,b31,b47,b48] using
        ThirdSourceTensorR2C5Actual811.actual_sixfold_balance 1 v N Y Z hOuter hMoment hY hProjection
    · have h00 : coreWeight 0 v N Y Z 6 8 = 0 :=
        ThirdSourceTensorTopFamilySupport811.actual_core_family_off 0 1 0 8 v N Y Z (by decide)
      have h01 : coreWeight 0 v N Y Z 7 8 = 0 :=
        ThirdSourceTensorTopFamilySupport811.actual_core_family_off 0 1 1 8 v N Y Z (by decide)
      have h10 : coreWeight 1 v N Y Z 6 8 = 0 :=
        ThirdSourceTensorTopFamilySupport811.actual_core_family_off 1 1 0 8 v N Y Z (by decide)
      have h11 : coreWeight 1 v N Y Z 7 8 = 0 :=
        ThirdSourceTensorTopFamilySupport811.actual_core_family_off 1 1 1 8 v N Y Z (by decide)
      simp [combinedRow,targetRow,ThirdSourceTensorR2C4Actual811.familyColumn,ThirdSourceTensorR2C4Actual811.familySelected1,ThirdSourceTensorR2C4Actual811.familySelected2,ThirdSourceTensorR2C5Actual811.selectedRow,ThirdSourceTensorR2C5Actual811.evenColumn,ThirdSourceTensorR2C5Actual811.oddColumn,b31,b47,b48,h00,h01,h10,h11]
    · have h00 : coreWeight 0 v N Y Z 6 9 = 0 :=
        ThirdSourceTensorTopFamilySupport811.actual_core_family_off 0 1 0 9 v N Y Z (by decide)
      have h01 : coreWeight 0 v N Y Z 7 9 = 0 :=
        ThirdSourceTensorTopFamilySupport811.actual_core_family_off 0 1 1 9 v N Y Z (by decide)
      have h10 : coreWeight 1 v N Y Z 6 9 = 0 :=
        ThirdSourceTensorTopFamilySupport811.actual_core_family_off 1 1 0 9 v N Y Z (by decide)
      have h11 : coreWeight 1 v N Y Z 7 9 = 0 :=
        ThirdSourceTensorTopFamilySupport811.actual_core_family_off 1 1 1 9 v N Y Z (by decide)
      simp [combinedRow,targetRow,ThirdSourceTensorR2C4Actual811.familyColumn,ThirdSourceTensorR2C4Actual811.familySelected1,ThirdSourceTensorR2C4Actual811.familySelected2,ThirdSourceTensorR2C5Actual811.selectedRow,ThirdSourceTensorR2C5Actual811.evenColumn,ThirdSourceTensorR2C5Actual811.oddColumn,b31,b47,b48,h00,h01,h10,h11]
    · have h00 : coreWeight 0 v N Y Z 6 10 = 0 :=
        ThirdSourceTensorTopFamilySupport811.actual_core_family_off 0 1 0 10 v N Y Z (by decide)
      have h01 : coreWeight 0 v N Y Z 7 10 = 0 :=
        ThirdSourceTensorTopFamilySupport811.actual_core_family_off 0 1 1 10 v N Y Z (by decide)
      have h10 : coreWeight 1 v N Y Z 6 10 = 0 :=
        ThirdSourceTensorTopFamilySupport811.actual_core_family_off 1 1 0 10 v N Y Z (by decide)
      have h11 : coreWeight 1 v N Y Z 7 10 = 0 :=
        ThirdSourceTensorTopFamilySupport811.actual_core_family_off 1 1 1 10 v N Y Z (by decide)
      simp [combinedRow,targetRow,ThirdSourceTensorR2C4Actual811.familyColumn,ThirdSourceTensorR2C4Actual811.familySelected1,ThirdSourceTensorR2C4Actual811.familySelected2,ThirdSourceTensorR2C5Actual811.selectedRow,ThirdSourceTensorR2C5Actual811.evenColumn,ThirdSourceTensorR2C5Actual811.oddColumn,b31,b47,b48,h00,h01,h10,h11]
    · have h00 : coreWeight 0 v N Y Z 6 11 = 0 :=
        ThirdSourceTensorTopFamilySupport811.actual_core_family_off 0 1 0 11 v N Y Z (by decide)
      have h01 : coreWeight 0 v N Y Z 7 11 = 0 :=
        ThirdSourceTensorTopFamilySupport811.actual_core_family_off 0 1 1 11 v N Y Z (by decide)
      have h10 : coreWeight 1 v N Y Z 6 11 = 0 :=
        ThirdSourceTensorTopFamilySupport811.actual_core_family_off 1 1 0 11 v N Y Z (by decide)
      have h11 : coreWeight 1 v N Y Z 7 11 = 0 :=
        ThirdSourceTensorTopFamilySupport811.actual_core_family_off 1 1 1 11 v N Y Z (by decide)
      simp [combinedRow,targetRow,ThirdSourceTensorR2C4Actual811.familyColumn,ThirdSourceTensorR2C4Actual811.familySelected1,ThirdSourceTensorR2C4Actual811.familySelected2,ThirdSourceTensorR2C5Actual811.selectedRow,ThirdSourceTensorR2C5Actual811.evenColumn,ThirdSourceTensorR2C5Actual811.oddColumn,b31,b47,b48,h00,h01,h10,h11]
    · have h00 : coreWeight 0 v N Y Z 6 12 = 0 :=
        ThirdSourceTensorTopFamilySupport811.actual_core_family_off 0 1 0 12 v N Y Z (by decide)
      have h01 : coreWeight 0 v N Y Z 7 12 = 0 :=
        ThirdSourceTensorTopFamilySupport811.actual_core_family_off 0 1 1 12 v N Y Z (by decide)
      have h10 : coreWeight 1 v N Y Z 6 12 = 0 :=
        ThirdSourceTensorTopFamilySupport811.actual_core_family_off 1 1 0 12 v N Y Z (by decide)
      have h11 : coreWeight 1 v N Y Z 7 12 = 0 :=
        ThirdSourceTensorTopFamilySupport811.actual_core_family_off 1 1 1 12 v N Y Z (by decide)
      simp [combinedRow,targetRow,ThirdSourceTensorR2C4Actual811.familyColumn,ThirdSourceTensorR2C4Actual811.familySelected1,ThirdSourceTensorR2C4Actual811.familySelected2,ThirdSourceTensorR2C5Actual811.selectedRow,ThirdSourceTensorR2C5Actual811.evenColumn,ThirdSourceTensorR2C5Actual811.oddColumn,b31,b47,b48,h00,h01,h10,h11]
    · have h00 : coreWeight 0 v N Y Z 6 13 = 0 :=
        ThirdSourceTensorTopFamilySupport811.actual_core_family_off 0 1 0 13 v N Y Z (by decide)
      have h01 : coreWeight 0 v N Y Z 7 13 = 0 :=
        ThirdSourceTensorTopFamilySupport811.actual_core_family_off 0 1 1 13 v N Y Z (by decide)
      have h10 : coreWeight 1 v N Y Z 6 13 = 0 :=
        ThirdSourceTensorTopFamilySupport811.actual_core_family_off 1 1 0 13 v N Y Z (by decide)
      have h11 : coreWeight 1 v N Y Z 7 13 = 0 :=
        ThirdSourceTensorTopFamilySupport811.actual_core_family_off 1 1 1 13 v N Y Z (by decide)
      simp [combinedRow,targetRow,ThirdSourceTensorR2C4Actual811.familyColumn,ThirdSourceTensorR2C4Actual811.familySelected1,ThirdSourceTensorR2C4Actual811.familySelected2,ThirdSourceTensorR2C5Actual811.selectedRow,ThirdSourceTensorR2C5Actual811.evenColumn,ThirdSourceTensorR2C5Actual811.oddColumn,b31,b47,b48,h00,h01,h10,h11]
    · have h00 : coreWeight 0 v N Y Z 6 14 = 0 :=
        ThirdSourceTensorTopFamilySupport811.actual_core_family_off 0 1 0 14 v N Y Z (by decide)
      have h01 : coreWeight 0 v N Y Z 7 14 = 0 :=
        ThirdSourceTensorTopFamilySupport811.actual_core_family_off 0 1 1 14 v N Y Z (by decide)
      have h10 : coreWeight 1 v N Y Z 6 14 = 0 :=
        ThirdSourceTensorTopFamilySupport811.actual_core_family_off 1 1 0 14 v N Y Z (by decide)
      have h11 : coreWeight 1 v N Y Z 7 14 = 0 :=
        ThirdSourceTensorTopFamilySupport811.actual_core_family_off 1 1 1 14 v N Y Z (by decide)
      simp [combinedRow,targetRow,ThirdSourceTensorR2C4Actual811.familyColumn,ThirdSourceTensorR2C4Actual811.familySelected1,ThirdSourceTensorR2C4Actual811.familySelected2,ThirdSourceTensorR2C5Actual811.selectedRow,ThirdSourceTensorR2C5Actual811.evenColumn,ThirdSourceTensorR2C5Actual811.oddColumn,b31,b47,b48,h00,h01,h10,h11]
    · have h00 : coreWeight 0 v N Y Z 6 15 = 0 :=
        ThirdSourceTensorTopFamilySupport811.actual_core_family_off 0 1 0 15 v N Y Z (by decide)
      have h01 : coreWeight 0 v N Y Z 7 15 = 0 :=
        ThirdSourceTensorTopFamilySupport811.actual_core_family_off 0 1 1 15 v N Y Z (by decide)
      have h10 : coreWeight 1 v N Y Z 6 15 = 0 :=
        ThirdSourceTensorTopFamilySupport811.actual_core_family_off 1 1 0 15 v N Y Z (by decide)
      have h11 : coreWeight 1 v N Y Z 7 15 = 0 :=
        ThirdSourceTensorTopFamilySupport811.actual_core_family_off 1 1 1 15 v N Y Z (by decide)
      simp [combinedRow,targetRow,ThirdSourceTensorR2C4Actual811.familyColumn,ThirdSourceTensorR2C4Actual811.familySelected1,ThirdSourceTensorR2C4Actual811.familySelected2,ThirdSourceTensorR2C5Actual811.selectedRow,ThirdSourceTensorR2C5Actual811.evenColumn,ThirdSourceTensorR2C5Actual811.oddColumn,b31,b47,b48,h00,h01,h10,h11]
    · have h00 : coreWeight 0 v N Y Z 6 16 = 0 :=
        ThirdSourceTensorTopFamilySupport811.actual_core_family_off 0 1 0 16 v N Y Z (by decide)
      have h01 : coreWeight 0 v N Y Z 7 16 = 0 :=
        ThirdSourceTensorTopFamilySupport811.actual_core_family_off 0 1 1 16 v N Y Z (by decide)
      have h10 : coreWeight 1 v N Y Z 6 16 = 0 :=
        ThirdSourceTensorTopFamilySupport811.actual_core_family_off 1 1 0 16 v N Y Z (by decide)
      have h11 : coreWeight 1 v N Y Z 7 16 = 0 :=
        ThirdSourceTensorTopFamilySupport811.actual_core_family_off 1 1 1 16 v N Y Z (by decide)
      simp [combinedRow,targetRow,ThirdSourceTensorR2C4Actual811.familyColumn,ThirdSourceTensorR2C4Actual811.familySelected1,ThirdSourceTensorR2C4Actual811.familySelected2,ThirdSourceTensorR2C5Actual811.selectedRow,ThirdSourceTensorR2C5Actual811.evenColumn,ThirdSourceTensorR2C5Actual811.oddColumn,b31,b47,b48,h00,h01,h10,h11]
    · have h00 : coreWeight 0 v N Y Z 6 17 = 0 :=
        ThirdSourceTensorTopFamilySupport811.actual_core_family_off 0 1 0 17 v N Y Z (by decide)
      have h01 : coreWeight 0 v N Y Z 7 17 = 0 :=
        ThirdSourceTensorTopFamilySupport811.actual_core_family_off 0 1 1 17 v N Y Z (by decide)
      have h10 : coreWeight 1 v N Y Z 6 17 = 0 :=
        ThirdSourceTensorTopFamilySupport811.actual_core_family_off 1 1 0 17 v N Y Z (by decide)
      have h11 : coreWeight 1 v N Y Z 7 17 = 0 :=
        ThirdSourceTensorTopFamilySupport811.actual_core_family_off 1 1 1 17 v N Y Z (by decide)
      simp [combinedRow,targetRow,ThirdSourceTensorR2C4Actual811.familyColumn,ThirdSourceTensorR2C4Actual811.familySelected1,ThirdSourceTensorR2C4Actual811.familySelected2,ThirdSourceTensorR2C5Actual811.selectedRow,ThirdSourceTensorR2C5Actual811.evenColumn,ThirdSourceTensorR2C5Actual811.oddColumn,b31,b47,b48,h00,h01,h10,h11]
    · have h00 : coreWeight 0 v N Y Z 6 18 = 0 :=
        ThirdSourceTensorTopFamilySupport811.actual_core_family_off 0 1 0 18 v N Y Z (by decide)
      have h01 : coreWeight 0 v N Y Z 7 18 = 0 :=
        ThirdSourceTensorTopFamilySupport811.actual_core_family_off 0 1 1 18 v N Y Z (by decide)
      have h10 : coreWeight 1 v N Y Z 6 18 = 0 :=
        ThirdSourceTensorTopFamilySupport811.actual_core_family_off 1 1 0 18 v N Y Z (by decide)
      have h11 : coreWeight 1 v N Y Z 7 18 = 0 :=
        ThirdSourceTensorTopFamilySupport811.actual_core_family_off 1 1 1 18 v N Y Z (by decide)
      simp [combinedRow,targetRow,ThirdSourceTensorR2C4Actual811.familyColumn,ThirdSourceTensorR2C4Actual811.familySelected1,ThirdSourceTensorR2C4Actual811.familySelected2,ThirdSourceTensorR2C5Actual811.selectedRow,ThirdSourceTensorR2C5Actual811.evenColumn,ThirdSourceTensorR2C5Actual811.oddColumn,b31,b47,b48,h00,h01,h10,h11]
    · have h00 : coreWeight 0 v N Y Z 6 19 = 0 :=
        ThirdSourceTensorTopFamilySupport811.actual_core_family_off 0 1 0 19 v N Y Z (by decide)
      have h01 : coreWeight 0 v N Y Z 7 19 = 0 :=
        ThirdSourceTensorTopFamilySupport811.actual_core_family_off 0 1 1 19 v N Y Z (by decide)
      have h10 : coreWeight 1 v N Y Z 6 19 = 0 :=
        ThirdSourceTensorTopFamilySupport811.actual_core_family_off 1 1 0 19 v N Y Z (by decide)
      have h11 : coreWeight 1 v N Y Z 7 19 = 0 :=
        ThirdSourceTensorTopFamilySupport811.actual_core_family_off 1 1 1 19 v N Y Z (by decide)
      simp [combinedRow,targetRow,ThirdSourceTensorR2C4Actual811.familyColumn,ThirdSourceTensorR2C4Actual811.familySelected1,ThirdSourceTensorR2C4Actual811.familySelected2,ThirdSourceTensorR2C5Actual811.selectedRow,ThirdSourceTensorR2C5Actual811.evenColumn,ThirdSourceTensorR2C5Actual811.oddColumn,b31,b47,b48,h00,h01,h10,h11]
    · have h00 : coreWeight 0 v N Y Z 6 20 = 0 :=
        ThirdSourceTensorTopFamilySupport811.actual_core_family_off 0 1 0 20 v N Y Z (by decide)
      have h01 : coreWeight 0 v N Y Z 7 20 = 0 :=
        ThirdSourceTensorTopFamilySupport811.actual_core_family_off 0 1 1 20 v N Y Z (by decide)
      have h10 : coreWeight 1 v N Y Z 6 20 = 0 :=
        ThirdSourceTensorTopFamilySupport811.actual_core_family_off 1 1 0 20 v N Y Z (by decide)
      have h11 : coreWeight 1 v N Y Z 7 20 = 0 :=
        ThirdSourceTensorTopFamilySupport811.actual_core_family_off 1 1 1 20 v N Y Z (by decide)
      simp [combinedRow,targetRow,ThirdSourceTensorR2C4Actual811.familyColumn,ThirdSourceTensorR2C4Actual811.familySelected1,ThirdSourceTensorR2C4Actual811.familySelected2,ThirdSourceTensorR2C5Actual811.selectedRow,ThirdSourceTensorR2C5Actual811.evenColumn,ThirdSourceTensorR2C5Actual811.oddColumn,b31,b47,b48,h00,h01,h10,h11]
    · have h00 : coreWeight 0 v N Y Z 6 21 = 0 :=
        ThirdSourceTensorTopFamilySupport811.actual_core_family_off 0 1 0 21 v N Y Z (by decide)
      have h01 : coreWeight 0 v N Y Z 7 21 = 0 :=
        ThirdSourceTensorTopFamilySupport811.actual_core_family_off 0 1 1 21 v N Y Z (by decide)
      have h10 : coreWeight 1 v N Y Z 6 21 = 0 :=
        ThirdSourceTensorTopFamilySupport811.actual_core_family_off 1 1 0 21 v N Y Z (by decide)
      have h11 : coreWeight 1 v N Y Z 7 21 = 0 :=
        ThirdSourceTensorTopFamilySupport811.actual_core_family_off 1 1 1 21 v N Y Z (by decide)
      simp [combinedRow,targetRow,ThirdSourceTensorR2C4Actual811.familyColumn,ThirdSourceTensorR2C4Actual811.familySelected1,ThirdSourceTensorR2C4Actual811.familySelected2,ThirdSourceTensorR2C5Actual811.selectedRow,ThirdSourceTensorR2C5Actual811.evenColumn,ThirdSourceTensorR2C5Actual811.oddColumn,b31,b47,b48,h00,h01,h10,h11]
  · have h0 : coreWeight 0 v N Y Z 15 14 = 0 := coreWeight_lower_leaf_zero 0 v N Y Z 15 14 (by decide) (by decide)
    have h1 : coreWeight 1 v N Y Z 15 14 = 0 := coreWeight_lower_leaf_zero 1 v N Y Z 15 14 (by decide) (by decide)
    have b31 : coreSelected v N Y 39 = fun s => if s=14 then ThirdSourceMoments811.literalShape v N Y 2 else 0 := by rfl
    have b47 : coreSelected v N Y 57 = fun s => if s=14 then ThirdSourceMoments811.literalShape v N Y 3 else 0 := by rfl
    have b48 : coreSelected v N Y 58 = fun s => if s=15 then ThirdSourceMoments811.literalShape v N Y 3 else 0 := by rfl
    funext s
    fin_cases s
    · have h00 : coreWeight 0 v N Y Z 14 0 = 0 :=
        ThirdSourceTensorTopFamilySupport811.actual_core_family_off 0 2 0 0 v N Y Z (by decide)
      have h01 : coreWeight 0 v N Y Z 15 0 = 0 :=
        ThirdSourceTensorTopFamilySupport811.actual_core_family_off 0 2 1 0 v N Y Z (by decide)
      have h10 : coreWeight 1 v N Y Z 14 0 = 0 :=
        ThirdSourceTensorTopFamilySupport811.actual_core_family_off 1 2 0 0 v N Y Z (by decide)
      have h11 : coreWeight 1 v N Y Z 15 0 = 0 :=
        ThirdSourceTensorTopFamilySupport811.actual_core_family_off 1 2 1 0 v N Y Z (by decide)
      simp [combinedRow,targetRow,ThirdSourceTensorR2C4Actual811.familyColumn,ThirdSourceTensorR2C4Actual811.familySelected1,ThirdSourceTensorR2C4Actual811.familySelected2,ThirdSourceTensorR2C5Actual811.selectedRow,ThirdSourceTensorR2C5Actual811.evenColumn,ThirdSourceTensorR2C5Actual811.oddColumn,b31,b47,b48,h00,h01,h10,h11]
    · have h00 : coreWeight 0 v N Y Z 14 1 = 0 :=
        ThirdSourceTensorTopFamilySupport811.actual_core_family_off 0 2 0 1 v N Y Z (by decide)
      have h01 : coreWeight 0 v N Y Z 15 1 = 0 :=
        ThirdSourceTensorTopFamilySupport811.actual_core_family_off 0 2 1 1 v N Y Z (by decide)
      have h10 : coreWeight 1 v N Y Z 14 1 = 0 :=
        ThirdSourceTensorTopFamilySupport811.actual_core_family_off 1 2 0 1 v N Y Z (by decide)
      have h11 : coreWeight 1 v N Y Z 15 1 = 0 :=
        ThirdSourceTensorTopFamilySupport811.actual_core_family_off 1 2 1 1 v N Y Z (by decide)
      simp [combinedRow,targetRow,ThirdSourceTensorR2C4Actual811.familyColumn,ThirdSourceTensorR2C4Actual811.familySelected1,ThirdSourceTensorR2C4Actual811.familySelected2,ThirdSourceTensorR2C5Actual811.selectedRow,ThirdSourceTensorR2C5Actual811.evenColumn,ThirdSourceTensorR2C5Actual811.oddColumn,b31,b47,b48,h00,h01,h10,h11]
    · have h00 : coreWeight 0 v N Y Z 14 2 = 0 :=
        ThirdSourceTensorTopFamilySupport811.actual_core_family_off 0 2 0 2 v N Y Z (by decide)
      have h01 : coreWeight 0 v N Y Z 15 2 = 0 :=
        ThirdSourceTensorTopFamilySupport811.actual_core_family_off 0 2 1 2 v N Y Z (by decide)
      have h10 : coreWeight 1 v N Y Z 14 2 = 0 :=
        ThirdSourceTensorTopFamilySupport811.actual_core_family_off 1 2 0 2 v N Y Z (by decide)
      have h11 : coreWeight 1 v N Y Z 15 2 = 0 :=
        ThirdSourceTensorTopFamilySupport811.actual_core_family_off 1 2 1 2 v N Y Z (by decide)
      simp [combinedRow,targetRow,ThirdSourceTensorR2C4Actual811.familyColumn,ThirdSourceTensorR2C4Actual811.familySelected1,ThirdSourceTensorR2C4Actual811.familySelected2,ThirdSourceTensorR2C5Actual811.selectedRow,ThirdSourceTensorR2C5Actual811.evenColumn,ThirdSourceTensorR2C5Actual811.oddColumn,b31,b47,b48,h00,h01,h10,h11]
    · have h00 : coreWeight 0 v N Y Z 14 3 = 0 :=
        ThirdSourceTensorTopFamilySupport811.actual_core_family_off 0 2 0 3 v N Y Z (by decide)
      have h01 : coreWeight 0 v N Y Z 15 3 = 0 :=
        ThirdSourceTensorTopFamilySupport811.actual_core_family_off 0 2 1 3 v N Y Z (by decide)
      have h10 : coreWeight 1 v N Y Z 14 3 = 0 :=
        ThirdSourceTensorTopFamilySupport811.actual_core_family_off 1 2 0 3 v N Y Z (by decide)
      have h11 : coreWeight 1 v N Y Z 15 3 = 0 :=
        ThirdSourceTensorTopFamilySupport811.actual_core_family_off 1 2 1 3 v N Y Z (by decide)
      simp [combinedRow,targetRow,ThirdSourceTensorR2C4Actual811.familyColumn,ThirdSourceTensorR2C4Actual811.familySelected1,ThirdSourceTensorR2C4Actual811.familySelected2,ThirdSourceTensorR2C5Actual811.selectedRow,ThirdSourceTensorR2C5Actual811.evenColumn,ThirdSourceTensorR2C5Actual811.oddColumn,b31,b47,b48,h00,h01,h10,h11]
    · have h00 : coreWeight 0 v N Y Z 14 4 = 0 :=
        ThirdSourceTensorTopFamilySupport811.actual_core_family_off 0 2 0 4 v N Y Z (by decide)
      have h01 : coreWeight 0 v N Y Z 15 4 = 0 :=
        ThirdSourceTensorTopFamilySupport811.actual_core_family_off 0 2 1 4 v N Y Z (by decide)
      have h10 : coreWeight 1 v N Y Z 14 4 = 0 :=
        ThirdSourceTensorTopFamilySupport811.actual_core_family_off 1 2 0 4 v N Y Z (by decide)
      have h11 : coreWeight 1 v N Y Z 15 4 = 0 :=
        ThirdSourceTensorTopFamilySupport811.actual_core_family_off 1 2 1 4 v N Y Z (by decide)
      simp [combinedRow,targetRow,ThirdSourceTensorR2C4Actual811.familyColumn,ThirdSourceTensorR2C4Actual811.familySelected1,ThirdSourceTensorR2C4Actual811.familySelected2,ThirdSourceTensorR2C5Actual811.selectedRow,ThirdSourceTensorR2C5Actual811.evenColumn,ThirdSourceTensorR2C5Actual811.oddColumn,b31,b47,b48,h00,h01,h10,h11]
    · have h00 : coreWeight 0 v N Y Z 14 5 = 0 :=
        ThirdSourceTensorTopFamilySupport811.actual_core_family_off 0 2 0 5 v N Y Z (by decide)
      have h01 : coreWeight 0 v N Y Z 15 5 = 0 :=
        ThirdSourceTensorTopFamilySupport811.actual_core_family_off 0 2 1 5 v N Y Z (by decide)
      have h10 : coreWeight 1 v N Y Z 14 5 = 0 :=
        ThirdSourceTensorTopFamilySupport811.actual_core_family_off 1 2 0 5 v N Y Z (by decide)
      have h11 : coreWeight 1 v N Y Z 15 5 = 0 :=
        ThirdSourceTensorTopFamilySupport811.actual_core_family_off 1 2 1 5 v N Y Z (by decide)
      simp [combinedRow,targetRow,ThirdSourceTensorR2C4Actual811.familyColumn,ThirdSourceTensorR2C4Actual811.familySelected1,ThirdSourceTensorR2C4Actual811.familySelected2,ThirdSourceTensorR2C5Actual811.selectedRow,ThirdSourceTensorR2C5Actual811.evenColumn,ThirdSourceTensorR2C5Actual811.oddColumn,b31,b47,b48,h00,h01,h10,h11]
    · have h00 : coreWeight 0 v N Y Z 14 6 = 0 :=
        ThirdSourceTensorTopFamilySupport811.actual_core_family_off 0 2 0 6 v N Y Z (by decide)
      have h01 : coreWeight 0 v N Y Z 15 6 = 0 :=
        ThirdSourceTensorTopFamilySupport811.actual_core_family_off 0 2 1 6 v N Y Z (by decide)
      have h10 : coreWeight 1 v N Y Z 14 6 = 0 :=
        ThirdSourceTensorTopFamilySupport811.actual_core_family_off 1 2 0 6 v N Y Z (by decide)
      have h11 : coreWeight 1 v N Y Z 15 6 = 0 :=
        ThirdSourceTensorTopFamilySupport811.actual_core_family_off 1 2 1 6 v N Y Z (by decide)
      simp [combinedRow,targetRow,ThirdSourceTensorR2C4Actual811.familyColumn,ThirdSourceTensorR2C4Actual811.familySelected1,ThirdSourceTensorR2C4Actual811.familySelected2,ThirdSourceTensorR2C5Actual811.selectedRow,ThirdSourceTensorR2C5Actual811.evenColumn,ThirdSourceTensorR2C5Actual811.oddColumn,b31,b47,b48,h00,h01,h10,h11]
    · have h00 : coreWeight 0 v N Y Z 14 7 = 0 :=
        ThirdSourceTensorTopFamilySupport811.actual_core_family_off 0 2 0 7 v N Y Z (by decide)
      have h01 : coreWeight 0 v N Y Z 15 7 = 0 :=
        ThirdSourceTensorTopFamilySupport811.actual_core_family_off 0 2 1 7 v N Y Z (by decide)
      have h10 : coreWeight 1 v N Y Z 14 7 = 0 :=
        ThirdSourceTensorTopFamilySupport811.actual_core_family_off 1 2 0 7 v N Y Z (by decide)
      have h11 : coreWeight 1 v N Y Z 15 7 = 0 :=
        ThirdSourceTensorTopFamilySupport811.actual_core_family_off 1 2 1 7 v N Y Z (by decide)
      simp [combinedRow,targetRow,ThirdSourceTensorR2C4Actual811.familyColumn,ThirdSourceTensorR2C4Actual811.familySelected1,ThirdSourceTensorR2C4Actual811.familySelected2,ThirdSourceTensorR2C5Actual811.selectedRow,ThirdSourceTensorR2C5Actual811.evenColumn,ThirdSourceTensorR2C5Actual811.oddColumn,b31,b47,b48,h00,h01,h10,h11]
    · have h00 : coreWeight 0 v N Y Z 14 8 = 0 :=
        ThirdSourceTensorTopFamilySupport811.actual_core_family_off 0 2 0 8 v N Y Z (by decide)
      have h01 : coreWeight 0 v N Y Z 15 8 = 0 :=
        ThirdSourceTensorTopFamilySupport811.actual_core_family_off 0 2 1 8 v N Y Z (by decide)
      have h10 : coreWeight 1 v N Y Z 14 8 = 0 :=
        ThirdSourceTensorTopFamilySupport811.actual_core_family_off 1 2 0 8 v N Y Z (by decide)
      have h11 : coreWeight 1 v N Y Z 15 8 = 0 :=
        ThirdSourceTensorTopFamilySupport811.actual_core_family_off 1 2 1 8 v N Y Z (by decide)
      simp [combinedRow,targetRow,ThirdSourceTensorR2C4Actual811.familyColumn,ThirdSourceTensorR2C4Actual811.familySelected1,ThirdSourceTensorR2C4Actual811.familySelected2,ThirdSourceTensorR2C5Actual811.selectedRow,ThirdSourceTensorR2C5Actual811.evenColumn,ThirdSourceTensorR2C5Actual811.oddColumn,b31,b47,b48,h00,h01,h10,h11]
    · have h00 : coreWeight 0 v N Y Z 14 9 = 0 :=
        ThirdSourceTensorTopFamilySupport811.actual_core_family_off 0 2 0 9 v N Y Z (by decide)
      have h01 : coreWeight 0 v N Y Z 15 9 = 0 :=
        ThirdSourceTensorTopFamilySupport811.actual_core_family_off 0 2 1 9 v N Y Z (by decide)
      have h10 : coreWeight 1 v N Y Z 14 9 = 0 :=
        ThirdSourceTensorTopFamilySupport811.actual_core_family_off 1 2 0 9 v N Y Z (by decide)
      have h11 : coreWeight 1 v N Y Z 15 9 = 0 :=
        ThirdSourceTensorTopFamilySupport811.actual_core_family_off 1 2 1 9 v N Y Z (by decide)
      simp [combinedRow,targetRow,ThirdSourceTensorR2C4Actual811.familyColumn,ThirdSourceTensorR2C4Actual811.familySelected1,ThirdSourceTensorR2C4Actual811.familySelected2,ThirdSourceTensorR2C5Actual811.selectedRow,ThirdSourceTensorR2C5Actual811.evenColumn,ThirdSourceTensorR2C5Actual811.oddColumn,b31,b47,b48,h00,h01,h10,h11]
    · have h00 : coreWeight 0 v N Y Z 14 10 = 0 :=
        ThirdSourceTensorTopFamilySupport811.actual_core_family_off 0 2 0 10 v N Y Z (by decide)
      have h01 : coreWeight 0 v N Y Z 15 10 = 0 :=
        ThirdSourceTensorTopFamilySupport811.actual_core_family_off 0 2 1 10 v N Y Z (by decide)
      have h10 : coreWeight 1 v N Y Z 14 10 = 0 :=
        ThirdSourceTensorTopFamilySupport811.actual_core_family_off 1 2 0 10 v N Y Z (by decide)
      have h11 : coreWeight 1 v N Y Z 15 10 = 0 :=
        ThirdSourceTensorTopFamilySupport811.actual_core_family_off 1 2 1 10 v N Y Z (by decide)
      simp [combinedRow,targetRow,ThirdSourceTensorR2C4Actual811.familyColumn,ThirdSourceTensorR2C4Actual811.familySelected1,ThirdSourceTensorR2C4Actual811.familySelected2,ThirdSourceTensorR2C5Actual811.selectedRow,ThirdSourceTensorR2C5Actual811.evenColumn,ThirdSourceTensorR2C5Actual811.oddColumn,b31,b47,b48,h00,h01,h10,h11]
    · have h00 : coreWeight 0 v N Y Z 14 11 = 0 :=
        ThirdSourceTensorTopFamilySupport811.actual_core_family_off 0 2 0 11 v N Y Z (by decide)
      have h01 : coreWeight 0 v N Y Z 15 11 = 0 :=
        ThirdSourceTensorTopFamilySupport811.actual_core_family_off 0 2 1 11 v N Y Z (by decide)
      have h10 : coreWeight 1 v N Y Z 14 11 = 0 :=
        ThirdSourceTensorTopFamilySupport811.actual_core_family_off 1 2 0 11 v N Y Z (by decide)
      have h11 : coreWeight 1 v N Y Z 15 11 = 0 :=
        ThirdSourceTensorTopFamilySupport811.actual_core_family_off 1 2 1 11 v N Y Z (by decide)
      simp [combinedRow,targetRow,ThirdSourceTensorR2C4Actual811.familyColumn,ThirdSourceTensorR2C4Actual811.familySelected1,ThirdSourceTensorR2C4Actual811.familySelected2,ThirdSourceTensorR2C5Actual811.selectedRow,ThirdSourceTensorR2C5Actual811.evenColumn,ThirdSourceTensorR2C5Actual811.oddColumn,b31,b47,b48,h00,h01,h10,h11]
    · have h00 : coreWeight 0 v N Y Z 14 12 = 0 :=
        ThirdSourceTensorTopFamilySupport811.actual_core_family_off 0 2 0 12 v N Y Z (by decide)
      have h01 : coreWeight 0 v N Y Z 15 12 = 0 :=
        ThirdSourceTensorTopFamilySupport811.actual_core_family_off 0 2 1 12 v N Y Z (by decide)
      have h10 : coreWeight 1 v N Y Z 14 12 = 0 :=
        ThirdSourceTensorTopFamilySupport811.actual_core_family_off 1 2 0 12 v N Y Z (by decide)
      have h11 : coreWeight 1 v N Y Z 15 12 = 0 :=
        ThirdSourceTensorTopFamilySupport811.actual_core_family_off 1 2 1 12 v N Y Z (by decide)
      simp [combinedRow,targetRow,ThirdSourceTensorR2C4Actual811.familyColumn,ThirdSourceTensorR2C4Actual811.familySelected1,ThirdSourceTensorR2C4Actual811.familySelected2,ThirdSourceTensorR2C5Actual811.selectedRow,ThirdSourceTensorR2C5Actual811.evenColumn,ThirdSourceTensorR2C5Actual811.oddColumn,b31,b47,b48,h00,h01,h10,h11]
    · have h00 : coreWeight 0 v N Y Z 14 13 = 0 :=
        ThirdSourceTensorTopFamilySupport811.actual_core_family_off 0 2 0 13 v N Y Z (by decide)
      have h01 : coreWeight 0 v N Y Z 15 13 = 0 :=
        ThirdSourceTensorTopFamilySupport811.actual_core_family_off 0 2 1 13 v N Y Z (by decide)
      have h10 : coreWeight 1 v N Y Z 14 13 = 0 :=
        ThirdSourceTensorTopFamilySupport811.actual_core_family_off 1 2 0 13 v N Y Z (by decide)
      have h11 : coreWeight 1 v N Y Z 15 13 = 0 :=
        ThirdSourceTensorTopFamilySupport811.actual_core_family_off 1 2 1 13 v N Y Z (by decide)
      simp [combinedRow,targetRow,ThirdSourceTensorR2C4Actual811.familyColumn,ThirdSourceTensorR2C4Actual811.familySelected1,ThirdSourceTensorR2C4Actual811.familySelected2,ThirdSourceTensorR2C5Actual811.selectedRow,ThirdSourceTensorR2C5Actual811.evenColumn,ThirdSourceTensorR2C5Actual811.oddColumn,b31,b47,b48,h00,h01,h10,h11]
    · simpa [combinedRow,targetRow,ThirdSourceTensorR2C4Actual811.familyColumn,ThirdSourceTensorR2C4Actual811.familySelected1,ThirdSourceTensorR2C4Actual811.familySelected2,ThirdSourceTensorR2C5Actual811.selectedRow,ThirdSourceTensorR2C5Actual811.evenColumn,ThirdSourceTensorR2C5Actual811.oddColumn,h0,h1,b31,b47,b48,E,O] using
        ThirdSourceTensorR2C4Actual811.actual_sixfold_balance 2 v N Y Z hOuter hMoment hY hProjection.frame
    · simpa [combinedRow,targetRow,ThirdSourceTensorR2C4Actual811.familyColumn,ThirdSourceTensorR2C4Actual811.familySelected1,ThirdSourceTensorR2C4Actual811.familySelected2,ThirdSourceTensorR2C5Actual811.selectedRow,ThirdSourceTensorR2C5Actual811.evenColumn,ThirdSourceTensorR2C5Actual811.oddColumn,linear_even_binding,zero_even_binding,b31,b47,b48] using
        ThirdSourceTensorR2C5Actual811.actual_sixfold_balance 2 v N Y Z hOuter hMoment hY hProjection
    · have h00 : coreWeight 0 v N Y Z 14 16 = 0 :=
        ThirdSourceTensorTopFamilySupport811.actual_core_family_off 0 2 0 16 v N Y Z (by decide)
      have h01 : coreWeight 0 v N Y Z 15 16 = 0 :=
        ThirdSourceTensorTopFamilySupport811.actual_core_family_off 0 2 1 16 v N Y Z (by decide)
      have h10 : coreWeight 1 v N Y Z 14 16 = 0 :=
        ThirdSourceTensorTopFamilySupport811.actual_core_family_off 1 2 0 16 v N Y Z (by decide)
      have h11 : coreWeight 1 v N Y Z 15 16 = 0 :=
        ThirdSourceTensorTopFamilySupport811.actual_core_family_off 1 2 1 16 v N Y Z (by decide)
      simp [combinedRow,targetRow,ThirdSourceTensorR2C4Actual811.familyColumn,ThirdSourceTensorR2C4Actual811.familySelected1,ThirdSourceTensorR2C4Actual811.familySelected2,ThirdSourceTensorR2C5Actual811.selectedRow,ThirdSourceTensorR2C5Actual811.evenColumn,ThirdSourceTensorR2C5Actual811.oddColumn,b31,b47,b48,h00,h01,h10,h11]
    · have h00 : coreWeight 0 v N Y Z 14 17 = 0 :=
        ThirdSourceTensorTopFamilySupport811.actual_core_family_off 0 2 0 17 v N Y Z (by decide)
      have h01 : coreWeight 0 v N Y Z 15 17 = 0 :=
        ThirdSourceTensorTopFamilySupport811.actual_core_family_off 0 2 1 17 v N Y Z (by decide)
      have h10 : coreWeight 1 v N Y Z 14 17 = 0 :=
        ThirdSourceTensorTopFamilySupport811.actual_core_family_off 1 2 0 17 v N Y Z (by decide)
      have h11 : coreWeight 1 v N Y Z 15 17 = 0 :=
        ThirdSourceTensorTopFamilySupport811.actual_core_family_off 1 2 1 17 v N Y Z (by decide)
      simp [combinedRow,targetRow,ThirdSourceTensorR2C4Actual811.familyColumn,ThirdSourceTensorR2C4Actual811.familySelected1,ThirdSourceTensorR2C4Actual811.familySelected2,ThirdSourceTensorR2C5Actual811.selectedRow,ThirdSourceTensorR2C5Actual811.evenColumn,ThirdSourceTensorR2C5Actual811.oddColumn,b31,b47,b48,h00,h01,h10,h11]
    · have h00 : coreWeight 0 v N Y Z 14 18 = 0 :=
        ThirdSourceTensorTopFamilySupport811.actual_core_family_off 0 2 0 18 v N Y Z (by decide)
      have h01 : coreWeight 0 v N Y Z 15 18 = 0 :=
        ThirdSourceTensorTopFamilySupport811.actual_core_family_off 0 2 1 18 v N Y Z (by decide)
      have h10 : coreWeight 1 v N Y Z 14 18 = 0 :=
        ThirdSourceTensorTopFamilySupport811.actual_core_family_off 1 2 0 18 v N Y Z (by decide)
      have h11 : coreWeight 1 v N Y Z 15 18 = 0 :=
        ThirdSourceTensorTopFamilySupport811.actual_core_family_off 1 2 1 18 v N Y Z (by decide)
      simp [combinedRow,targetRow,ThirdSourceTensorR2C4Actual811.familyColumn,ThirdSourceTensorR2C4Actual811.familySelected1,ThirdSourceTensorR2C4Actual811.familySelected2,ThirdSourceTensorR2C5Actual811.selectedRow,ThirdSourceTensorR2C5Actual811.evenColumn,ThirdSourceTensorR2C5Actual811.oddColumn,b31,b47,b48,h00,h01,h10,h11]
    · have h00 : coreWeight 0 v N Y Z 14 19 = 0 :=
        ThirdSourceTensorTopFamilySupport811.actual_core_family_off 0 2 0 19 v N Y Z (by decide)
      have h01 : coreWeight 0 v N Y Z 15 19 = 0 :=
        ThirdSourceTensorTopFamilySupport811.actual_core_family_off 0 2 1 19 v N Y Z (by decide)
      have h10 : coreWeight 1 v N Y Z 14 19 = 0 :=
        ThirdSourceTensorTopFamilySupport811.actual_core_family_off 1 2 0 19 v N Y Z (by decide)
      have h11 : coreWeight 1 v N Y Z 15 19 = 0 :=
        ThirdSourceTensorTopFamilySupport811.actual_core_family_off 1 2 1 19 v N Y Z (by decide)
      simp [combinedRow,targetRow,ThirdSourceTensorR2C4Actual811.familyColumn,ThirdSourceTensorR2C4Actual811.familySelected1,ThirdSourceTensorR2C4Actual811.familySelected2,ThirdSourceTensorR2C5Actual811.selectedRow,ThirdSourceTensorR2C5Actual811.evenColumn,ThirdSourceTensorR2C5Actual811.oddColumn,b31,b47,b48,h00,h01,h10,h11]
    · have h00 : coreWeight 0 v N Y Z 14 20 = 0 :=
        ThirdSourceTensorTopFamilySupport811.actual_core_family_off 0 2 0 20 v N Y Z (by decide)
      have h01 : coreWeight 0 v N Y Z 15 20 = 0 :=
        ThirdSourceTensorTopFamilySupport811.actual_core_family_off 0 2 1 20 v N Y Z (by decide)
      have h10 : coreWeight 1 v N Y Z 14 20 = 0 :=
        ThirdSourceTensorTopFamilySupport811.actual_core_family_off 1 2 0 20 v N Y Z (by decide)
      have h11 : coreWeight 1 v N Y Z 15 20 = 0 :=
        ThirdSourceTensorTopFamilySupport811.actual_core_family_off 1 2 1 20 v N Y Z (by decide)
      simp [combinedRow,targetRow,ThirdSourceTensorR2C4Actual811.familyColumn,ThirdSourceTensorR2C4Actual811.familySelected1,ThirdSourceTensorR2C4Actual811.familySelected2,ThirdSourceTensorR2C5Actual811.selectedRow,ThirdSourceTensorR2C5Actual811.evenColumn,ThirdSourceTensorR2C5Actual811.oddColumn,b31,b47,b48,h00,h01,h10,h11]
    · have h00 : coreWeight 0 v N Y Z 14 21 = 0 :=
        ThirdSourceTensorTopFamilySupport811.actual_core_family_off 0 2 0 21 v N Y Z (by decide)
      have h01 : coreWeight 0 v N Y Z 15 21 = 0 :=
        ThirdSourceTensorTopFamilySupport811.actual_core_family_off 0 2 1 21 v N Y Z (by decide)
      have h10 : coreWeight 1 v N Y Z 14 21 = 0 :=
        ThirdSourceTensorTopFamilySupport811.actual_core_family_off 1 2 0 21 v N Y Z (by decide)
      have h11 : coreWeight 1 v N Y Z 15 21 = 0 :=
        ThirdSourceTensorTopFamilySupport811.actual_core_family_off 1 2 1 21 v N Y Z (by decide)
      simp [combinedRow,targetRow,ThirdSourceTensorR2C4Actual811.familyColumn,ThirdSourceTensorR2C4Actual811.familySelected1,ThirdSourceTensorR2C4Actual811.familySelected2,ThirdSourceTensorR2C5Actual811.selectedRow,ThirdSourceTensorR2C5Actual811.evenColumn,ThirdSourceTensorR2C5Actual811.oddColumn,b31,b47,b48,h00,h01,h10,h11]
  · have h0 : coreWeight 0 v N Y Z 17 16 = 0 := coreWeight_lower_leaf_zero 0 v N Y Z 17 16 (by decide) (by decide)
    have h1 : coreWeight 1 v N Y Z 17 16 = 0 := coreWeight_lower_leaf_zero 1 v N Y Z 17 16 (by decide) (by decide)
    have b31 : coreSelected v N Y 40 = fun s => if s=16 then ThirdSourceMoments811.literalShape v N Y 2 else 0 := by rfl
    have b47 : coreSelected v N Y 59 = fun s => if s=16 then ThirdSourceMoments811.literalShape v N Y 3 else 0 := by rfl
    have b48 : coreSelected v N Y 60 = fun s => if s=17 then ThirdSourceMoments811.literalShape v N Y 3 else 0 := by rfl
    funext s
    fin_cases s
    · have h00 : coreWeight 0 v N Y Z 16 0 = 0 :=
        ThirdSourceTensorTopFamilySupport811.actual_core_family_off 0 3 0 0 v N Y Z (by decide)
      have h01 : coreWeight 0 v N Y Z 17 0 = 0 :=
        ThirdSourceTensorTopFamilySupport811.actual_core_family_off 0 3 1 0 v N Y Z (by decide)
      have h10 : coreWeight 1 v N Y Z 16 0 = 0 :=
        ThirdSourceTensorTopFamilySupport811.actual_core_family_off 1 3 0 0 v N Y Z (by decide)
      have h11 : coreWeight 1 v N Y Z 17 0 = 0 :=
        ThirdSourceTensorTopFamilySupport811.actual_core_family_off 1 3 1 0 v N Y Z (by decide)
      simp [combinedRow,targetRow,ThirdSourceTensorR2C4Actual811.familyColumn,ThirdSourceTensorR2C4Actual811.familySelected1,ThirdSourceTensorR2C4Actual811.familySelected2,ThirdSourceTensorR2C5Actual811.selectedRow,ThirdSourceTensorR2C5Actual811.evenColumn,ThirdSourceTensorR2C5Actual811.oddColumn,b31,b47,b48,h00,h01,h10,h11]
    · have h00 : coreWeight 0 v N Y Z 16 1 = 0 :=
        ThirdSourceTensorTopFamilySupport811.actual_core_family_off 0 3 0 1 v N Y Z (by decide)
      have h01 : coreWeight 0 v N Y Z 17 1 = 0 :=
        ThirdSourceTensorTopFamilySupport811.actual_core_family_off 0 3 1 1 v N Y Z (by decide)
      have h10 : coreWeight 1 v N Y Z 16 1 = 0 :=
        ThirdSourceTensorTopFamilySupport811.actual_core_family_off 1 3 0 1 v N Y Z (by decide)
      have h11 : coreWeight 1 v N Y Z 17 1 = 0 :=
        ThirdSourceTensorTopFamilySupport811.actual_core_family_off 1 3 1 1 v N Y Z (by decide)
      simp [combinedRow,targetRow,ThirdSourceTensorR2C4Actual811.familyColumn,ThirdSourceTensorR2C4Actual811.familySelected1,ThirdSourceTensorR2C4Actual811.familySelected2,ThirdSourceTensorR2C5Actual811.selectedRow,ThirdSourceTensorR2C5Actual811.evenColumn,ThirdSourceTensorR2C5Actual811.oddColumn,b31,b47,b48,h00,h01,h10,h11]
    · have h00 : coreWeight 0 v N Y Z 16 2 = 0 :=
        ThirdSourceTensorTopFamilySupport811.actual_core_family_off 0 3 0 2 v N Y Z (by decide)
      have h01 : coreWeight 0 v N Y Z 17 2 = 0 :=
        ThirdSourceTensorTopFamilySupport811.actual_core_family_off 0 3 1 2 v N Y Z (by decide)
      have h10 : coreWeight 1 v N Y Z 16 2 = 0 :=
        ThirdSourceTensorTopFamilySupport811.actual_core_family_off 1 3 0 2 v N Y Z (by decide)
      have h11 : coreWeight 1 v N Y Z 17 2 = 0 :=
        ThirdSourceTensorTopFamilySupport811.actual_core_family_off 1 3 1 2 v N Y Z (by decide)
      simp [combinedRow,targetRow,ThirdSourceTensorR2C4Actual811.familyColumn,ThirdSourceTensorR2C4Actual811.familySelected1,ThirdSourceTensorR2C4Actual811.familySelected2,ThirdSourceTensorR2C5Actual811.selectedRow,ThirdSourceTensorR2C5Actual811.evenColumn,ThirdSourceTensorR2C5Actual811.oddColumn,b31,b47,b48,h00,h01,h10,h11]
    · have h00 : coreWeight 0 v N Y Z 16 3 = 0 :=
        ThirdSourceTensorTopFamilySupport811.actual_core_family_off 0 3 0 3 v N Y Z (by decide)
      have h01 : coreWeight 0 v N Y Z 17 3 = 0 :=
        ThirdSourceTensorTopFamilySupport811.actual_core_family_off 0 3 1 3 v N Y Z (by decide)
      have h10 : coreWeight 1 v N Y Z 16 3 = 0 :=
        ThirdSourceTensorTopFamilySupport811.actual_core_family_off 1 3 0 3 v N Y Z (by decide)
      have h11 : coreWeight 1 v N Y Z 17 3 = 0 :=
        ThirdSourceTensorTopFamilySupport811.actual_core_family_off 1 3 1 3 v N Y Z (by decide)
      simp [combinedRow,targetRow,ThirdSourceTensorR2C4Actual811.familyColumn,ThirdSourceTensorR2C4Actual811.familySelected1,ThirdSourceTensorR2C4Actual811.familySelected2,ThirdSourceTensorR2C5Actual811.selectedRow,ThirdSourceTensorR2C5Actual811.evenColumn,ThirdSourceTensorR2C5Actual811.oddColumn,b31,b47,b48,h00,h01,h10,h11]
    · have h00 : coreWeight 0 v N Y Z 16 4 = 0 :=
        ThirdSourceTensorTopFamilySupport811.actual_core_family_off 0 3 0 4 v N Y Z (by decide)
      have h01 : coreWeight 0 v N Y Z 17 4 = 0 :=
        ThirdSourceTensorTopFamilySupport811.actual_core_family_off 0 3 1 4 v N Y Z (by decide)
      have h10 : coreWeight 1 v N Y Z 16 4 = 0 :=
        ThirdSourceTensorTopFamilySupport811.actual_core_family_off 1 3 0 4 v N Y Z (by decide)
      have h11 : coreWeight 1 v N Y Z 17 4 = 0 :=
        ThirdSourceTensorTopFamilySupport811.actual_core_family_off 1 3 1 4 v N Y Z (by decide)
      simp [combinedRow,targetRow,ThirdSourceTensorR2C4Actual811.familyColumn,ThirdSourceTensorR2C4Actual811.familySelected1,ThirdSourceTensorR2C4Actual811.familySelected2,ThirdSourceTensorR2C5Actual811.selectedRow,ThirdSourceTensorR2C5Actual811.evenColumn,ThirdSourceTensorR2C5Actual811.oddColumn,b31,b47,b48,h00,h01,h10,h11]
    · have h00 : coreWeight 0 v N Y Z 16 5 = 0 :=
        ThirdSourceTensorTopFamilySupport811.actual_core_family_off 0 3 0 5 v N Y Z (by decide)
      have h01 : coreWeight 0 v N Y Z 17 5 = 0 :=
        ThirdSourceTensorTopFamilySupport811.actual_core_family_off 0 3 1 5 v N Y Z (by decide)
      have h10 : coreWeight 1 v N Y Z 16 5 = 0 :=
        ThirdSourceTensorTopFamilySupport811.actual_core_family_off 1 3 0 5 v N Y Z (by decide)
      have h11 : coreWeight 1 v N Y Z 17 5 = 0 :=
        ThirdSourceTensorTopFamilySupport811.actual_core_family_off 1 3 1 5 v N Y Z (by decide)
      simp [combinedRow,targetRow,ThirdSourceTensorR2C4Actual811.familyColumn,ThirdSourceTensorR2C4Actual811.familySelected1,ThirdSourceTensorR2C4Actual811.familySelected2,ThirdSourceTensorR2C5Actual811.selectedRow,ThirdSourceTensorR2C5Actual811.evenColumn,ThirdSourceTensorR2C5Actual811.oddColumn,b31,b47,b48,h00,h01,h10,h11]
    · have h00 : coreWeight 0 v N Y Z 16 6 = 0 :=
        ThirdSourceTensorTopFamilySupport811.actual_core_family_off 0 3 0 6 v N Y Z (by decide)
      have h01 : coreWeight 0 v N Y Z 17 6 = 0 :=
        ThirdSourceTensorTopFamilySupport811.actual_core_family_off 0 3 1 6 v N Y Z (by decide)
      have h10 : coreWeight 1 v N Y Z 16 6 = 0 :=
        ThirdSourceTensorTopFamilySupport811.actual_core_family_off 1 3 0 6 v N Y Z (by decide)
      have h11 : coreWeight 1 v N Y Z 17 6 = 0 :=
        ThirdSourceTensorTopFamilySupport811.actual_core_family_off 1 3 1 6 v N Y Z (by decide)
      simp [combinedRow,targetRow,ThirdSourceTensorR2C4Actual811.familyColumn,ThirdSourceTensorR2C4Actual811.familySelected1,ThirdSourceTensorR2C4Actual811.familySelected2,ThirdSourceTensorR2C5Actual811.selectedRow,ThirdSourceTensorR2C5Actual811.evenColumn,ThirdSourceTensorR2C5Actual811.oddColumn,b31,b47,b48,h00,h01,h10,h11]
    · have h00 : coreWeight 0 v N Y Z 16 7 = 0 :=
        ThirdSourceTensorTopFamilySupport811.actual_core_family_off 0 3 0 7 v N Y Z (by decide)
      have h01 : coreWeight 0 v N Y Z 17 7 = 0 :=
        ThirdSourceTensorTopFamilySupport811.actual_core_family_off 0 3 1 7 v N Y Z (by decide)
      have h10 : coreWeight 1 v N Y Z 16 7 = 0 :=
        ThirdSourceTensorTopFamilySupport811.actual_core_family_off 1 3 0 7 v N Y Z (by decide)
      have h11 : coreWeight 1 v N Y Z 17 7 = 0 :=
        ThirdSourceTensorTopFamilySupport811.actual_core_family_off 1 3 1 7 v N Y Z (by decide)
      simp [combinedRow,targetRow,ThirdSourceTensorR2C4Actual811.familyColumn,ThirdSourceTensorR2C4Actual811.familySelected1,ThirdSourceTensorR2C4Actual811.familySelected2,ThirdSourceTensorR2C5Actual811.selectedRow,ThirdSourceTensorR2C5Actual811.evenColumn,ThirdSourceTensorR2C5Actual811.oddColumn,b31,b47,b48,h00,h01,h10,h11]
    · have h00 : coreWeight 0 v N Y Z 16 8 = 0 :=
        ThirdSourceTensorTopFamilySupport811.actual_core_family_off 0 3 0 8 v N Y Z (by decide)
      have h01 : coreWeight 0 v N Y Z 17 8 = 0 :=
        ThirdSourceTensorTopFamilySupport811.actual_core_family_off 0 3 1 8 v N Y Z (by decide)
      have h10 : coreWeight 1 v N Y Z 16 8 = 0 :=
        ThirdSourceTensorTopFamilySupport811.actual_core_family_off 1 3 0 8 v N Y Z (by decide)
      have h11 : coreWeight 1 v N Y Z 17 8 = 0 :=
        ThirdSourceTensorTopFamilySupport811.actual_core_family_off 1 3 1 8 v N Y Z (by decide)
      simp [combinedRow,targetRow,ThirdSourceTensorR2C4Actual811.familyColumn,ThirdSourceTensorR2C4Actual811.familySelected1,ThirdSourceTensorR2C4Actual811.familySelected2,ThirdSourceTensorR2C5Actual811.selectedRow,ThirdSourceTensorR2C5Actual811.evenColumn,ThirdSourceTensorR2C5Actual811.oddColumn,b31,b47,b48,h00,h01,h10,h11]
    · have h00 : coreWeight 0 v N Y Z 16 9 = 0 :=
        ThirdSourceTensorTopFamilySupport811.actual_core_family_off 0 3 0 9 v N Y Z (by decide)
      have h01 : coreWeight 0 v N Y Z 17 9 = 0 :=
        ThirdSourceTensorTopFamilySupport811.actual_core_family_off 0 3 1 9 v N Y Z (by decide)
      have h10 : coreWeight 1 v N Y Z 16 9 = 0 :=
        ThirdSourceTensorTopFamilySupport811.actual_core_family_off 1 3 0 9 v N Y Z (by decide)
      have h11 : coreWeight 1 v N Y Z 17 9 = 0 :=
        ThirdSourceTensorTopFamilySupport811.actual_core_family_off 1 3 1 9 v N Y Z (by decide)
      simp [combinedRow,targetRow,ThirdSourceTensorR2C4Actual811.familyColumn,ThirdSourceTensorR2C4Actual811.familySelected1,ThirdSourceTensorR2C4Actual811.familySelected2,ThirdSourceTensorR2C5Actual811.selectedRow,ThirdSourceTensorR2C5Actual811.evenColumn,ThirdSourceTensorR2C5Actual811.oddColumn,b31,b47,b48,h00,h01,h10,h11]
    · have h00 : coreWeight 0 v N Y Z 16 10 = 0 :=
        ThirdSourceTensorTopFamilySupport811.actual_core_family_off 0 3 0 10 v N Y Z (by decide)
      have h01 : coreWeight 0 v N Y Z 17 10 = 0 :=
        ThirdSourceTensorTopFamilySupport811.actual_core_family_off 0 3 1 10 v N Y Z (by decide)
      have h10 : coreWeight 1 v N Y Z 16 10 = 0 :=
        ThirdSourceTensorTopFamilySupport811.actual_core_family_off 1 3 0 10 v N Y Z (by decide)
      have h11 : coreWeight 1 v N Y Z 17 10 = 0 :=
        ThirdSourceTensorTopFamilySupport811.actual_core_family_off 1 3 1 10 v N Y Z (by decide)
      simp [combinedRow,targetRow,ThirdSourceTensorR2C4Actual811.familyColumn,ThirdSourceTensorR2C4Actual811.familySelected1,ThirdSourceTensorR2C4Actual811.familySelected2,ThirdSourceTensorR2C5Actual811.selectedRow,ThirdSourceTensorR2C5Actual811.evenColumn,ThirdSourceTensorR2C5Actual811.oddColumn,b31,b47,b48,h00,h01,h10,h11]
    · have h00 : coreWeight 0 v N Y Z 16 11 = 0 :=
        ThirdSourceTensorTopFamilySupport811.actual_core_family_off 0 3 0 11 v N Y Z (by decide)
      have h01 : coreWeight 0 v N Y Z 17 11 = 0 :=
        ThirdSourceTensorTopFamilySupport811.actual_core_family_off 0 3 1 11 v N Y Z (by decide)
      have h10 : coreWeight 1 v N Y Z 16 11 = 0 :=
        ThirdSourceTensorTopFamilySupport811.actual_core_family_off 1 3 0 11 v N Y Z (by decide)
      have h11 : coreWeight 1 v N Y Z 17 11 = 0 :=
        ThirdSourceTensorTopFamilySupport811.actual_core_family_off 1 3 1 11 v N Y Z (by decide)
      simp [combinedRow,targetRow,ThirdSourceTensorR2C4Actual811.familyColumn,ThirdSourceTensorR2C4Actual811.familySelected1,ThirdSourceTensorR2C4Actual811.familySelected2,ThirdSourceTensorR2C5Actual811.selectedRow,ThirdSourceTensorR2C5Actual811.evenColumn,ThirdSourceTensorR2C5Actual811.oddColumn,b31,b47,b48,h00,h01,h10,h11]
    · have h00 : coreWeight 0 v N Y Z 16 12 = 0 :=
        ThirdSourceTensorTopFamilySupport811.actual_core_family_off 0 3 0 12 v N Y Z (by decide)
      have h01 : coreWeight 0 v N Y Z 17 12 = 0 :=
        ThirdSourceTensorTopFamilySupport811.actual_core_family_off 0 3 1 12 v N Y Z (by decide)
      have h10 : coreWeight 1 v N Y Z 16 12 = 0 :=
        ThirdSourceTensorTopFamilySupport811.actual_core_family_off 1 3 0 12 v N Y Z (by decide)
      have h11 : coreWeight 1 v N Y Z 17 12 = 0 :=
        ThirdSourceTensorTopFamilySupport811.actual_core_family_off 1 3 1 12 v N Y Z (by decide)
      simp [combinedRow,targetRow,ThirdSourceTensorR2C4Actual811.familyColumn,ThirdSourceTensorR2C4Actual811.familySelected1,ThirdSourceTensorR2C4Actual811.familySelected2,ThirdSourceTensorR2C5Actual811.selectedRow,ThirdSourceTensorR2C5Actual811.evenColumn,ThirdSourceTensorR2C5Actual811.oddColumn,b31,b47,b48,h00,h01,h10,h11]
    · have h00 : coreWeight 0 v N Y Z 16 13 = 0 :=
        ThirdSourceTensorTopFamilySupport811.actual_core_family_off 0 3 0 13 v N Y Z (by decide)
      have h01 : coreWeight 0 v N Y Z 17 13 = 0 :=
        ThirdSourceTensorTopFamilySupport811.actual_core_family_off 0 3 1 13 v N Y Z (by decide)
      have h10 : coreWeight 1 v N Y Z 16 13 = 0 :=
        ThirdSourceTensorTopFamilySupport811.actual_core_family_off 1 3 0 13 v N Y Z (by decide)
      have h11 : coreWeight 1 v N Y Z 17 13 = 0 :=
        ThirdSourceTensorTopFamilySupport811.actual_core_family_off 1 3 1 13 v N Y Z (by decide)
      simp [combinedRow,targetRow,ThirdSourceTensorR2C4Actual811.familyColumn,ThirdSourceTensorR2C4Actual811.familySelected1,ThirdSourceTensorR2C4Actual811.familySelected2,ThirdSourceTensorR2C5Actual811.selectedRow,ThirdSourceTensorR2C5Actual811.evenColumn,ThirdSourceTensorR2C5Actual811.oddColumn,b31,b47,b48,h00,h01,h10,h11]
    · have h00 : coreWeight 0 v N Y Z 16 14 = 0 :=
        ThirdSourceTensorTopFamilySupport811.actual_core_family_off 0 3 0 14 v N Y Z (by decide)
      have h01 : coreWeight 0 v N Y Z 17 14 = 0 :=
        ThirdSourceTensorTopFamilySupport811.actual_core_family_off 0 3 1 14 v N Y Z (by decide)
      have h10 : coreWeight 1 v N Y Z 16 14 = 0 :=
        ThirdSourceTensorTopFamilySupport811.actual_core_family_off 1 3 0 14 v N Y Z (by decide)
      have h11 : coreWeight 1 v N Y Z 17 14 = 0 :=
        ThirdSourceTensorTopFamilySupport811.actual_core_family_off 1 3 1 14 v N Y Z (by decide)
      simp [combinedRow,targetRow,ThirdSourceTensorR2C4Actual811.familyColumn,ThirdSourceTensorR2C4Actual811.familySelected1,ThirdSourceTensorR2C4Actual811.familySelected2,ThirdSourceTensorR2C5Actual811.selectedRow,ThirdSourceTensorR2C5Actual811.evenColumn,ThirdSourceTensorR2C5Actual811.oddColumn,b31,b47,b48,h00,h01,h10,h11]
    · have h00 : coreWeight 0 v N Y Z 16 15 = 0 :=
        ThirdSourceTensorTopFamilySupport811.actual_core_family_off 0 3 0 15 v N Y Z (by decide)
      have h01 : coreWeight 0 v N Y Z 17 15 = 0 :=
        ThirdSourceTensorTopFamilySupport811.actual_core_family_off 0 3 1 15 v N Y Z (by decide)
      have h10 : coreWeight 1 v N Y Z 16 15 = 0 :=
        ThirdSourceTensorTopFamilySupport811.actual_core_family_off 1 3 0 15 v N Y Z (by decide)
      have h11 : coreWeight 1 v N Y Z 17 15 = 0 :=
        ThirdSourceTensorTopFamilySupport811.actual_core_family_off 1 3 1 15 v N Y Z (by decide)
      simp [combinedRow,targetRow,ThirdSourceTensorR2C4Actual811.familyColumn,ThirdSourceTensorR2C4Actual811.familySelected1,ThirdSourceTensorR2C4Actual811.familySelected2,ThirdSourceTensorR2C5Actual811.selectedRow,ThirdSourceTensorR2C5Actual811.evenColumn,ThirdSourceTensorR2C5Actual811.oddColumn,b31,b47,b48,h00,h01,h10,h11]
    · simpa [combinedRow,targetRow,ThirdSourceTensorR2C4Actual811.familyColumn,ThirdSourceTensorR2C4Actual811.familySelected1,ThirdSourceTensorR2C4Actual811.familySelected2,ThirdSourceTensorR2C5Actual811.selectedRow,ThirdSourceTensorR2C5Actual811.evenColumn,ThirdSourceTensorR2C5Actual811.oddColumn,h0,h1,b31,b47,b48,E,O] using
        ThirdSourceTensorR2C4Actual811.actual_sixfold_balance 3 v N Y Z hOuter hMoment hY hProjection.frame
    · simpa [combinedRow,targetRow,ThirdSourceTensorR2C4Actual811.familyColumn,ThirdSourceTensorR2C4Actual811.familySelected1,ThirdSourceTensorR2C4Actual811.familySelected2,ThirdSourceTensorR2C5Actual811.selectedRow,ThirdSourceTensorR2C5Actual811.evenColumn,ThirdSourceTensorR2C5Actual811.oddColumn,linear_even_binding,zero_even_binding,b31,b47,b48] using
        ThirdSourceTensorR2C5Actual811.actual_sixfold_balance 3 v N Y Z hOuter hMoment hY hProjection
    · have h00 : coreWeight 0 v N Y Z 16 18 = 0 :=
        ThirdSourceTensorTopFamilySupport811.actual_core_family_off 0 3 0 18 v N Y Z (by decide)
      have h01 : coreWeight 0 v N Y Z 17 18 = 0 :=
        ThirdSourceTensorTopFamilySupport811.actual_core_family_off 0 3 1 18 v N Y Z (by decide)
      have h10 : coreWeight 1 v N Y Z 16 18 = 0 :=
        ThirdSourceTensorTopFamilySupport811.actual_core_family_off 1 3 0 18 v N Y Z (by decide)
      have h11 : coreWeight 1 v N Y Z 17 18 = 0 :=
        ThirdSourceTensorTopFamilySupport811.actual_core_family_off 1 3 1 18 v N Y Z (by decide)
      simp [combinedRow,targetRow,ThirdSourceTensorR2C4Actual811.familyColumn,ThirdSourceTensorR2C4Actual811.familySelected1,ThirdSourceTensorR2C4Actual811.familySelected2,ThirdSourceTensorR2C5Actual811.selectedRow,ThirdSourceTensorR2C5Actual811.evenColumn,ThirdSourceTensorR2C5Actual811.oddColumn,b31,b47,b48,h00,h01,h10,h11]
    · have h00 : coreWeight 0 v N Y Z 16 19 = 0 :=
        ThirdSourceTensorTopFamilySupport811.actual_core_family_off 0 3 0 19 v N Y Z (by decide)
      have h01 : coreWeight 0 v N Y Z 17 19 = 0 :=
        ThirdSourceTensorTopFamilySupport811.actual_core_family_off 0 3 1 19 v N Y Z (by decide)
      have h10 : coreWeight 1 v N Y Z 16 19 = 0 :=
        ThirdSourceTensorTopFamilySupport811.actual_core_family_off 1 3 0 19 v N Y Z (by decide)
      have h11 : coreWeight 1 v N Y Z 17 19 = 0 :=
        ThirdSourceTensorTopFamilySupport811.actual_core_family_off 1 3 1 19 v N Y Z (by decide)
      simp [combinedRow,targetRow,ThirdSourceTensorR2C4Actual811.familyColumn,ThirdSourceTensorR2C4Actual811.familySelected1,ThirdSourceTensorR2C4Actual811.familySelected2,ThirdSourceTensorR2C5Actual811.selectedRow,ThirdSourceTensorR2C5Actual811.evenColumn,ThirdSourceTensorR2C5Actual811.oddColumn,b31,b47,b48,h00,h01,h10,h11]
    · have h00 : coreWeight 0 v N Y Z 16 20 = 0 :=
        ThirdSourceTensorTopFamilySupport811.actual_core_family_off 0 3 0 20 v N Y Z (by decide)
      have h01 : coreWeight 0 v N Y Z 17 20 = 0 :=
        ThirdSourceTensorTopFamilySupport811.actual_core_family_off 0 3 1 20 v N Y Z (by decide)
      have h10 : coreWeight 1 v N Y Z 16 20 = 0 :=
        ThirdSourceTensorTopFamilySupport811.actual_core_family_off 1 3 0 20 v N Y Z (by decide)
      have h11 : coreWeight 1 v N Y Z 17 20 = 0 :=
        ThirdSourceTensorTopFamilySupport811.actual_core_family_off 1 3 1 20 v N Y Z (by decide)
      simp [combinedRow,targetRow,ThirdSourceTensorR2C4Actual811.familyColumn,ThirdSourceTensorR2C4Actual811.familySelected1,ThirdSourceTensorR2C4Actual811.familySelected2,ThirdSourceTensorR2C5Actual811.selectedRow,ThirdSourceTensorR2C5Actual811.evenColumn,ThirdSourceTensorR2C5Actual811.oddColumn,b31,b47,b48,h00,h01,h10,h11]
    · have h00 : coreWeight 0 v N Y Z 16 21 = 0 :=
        ThirdSourceTensorTopFamilySupport811.actual_core_family_off 0 3 0 21 v N Y Z (by decide)
      have h01 : coreWeight 0 v N Y Z 17 21 = 0 :=
        ThirdSourceTensorTopFamilySupport811.actual_core_family_off 0 3 1 21 v N Y Z (by decide)
      have h10 : coreWeight 1 v N Y Z 16 21 = 0 :=
        ThirdSourceTensorTopFamilySupport811.actual_core_family_off 1 3 0 21 v N Y Z (by decide)
      have h11 : coreWeight 1 v N Y Z 17 21 = 0 :=
        ThirdSourceTensorTopFamilySupport811.actual_core_family_off 1 3 1 21 v N Y Z (by decide)
      simp [combinedRow,targetRow,ThirdSourceTensorR2C4Actual811.familyColumn,ThirdSourceTensorR2C4Actual811.familySelected1,ThirdSourceTensorR2C4Actual811.familySelected2,ThirdSourceTensorR2C5Actual811.selectedRow,ThirdSourceTensorR2C5Actual811.evenColumn,ThirdSourceTensorR2C5Actual811.oddColumn,b31,b47,b48,h00,h01,h10,h11]
  · have h0 : coreWeight 0 v N Y Z 19 18 = 0 := coreWeight_lower_leaf_zero 0 v N Y Z 19 18 (by decide) (by decide)
    have h1 : coreWeight 1 v N Y Z 19 18 = 0 := coreWeight_lower_leaf_zero 1 v N Y Z 19 18 (by decide) (by decide)
    have b31 : coreSelected v N Y 41 = fun s => if s=18 then ThirdSourceMoments811.literalShape v N Y 2 else 0 := by rfl
    have b47 : coreSelected v N Y 61 = fun s => if s=18 then ThirdSourceMoments811.literalShape v N Y 3 else 0 := by rfl
    have b48 : coreSelected v N Y 62 = fun s => if s=19 then ThirdSourceMoments811.literalShape v N Y 3 else 0 := by rfl
    funext s
    fin_cases s
    · have h00 : coreWeight 0 v N Y Z 18 0 = 0 :=
        ThirdSourceTensorTopFamilySupport811.actual_core_family_off 0 4 0 0 v N Y Z (by decide)
      have h01 : coreWeight 0 v N Y Z 19 0 = 0 :=
        ThirdSourceTensorTopFamilySupport811.actual_core_family_off 0 4 1 0 v N Y Z (by decide)
      have h10 : coreWeight 1 v N Y Z 18 0 = 0 :=
        ThirdSourceTensorTopFamilySupport811.actual_core_family_off 1 4 0 0 v N Y Z (by decide)
      have h11 : coreWeight 1 v N Y Z 19 0 = 0 :=
        ThirdSourceTensorTopFamilySupport811.actual_core_family_off 1 4 1 0 v N Y Z (by decide)
      simp [combinedRow,targetRow,ThirdSourceTensorR2C4Actual811.familyColumn,ThirdSourceTensorR2C4Actual811.familySelected1,ThirdSourceTensorR2C4Actual811.familySelected2,ThirdSourceTensorR2C5Actual811.selectedRow,ThirdSourceTensorR2C5Actual811.evenColumn,ThirdSourceTensorR2C5Actual811.oddColumn,b31,b47,b48,h00,h01,h10,h11]
    · have h00 : coreWeight 0 v N Y Z 18 1 = 0 :=
        ThirdSourceTensorTopFamilySupport811.actual_core_family_off 0 4 0 1 v N Y Z (by decide)
      have h01 : coreWeight 0 v N Y Z 19 1 = 0 :=
        ThirdSourceTensorTopFamilySupport811.actual_core_family_off 0 4 1 1 v N Y Z (by decide)
      have h10 : coreWeight 1 v N Y Z 18 1 = 0 :=
        ThirdSourceTensorTopFamilySupport811.actual_core_family_off 1 4 0 1 v N Y Z (by decide)
      have h11 : coreWeight 1 v N Y Z 19 1 = 0 :=
        ThirdSourceTensorTopFamilySupport811.actual_core_family_off 1 4 1 1 v N Y Z (by decide)
      simp [combinedRow,targetRow,ThirdSourceTensorR2C4Actual811.familyColumn,ThirdSourceTensorR2C4Actual811.familySelected1,ThirdSourceTensorR2C4Actual811.familySelected2,ThirdSourceTensorR2C5Actual811.selectedRow,ThirdSourceTensorR2C5Actual811.evenColumn,ThirdSourceTensorR2C5Actual811.oddColumn,b31,b47,b48,h00,h01,h10,h11]
    · have h00 : coreWeight 0 v N Y Z 18 2 = 0 :=
        ThirdSourceTensorTopFamilySupport811.actual_core_family_off 0 4 0 2 v N Y Z (by decide)
      have h01 : coreWeight 0 v N Y Z 19 2 = 0 :=
        ThirdSourceTensorTopFamilySupport811.actual_core_family_off 0 4 1 2 v N Y Z (by decide)
      have h10 : coreWeight 1 v N Y Z 18 2 = 0 :=
        ThirdSourceTensorTopFamilySupport811.actual_core_family_off 1 4 0 2 v N Y Z (by decide)
      have h11 : coreWeight 1 v N Y Z 19 2 = 0 :=
        ThirdSourceTensorTopFamilySupport811.actual_core_family_off 1 4 1 2 v N Y Z (by decide)
      simp [combinedRow,targetRow,ThirdSourceTensorR2C4Actual811.familyColumn,ThirdSourceTensorR2C4Actual811.familySelected1,ThirdSourceTensorR2C4Actual811.familySelected2,ThirdSourceTensorR2C5Actual811.selectedRow,ThirdSourceTensorR2C5Actual811.evenColumn,ThirdSourceTensorR2C5Actual811.oddColumn,b31,b47,b48,h00,h01,h10,h11]
    · have h00 : coreWeight 0 v N Y Z 18 3 = 0 :=
        ThirdSourceTensorTopFamilySupport811.actual_core_family_off 0 4 0 3 v N Y Z (by decide)
      have h01 : coreWeight 0 v N Y Z 19 3 = 0 :=
        ThirdSourceTensorTopFamilySupport811.actual_core_family_off 0 4 1 3 v N Y Z (by decide)
      have h10 : coreWeight 1 v N Y Z 18 3 = 0 :=
        ThirdSourceTensorTopFamilySupport811.actual_core_family_off 1 4 0 3 v N Y Z (by decide)
      have h11 : coreWeight 1 v N Y Z 19 3 = 0 :=
        ThirdSourceTensorTopFamilySupport811.actual_core_family_off 1 4 1 3 v N Y Z (by decide)
      simp [combinedRow,targetRow,ThirdSourceTensorR2C4Actual811.familyColumn,ThirdSourceTensorR2C4Actual811.familySelected1,ThirdSourceTensorR2C4Actual811.familySelected2,ThirdSourceTensorR2C5Actual811.selectedRow,ThirdSourceTensorR2C5Actual811.evenColumn,ThirdSourceTensorR2C5Actual811.oddColumn,b31,b47,b48,h00,h01,h10,h11]
    · have h00 : coreWeight 0 v N Y Z 18 4 = 0 :=
        ThirdSourceTensorTopFamilySupport811.actual_core_family_off 0 4 0 4 v N Y Z (by decide)
      have h01 : coreWeight 0 v N Y Z 19 4 = 0 :=
        ThirdSourceTensorTopFamilySupport811.actual_core_family_off 0 4 1 4 v N Y Z (by decide)
      have h10 : coreWeight 1 v N Y Z 18 4 = 0 :=
        ThirdSourceTensorTopFamilySupport811.actual_core_family_off 1 4 0 4 v N Y Z (by decide)
      have h11 : coreWeight 1 v N Y Z 19 4 = 0 :=
        ThirdSourceTensorTopFamilySupport811.actual_core_family_off 1 4 1 4 v N Y Z (by decide)
      simp [combinedRow,targetRow,ThirdSourceTensorR2C4Actual811.familyColumn,ThirdSourceTensorR2C4Actual811.familySelected1,ThirdSourceTensorR2C4Actual811.familySelected2,ThirdSourceTensorR2C5Actual811.selectedRow,ThirdSourceTensorR2C5Actual811.evenColumn,ThirdSourceTensorR2C5Actual811.oddColumn,b31,b47,b48,h00,h01,h10,h11]
    · have h00 : coreWeight 0 v N Y Z 18 5 = 0 :=
        ThirdSourceTensorTopFamilySupport811.actual_core_family_off 0 4 0 5 v N Y Z (by decide)
      have h01 : coreWeight 0 v N Y Z 19 5 = 0 :=
        ThirdSourceTensorTopFamilySupport811.actual_core_family_off 0 4 1 5 v N Y Z (by decide)
      have h10 : coreWeight 1 v N Y Z 18 5 = 0 :=
        ThirdSourceTensorTopFamilySupport811.actual_core_family_off 1 4 0 5 v N Y Z (by decide)
      have h11 : coreWeight 1 v N Y Z 19 5 = 0 :=
        ThirdSourceTensorTopFamilySupport811.actual_core_family_off 1 4 1 5 v N Y Z (by decide)
      simp [combinedRow,targetRow,ThirdSourceTensorR2C4Actual811.familyColumn,ThirdSourceTensorR2C4Actual811.familySelected1,ThirdSourceTensorR2C4Actual811.familySelected2,ThirdSourceTensorR2C5Actual811.selectedRow,ThirdSourceTensorR2C5Actual811.evenColumn,ThirdSourceTensorR2C5Actual811.oddColumn,b31,b47,b48,h00,h01,h10,h11]
    · have h00 : coreWeight 0 v N Y Z 18 6 = 0 :=
        ThirdSourceTensorTopFamilySupport811.actual_core_family_off 0 4 0 6 v N Y Z (by decide)
      have h01 : coreWeight 0 v N Y Z 19 6 = 0 :=
        ThirdSourceTensorTopFamilySupport811.actual_core_family_off 0 4 1 6 v N Y Z (by decide)
      have h10 : coreWeight 1 v N Y Z 18 6 = 0 :=
        ThirdSourceTensorTopFamilySupport811.actual_core_family_off 1 4 0 6 v N Y Z (by decide)
      have h11 : coreWeight 1 v N Y Z 19 6 = 0 :=
        ThirdSourceTensorTopFamilySupport811.actual_core_family_off 1 4 1 6 v N Y Z (by decide)
      simp [combinedRow,targetRow,ThirdSourceTensorR2C4Actual811.familyColumn,ThirdSourceTensorR2C4Actual811.familySelected1,ThirdSourceTensorR2C4Actual811.familySelected2,ThirdSourceTensorR2C5Actual811.selectedRow,ThirdSourceTensorR2C5Actual811.evenColumn,ThirdSourceTensorR2C5Actual811.oddColumn,b31,b47,b48,h00,h01,h10,h11]
    · have h00 : coreWeight 0 v N Y Z 18 7 = 0 :=
        ThirdSourceTensorTopFamilySupport811.actual_core_family_off 0 4 0 7 v N Y Z (by decide)
      have h01 : coreWeight 0 v N Y Z 19 7 = 0 :=
        ThirdSourceTensorTopFamilySupport811.actual_core_family_off 0 4 1 7 v N Y Z (by decide)
      have h10 : coreWeight 1 v N Y Z 18 7 = 0 :=
        ThirdSourceTensorTopFamilySupport811.actual_core_family_off 1 4 0 7 v N Y Z (by decide)
      have h11 : coreWeight 1 v N Y Z 19 7 = 0 :=
        ThirdSourceTensorTopFamilySupport811.actual_core_family_off 1 4 1 7 v N Y Z (by decide)
      simp [combinedRow,targetRow,ThirdSourceTensorR2C4Actual811.familyColumn,ThirdSourceTensorR2C4Actual811.familySelected1,ThirdSourceTensorR2C4Actual811.familySelected2,ThirdSourceTensorR2C5Actual811.selectedRow,ThirdSourceTensorR2C5Actual811.evenColumn,ThirdSourceTensorR2C5Actual811.oddColumn,b31,b47,b48,h00,h01,h10,h11]
    · have h00 : coreWeight 0 v N Y Z 18 8 = 0 :=
        ThirdSourceTensorTopFamilySupport811.actual_core_family_off 0 4 0 8 v N Y Z (by decide)
      have h01 : coreWeight 0 v N Y Z 19 8 = 0 :=
        ThirdSourceTensorTopFamilySupport811.actual_core_family_off 0 4 1 8 v N Y Z (by decide)
      have h10 : coreWeight 1 v N Y Z 18 8 = 0 :=
        ThirdSourceTensorTopFamilySupport811.actual_core_family_off 1 4 0 8 v N Y Z (by decide)
      have h11 : coreWeight 1 v N Y Z 19 8 = 0 :=
        ThirdSourceTensorTopFamilySupport811.actual_core_family_off 1 4 1 8 v N Y Z (by decide)
      simp [combinedRow,targetRow,ThirdSourceTensorR2C4Actual811.familyColumn,ThirdSourceTensorR2C4Actual811.familySelected1,ThirdSourceTensorR2C4Actual811.familySelected2,ThirdSourceTensorR2C5Actual811.selectedRow,ThirdSourceTensorR2C5Actual811.evenColumn,ThirdSourceTensorR2C5Actual811.oddColumn,b31,b47,b48,h00,h01,h10,h11]
    · have h00 : coreWeight 0 v N Y Z 18 9 = 0 :=
        ThirdSourceTensorTopFamilySupport811.actual_core_family_off 0 4 0 9 v N Y Z (by decide)
      have h01 : coreWeight 0 v N Y Z 19 9 = 0 :=
        ThirdSourceTensorTopFamilySupport811.actual_core_family_off 0 4 1 9 v N Y Z (by decide)
      have h10 : coreWeight 1 v N Y Z 18 9 = 0 :=
        ThirdSourceTensorTopFamilySupport811.actual_core_family_off 1 4 0 9 v N Y Z (by decide)
      have h11 : coreWeight 1 v N Y Z 19 9 = 0 :=
        ThirdSourceTensorTopFamilySupport811.actual_core_family_off 1 4 1 9 v N Y Z (by decide)
      simp [combinedRow,targetRow,ThirdSourceTensorR2C4Actual811.familyColumn,ThirdSourceTensorR2C4Actual811.familySelected1,ThirdSourceTensorR2C4Actual811.familySelected2,ThirdSourceTensorR2C5Actual811.selectedRow,ThirdSourceTensorR2C5Actual811.evenColumn,ThirdSourceTensorR2C5Actual811.oddColumn,b31,b47,b48,h00,h01,h10,h11]
    · have h00 : coreWeight 0 v N Y Z 18 10 = 0 :=
        ThirdSourceTensorTopFamilySupport811.actual_core_family_off 0 4 0 10 v N Y Z (by decide)
      have h01 : coreWeight 0 v N Y Z 19 10 = 0 :=
        ThirdSourceTensorTopFamilySupport811.actual_core_family_off 0 4 1 10 v N Y Z (by decide)
      have h10 : coreWeight 1 v N Y Z 18 10 = 0 :=
        ThirdSourceTensorTopFamilySupport811.actual_core_family_off 1 4 0 10 v N Y Z (by decide)
      have h11 : coreWeight 1 v N Y Z 19 10 = 0 :=
        ThirdSourceTensorTopFamilySupport811.actual_core_family_off 1 4 1 10 v N Y Z (by decide)
      simp [combinedRow,targetRow,ThirdSourceTensorR2C4Actual811.familyColumn,ThirdSourceTensorR2C4Actual811.familySelected1,ThirdSourceTensorR2C4Actual811.familySelected2,ThirdSourceTensorR2C5Actual811.selectedRow,ThirdSourceTensorR2C5Actual811.evenColumn,ThirdSourceTensorR2C5Actual811.oddColumn,b31,b47,b48,h00,h01,h10,h11]
    · have h00 : coreWeight 0 v N Y Z 18 11 = 0 :=
        ThirdSourceTensorTopFamilySupport811.actual_core_family_off 0 4 0 11 v N Y Z (by decide)
      have h01 : coreWeight 0 v N Y Z 19 11 = 0 :=
        ThirdSourceTensorTopFamilySupport811.actual_core_family_off 0 4 1 11 v N Y Z (by decide)
      have h10 : coreWeight 1 v N Y Z 18 11 = 0 :=
        ThirdSourceTensorTopFamilySupport811.actual_core_family_off 1 4 0 11 v N Y Z (by decide)
      have h11 : coreWeight 1 v N Y Z 19 11 = 0 :=
        ThirdSourceTensorTopFamilySupport811.actual_core_family_off 1 4 1 11 v N Y Z (by decide)
      simp [combinedRow,targetRow,ThirdSourceTensorR2C4Actual811.familyColumn,ThirdSourceTensorR2C4Actual811.familySelected1,ThirdSourceTensorR2C4Actual811.familySelected2,ThirdSourceTensorR2C5Actual811.selectedRow,ThirdSourceTensorR2C5Actual811.evenColumn,ThirdSourceTensorR2C5Actual811.oddColumn,b31,b47,b48,h00,h01,h10,h11]
    · have h00 : coreWeight 0 v N Y Z 18 12 = 0 :=
        ThirdSourceTensorTopFamilySupport811.actual_core_family_off 0 4 0 12 v N Y Z (by decide)
      have h01 : coreWeight 0 v N Y Z 19 12 = 0 :=
        ThirdSourceTensorTopFamilySupport811.actual_core_family_off 0 4 1 12 v N Y Z (by decide)
      have h10 : coreWeight 1 v N Y Z 18 12 = 0 :=
        ThirdSourceTensorTopFamilySupport811.actual_core_family_off 1 4 0 12 v N Y Z (by decide)
      have h11 : coreWeight 1 v N Y Z 19 12 = 0 :=
        ThirdSourceTensorTopFamilySupport811.actual_core_family_off 1 4 1 12 v N Y Z (by decide)
      simp [combinedRow,targetRow,ThirdSourceTensorR2C4Actual811.familyColumn,ThirdSourceTensorR2C4Actual811.familySelected1,ThirdSourceTensorR2C4Actual811.familySelected2,ThirdSourceTensorR2C5Actual811.selectedRow,ThirdSourceTensorR2C5Actual811.evenColumn,ThirdSourceTensorR2C5Actual811.oddColumn,b31,b47,b48,h00,h01,h10,h11]
    · have h00 : coreWeight 0 v N Y Z 18 13 = 0 :=
        ThirdSourceTensorTopFamilySupport811.actual_core_family_off 0 4 0 13 v N Y Z (by decide)
      have h01 : coreWeight 0 v N Y Z 19 13 = 0 :=
        ThirdSourceTensorTopFamilySupport811.actual_core_family_off 0 4 1 13 v N Y Z (by decide)
      have h10 : coreWeight 1 v N Y Z 18 13 = 0 :=
        ThirdSourceTensorTopFamilySupport811.actual_core_family_off 1 4 0 13 v N Y Z (by decide)
      have h11 : coreWeight 1 v N Y Z 19 13 = 0 :=
        ThirdSourceTensorTopFamilySupport811.actual_core_family_off 1 4 1 13 v N Y Z (by decide)
      simp [combinedRow,targetRow,ThirdSourceTensorR2C4Actual811.familyColumn,ThirdSourceTensorR2C4Actual811.familySelected1,ThirdSourceTensorR2C4Actual811.familySelected2,ThirdSourceTensorR2C5Actual811.selectedRow,ThirdSourceTensorR2C5Actual811.evenColumn,ThirdSourceTensorR2C5Actual811.oddColumn,b31,b47,b48,h00,h01,h10,h11]
    · have h00 : coreWeight 0 v N Y Z 18 14 = 0 :=
        ThirdSourceTensorTopFamilySupport811.actual_core_family_off 0 4 0 14 v N Y Z (by decide)
      have h01 : coreWeight 0 v N Y Z 19 14 = 0 :=
        ThirdSourceTensorTopFamilySupport811.actual_core_family_off 0 4 1 14 v N Y Z (by decide)
      have h10 : coreWeight 1 v N Y Z 18 14 = 0 :=
        ThirdSourceTensorTopFamilySupport811.actual_core_family_off 1 4 0 14 v N Y Z (by decide)
      have h11 : coreWeight 1 v N Y Z 19 14 = 0 :=
        ThirdSourceTensorTopFamilySupport811.actual_core_family_off 1 4 1 14 v N Y Z (by decide)
      simp [combinedRow,targetRow,ThirdSourceTensorR2C4Actual811.familyColumn,ThirdSourceTensorR2C4Actual811.familySelected1,ThirdSourceTensorR2C4Actual811.familySelected2,ThirdSourceTensorR2C5Actual811.selectedRow,ThirdSourceTensorR2C5Actual811.evenColumn,ThirdSourceTensorR2C5Actual811.oddColumn,b31,b47,b48,h00,h01,h10,h11]
    · have h00 : coreWeight 0 v N Y Z 18 15 = 0 :=
        ThirdSourceTensorTopFamilySupport811.actual_core_family_off 0 4 0 15 v N Y Z (by decide)
      have h01 : coreWeight 0 v N Y Z 19 15 = 0 :=
        ThirdSourceTensorTopFamilySupport811.actual_core_family_off 0 4 1 15 v N Y Z (by decide)
      have h10 : coreWeight 1 v N Y Z 18 15 = 0 :=
        ThirdSourceTensorTopFamilySupport811.actual_core_family_off 1 4 0 15 v N Y Z (by decide)
      have h11 : coreWeight 1 v N Y Z 19 15 = 0 :=
        ThirdSourceTensorTopFamilySupport811.actual_core_family_off 1 4 1 15 v N Y Z (by decide)
      simp [combinedRow,targetRow,ThirdSourceTensorR2C4Actual811.familyColumn,ThirdSourceTensorR2C4Actual811.familySelected1,ThirdSourceTensorR2C4Actual811.familySelected2,ThirdSourceTensorR2C5Actual811.selectedRow,ThirdSourceTensorR2C5Actual811.evenColumn,ThirdSourceTensorR2C5Actual811.oddColumn,b31,b47,b48,h00,h01,h10,h11]
    · have h00 : coreWeight 0 v N Y Z 18 16 = 0 :=
        ThirdSourceTensorTopFamilySupport811.actual_core_family_off 0 4 0 16 v N Y Z (by decide)
      have h01 : coreWeight 0 v N Y Z 19 16 = 0 :=
        ThirdSourceTensorTopFamilySupport811.actual_core_family_off 0 4 1 16 v N Y Z (by decide)
      have h10 : coreWeight 1 v N Y Z 18 16 = 0 :=
        ThirdSourceTensorTopFamilySupport811.actual_core_family_off 1 4 0 16 v N Y Z (by decide)
      have h11 : coreWeight 1 v N Y Z 19 16 = 0 :=
        ThirdSourceTensorTopFamilySupport811.actual_core_family_off 1 4 1 16 v N Y Z (by decide)
      simp [combinedRow,targetRow,ThirdSourceTensorR2C4Actual811.familyColumn,ThirdSourceTensorR2C4Actual811.familySelected1,ThirdSourceTensorR2C4Actual811.familySelected2,ThirdSourceTensorR2C5Actual811.selectedRow,ThirdSourceTensorR2C5Actual811.evenColumn,ThirdSourceTensorR2C5Actual811.oddColumn,b31,b47,b48,h00,h01,h10,h11]
    · have h00 : coreWeight 0 v N Y Z 18 17 = 0 :=
        ThirdSourceTensorTopFamilySupport811.actual_core_family_off 0 4 0 17 v N Y Z (by decide)
      have h01 : coreWeight 0 v N Y Z 19 17 = 0 :=
        ThirdSourceTensorTopFamilySupport811.actual_core_family_off 0 4 1 17 v N Y Z (by decide)
      have h10 : coreWeight 1 v N Y Z 18 17 = 0 :=
        ThirdSourceTensorTopFamilySupport811.actual_core_family_off 1 4 0 17 v N Y Z (by decide)
      have h11 : coreWeight 1 v N Y Z 19 17 = 0 :=
        ThirdSourceTensorTopFamilySupport811.actual_core_family_off 1 4 1 17 v N Y Z (by decide)
      simp [combinedRow,targetRow,ThirdSourceTensorR2C4Actual811.familyColumn,ThirdSourceTensorR2C4Actual811.familySelected1,ThirdSourceTensorR2C4Actual811.familySelected2,ThirdSourceTensorR2C5Actual811.selectedRow,ThirdSourceTensorR2C5Actual811.evenColumn,ThirdSourceTensorR2C5Actual811.oddColumn,b31,b47,b48,h00,h01,h10,h11]
    · simpa [combinedRow,targetRow,ThirdSourceTensorR2C4Actual811.familyColumn,ThirdSourceTensorR2C4Actual811.familySelected1,ThirdSourceTensorR2C4Actual811.familySelected2,ThirdSourceTensorR2C5Actual811.selectedRow,ThirdSourceTensorR2C5Actual811.evenColumn,ThirdSourceTensorR2C5Actual811.oddColumn,h0,h1,b31,b47,b48,E,O] using
        ThirdSourceTensorR2C4Actual811.actual_sixfold_balance 4 v N Y Z hOuter hMoment hY hProjection.frame
    · simpa [combinedRow,targetRow,ThirdSourceTensorR2C4Actual811.familyColumn,ThirdSourceTensorR2C4Actual811.familySelected1,ThirdSourceTensorR2C4Actual811.familySelected2,ThirdSourceTensorR2C5Actual811.selectedRow,ThirdSourceTensorR2C5Actual811.evenColumn,ThirdSourceTensorR2C5Actual811.oddColumn,linear_even_binding,zero_even_binding,b31,b47,b48] using
        ThirdSourceTensorR2C5Actual811.actual_sixfold_balance 4 v N Y Z hOuter hMoment hY hProjection
    · have h00 : coreWeight 0 v N Y Z 18 20 = 0 :=
        ThirdSourceTensorTopFamilySupport811.actual_core_family_off 0 4 0 20 v N Y Z (by decide)
      have h01 : coreWeight 0 v N Y Z 19 20 = 0 :=
        ThirdSourceTensorTopFamilySupport811.actual_core_family_off 0 4 1 20 v N Y Z (by decide)
      have h10 : coreWeight 1 v N Y Z 18 20 = 0 :=
        ThirdSourceTensorTopFamilySupport811.actual_core_family_off 1 4 0 20 v N Y Z (by decide)
      have h11 : coreWeight 1 v N Y Z 19 20 = 0 :=
        ThirdSourceTensorTopFamilySupport811.actual_core_family_off 1 4 1 20 v N Y Z (by decide)
      simp [combinedRow,targetRow,ThirdSourceTensorR2C4Actual811.familyColumn,ThirdSourceTensorR2C4Actual811.familySelected1,ThirdSourceTensorR2C4Actual811.familySelected2,ThirdSourceTensorR2C5Actual811.selectedRow,ThirdSourceTensorR2C5Actual811.evenColumn,ThirdSourceTensorR2C5Actual811.oddColumn,b31,b47,b48,h00,h01,h10,h11]
    · have h00 : coreWeight 0 v N Y Z 18 21 = 0 :=
        ThirdSourceTensorTopFamilySupport811.actual_core_family_off 0 4 0 21 v N Y Z (by decide)
      have h01 : coreWeight 0 v N Y Z 19 21 = 0 :=
        ThirdSourceTensorTopFamilySupport811.actual_core_family_off 0 4 1 21 v N Y Z (by decide)
      have h10 : coreWeight 1 v N Y Z 18 21 = 0 :=
        ThirdSourceTensorTopFamilySupport811.actual_core_family_off 1 4 0 21 v N Y Z (by decide)
      have h11 : coreWeight 1 v N Y Z 19 21 = 0 :=
        ThirdSourceTensorTopFamilySupport811.actual_core_family_off 1 4 1 21 v N Y Z (by decide)
      simp [combinedRow,targetRow,ThirdSourceTensorR2C4Actual811.familyColumn,ThirdSourceTensorR2C4Actual811.familySelected1,ThirdSourceTensorR2C4Actual811.familySelected2,ThirdSourceTensorR2C5Actual811.selectedRow,ThirdSourceTensorR2C5Actual811.evenColumn,ThirdSourceTensorR2C5Actual811.oddColumn,b31,b47,b48,h00,h01,h10,h11]
  · have h0 : coreWeight 0 v N Y Z 21 20 = 0 := coreWeight_lower_leaf_zero 0 v N Y Z 21 20 (by decide) (by decide)
    have h1 : coreWeight 1 v N Y Z 21 20 = 0 := coreWeight_lower_leaf_zero 1 v N Y Z 21 20 (by decide) (by decide)
    have b31 : coreSelected v N Y 42 = fun s => if s=20 then ThirdSourceMoments811.literalShape v N Y 2 else 0 := by rfl
    have b47 : coreSelected v N Y 63 = fun s => if s=20 then ThirdSourceMoments811.literalShape v N Y 3 else 0 := by rfl
    have b48 : coreSelected v N Y 64 = fun s => if s=21 then ThirdSourceMoments811.literalShape v N Y 3 else 0 := by rfl
    funext s
    fin_cases s
    · have h00 : coreWeight 0 v N Y Z 20 0 = 0 :=
        ThirdSourceTensorTopFamilySupport811.actual_core_family_off 0 5 0 0 v N Y Z (by decide)
      have h01 : coreWeight 0 v N Y Z 21 0 = 0 :=
        ThirdSourceTensorTopFamilySupport811.actual_core_family_off 0 5 1 0 v N Y Z (by decide)
      have h10 : coreWeight 1 v N Y Z 20 0 = 0 :=
        ThirdSourceTensorTopFamilySupport811.actual_core_family_off 1 5 0 0 v N Y Z (by decide)
      have h11 : coreWeight 1 v N Y Z 21 0 = 0 :=
        ThirdSourceTensorTopFamilySupport811.actual_core_family_off 1 5 1 0 v N Y Z (by decide)
      simp [combinedRow,targetRow,ThirdSourceTensorR2C4Actual811.familyColumn,ThirdSourceTensorR2C4Actual811.familySelected1,ThirdSourceTensorR2C4Actual811.familySelected2,ThirdSourceTensorR2C5Actual811.selectedRow,ThirdSourceTensorR2C5Actual811.evenColumn,ThirdSourceTensorR2C5Actual811.oddColumn,b31,b47,b48,h00,h01,h10,h11]
    · have h00 : coreWeight 0 v N Y Z 20 1 = 0 :=
        ThirdSourceTensorTopFamilySupport811.actual_core_family_off 0 5 0 1 v N Y Z (by decide)
      have h01 : coreWeight 0 v N Y Z 21 1 = 0 :=
        ThirdSourceTensorTopFamilySupport811.actual_core_family_off 0 5 1 1 v N Y Z (by decide)
      have h10 : coreWeight 1 v N Y Z 20 1 = 0 :=
        ThirdSourceTensorTopFamilySupport811.actual_core_family_off 1 5 0 1 v N Y Z (by decide)
      have h11 : coreWeight 1 v N Y Z 21 1 = 0 :=
        ThirdSourceTensorTopFamilySupport811.actual_core_family_off 1 5 1 1 v N Y Z (by decide)
      simp [combinedRow,targetRow,ThirdSourceTensorR2C4Actual811.familyColumn,ThirdSourceTensorR2C4Actual811.familySelected1,ThirdSourceTensorR2C4Actual811.familySelected2,ThirdSourceTensorR2C5Actual811.selectedRow,ThirdSourceTensorR2C5Actual811.evenColumn,ThirdSourceTensorR2C5Actual811.oddColumn,b31,b47,b48,h00,h01,h10,h11]
    · have h00 : coreWeight 0 v N Y Z 20 2 = 0 :=
        ThirdSourceTensorTopFamilySupport811.actual_core_family_off 0 5 0 2 v N Y Z (by decide)
      have h01 : coreWeight 0 v N Y Z 21 2 = 0 :=
        ThirdSourceTensorTopFamilySupport811.actual_core_family_off 0 5 1 2 v N Y Z (by decide)
      have h10 : coreWeight 1 v N Y Z 20 2 = 0 :=
        ThirdSourceTensorTopFamilySupport811.actual_core_family_off 1 5 0 2 v N Y Z (by decide)
      have h11 : coreWeight 1 v N Y Z 21 2 = 0 :=
        ThirdSourceTensorTopFamilySupport811.actual_core_family_off 1 5 1 2 v N Y Z (by decide)
      simp [combinedRow,targetRow,ThirdSourceTensorR2C4Actual811.familyColumn,ThirdSourceTensorR2C4Actual811.familySelected1,ThirdSourceTensorR2C4Actual811.familySelected2,ThirdSourceTensorR2C5Actual811.selectedRow,ThirdSourceTensorR2C5Actual811.evenColumn,ThirdSourceTensorR2C5Actual811.oddColumn,b31,b47,b48,h00,h01,h10,h11]
    · have h00 : coreWeight 0 v N Y Z 20 3 = 0 :=
        ThirdSourceTensorTopFamilySupport811.actual_core_family_off 0 5 0 3 v N Y Z (by decide)
      have h01 : coreWeight 0 v N Y Z 21 3 = 0 :=
        ThirdSourceTensorTopFamilySupport811.actual_core_family_off 0 5 1 3 v N Y Z (by decide)
      have h10 : coreWeight 1 v N Y Z 20 3 = 0 :=
        ThirdSourceTensorTopFamilySupport811.actual_core_family_off 1 5 0 3 v N Y Z (by decide)
      have h11 : coreWeight 1 v N Y Z 21 3 = 0 :=
        ThirdSourceTensorTopFamilySupport811.actual_core_family_off 1 5 1 3 v N Y Z (by decide)
      simp [combinedRow,targetRow,ThirdSourceTensorR2C4Actual811.familyColumn,ThirdSourceTensorR2C4Actual811.familySelected1,ThirdSourceTensorR2C4Actual811.familySelected2,ThirdSourceTensorR2C5Actual811.selectedRow,ThirdSourceTensorR2C5Actual811.evenColumn,ThirdSourceTensorR2C5Actual811.oddColumn,b31,b47,b48,h00,h01,h10,h11]
    · have h00 : coreWeight 0 v N Y Z 20 4 = 0 :=
        ThirdSourceTensorTopFamilySupport811.actual_core_family_off 0 5 0 4 v N Y Z (by decide)
      have h01 : coreWeight 0 v N Y Z 21 4 = 0 :=
        ThirdSourceTensorTopFamilySupport811.actual_core_family_off 0 5 1 4 v N Y Z (by decide)
      have h10 : coreWeight 1 v N Y Z 20 4 = 0 :=
        ThirdSourceTensorTopFamilySupport811.actual_core_family_off 1 5 0 4 v N Y Z (by decide)
      have h11 : coreWeight 1 v N Y Z 21 4 = 0 :=
        ThirdSourceTensorTopFamilySupport811.actual_core_family_off 1 5 1 4 v N Y Z (by decide)
      simp [combinedRow,targetRow,ThirdSourceTensorR2C4Actual811.familyColumn,ThirdSourceTensorR2C4Actual811.familySelected1,ThirdSourceTensorR2C4Actual811.familySelected2,ThirdSourceTensorR2C5Actual811.selectedRow,ThirdSourceTensorR2C5Actual811.evenColumn,ThirdSourceTensorR2C5Actual811.oddColumn,b31,b47,b48,h00,h01,h10,h11]
    · have h00 : coreWeight 0 v N Y Z 20 5 = 0 :=
        ThirdSourceTensorTopFamilySupport811.actual_core_family_off 0 5 0 5 v N Y Z (by decide)
      have h01 : coreWeight 0 v N Y Z 21 5 = 0 :=
        ThirdSourceTensorTopFamilySupport811.actual_core_family_off 0 5 1 5 v N Y Z (by decide)
      have h10 : coreWeight 1 v N Y Z 20 5 = 0 :=
        ThirdSourceTensorTopFamilySupport811.actual_core_family_off 1 5 0 5 v N Y Z (by decide)
      have h11 : coreWeight 1 v N Y Z 21 5 = 0 :=
        ThirdSourceTensorTopFamilySupport811.actual_core_family_off 1 5 1 5 v N Y Z (by decide)
      simp [combinedRow,targetRow,ThirdSourceTensorR2C4Actual811.familyColumn,ThirdSourceTensorR2C4Actual811.familySelected1,ThirdSourceTensorR2C4Actual811.familySelected2,ThirdSourceTensorR2C5Actual811.selectedRow,ThirdSourceTensorR2C5Actual811.evenColumn,ThirdSourceTensorR2C5Actual811.oddColumn,b31,b47,b48,h00,h01,h10,h11]
    · have h00 : coreWeight 0 v N Y Z 20 6 = 0 :=
        ThirdSourceTensorTopFamilySupport811.actual_core_family_off 0 5 0 6 v N Y Z (by decide)
      have h01 : coreWeight 0 v N Y Z 21 6 = 0 :=
        ThirdSourceTensorTopFamilySupport811.actual_core_family_off 0 5 1 6 v N Y Z (by decide)
      have h10 : coreWeight 1 v N Y Z 20 6 = 0 :=
        ThirdSourceTensorTopFamilySupport811.actual_core_family_off 1 5 0 6 v N Y Z (by decide)
      have h11 : coreWeight 1 v N Y Z 21 6 = 0 :=
        ThirdSourceTensorTopFamilySupport811.actual_core_family_off 1 5 1 6 v N Y Z (by decide)
      simp [combinedRow,targetRow,ThirdSourceTensorR2C4Actual811.familyColumn,ThirdSourceTensorR2C4Actual811.familySelected1,ThirdSourceTensorR2C4Actual811.familySelected2,ThirdSourceTensorR2C5Actual811.selectedRow,ThirdSourceTensorR2C5Actual811.evenColumn,ThirdSourceTensorR2C5Actual811.oddColumn,b31,b47,b48,h00,h01,h10,h11]
    · have h00 : coreWeight 0 v N Y Z 20 7 = 0 :=
        ThirdSourceTensorTopFamilySupport811.actual_core_family_off 0 5 0 7 v N Y Z (by decide)
      have h01 : coreWeight 0 v N Y Z 21 7 = 0 :=
        ThirdSourceTensorTopFamilySupport811.actual_core_family_off 0 5 1 7 v N Y Z (by decide)
      have h10 : coreWeight 1 v N Y Z 20 7 = 0 :=
        ThirdSourceTensorTopFamilySupport811.actual_core_family_off 1 5 0 7 v N Y Z (by decide)
      have h11 : coreWeight 1 v N Y Z 21 7 = 0 :=
        ThirdSourceTensorTopFamilySupport811.actual_core_family_off 1 5 1 7 v N Y Z (by decide)
      simp [combinedRow,targetRow,ThirdSourceTensorR2C4Actual811.familyColumn,ThirdSourceTensorR2C4Actual811.familySelected1,ThirdSourceTensorR2C4Actual811.familySelected2,ThirdSourceTensorR2C5Actual811.selectedRow,ThirdSourceTensorR2C5Actual811.evenColumn,ThirdSourceTensorR2C5Actual811.oddColumn,b31,b47,b48,h00,h01,h10,h11]
    · have h00 : coreWeight 0 v N Y Z 20 8 = 0 :=
        ThirdSourceTensorTopFamilySupport811.actual_core_family_off 0 5 0 8 v N Y Z (by decide)
      have h01 : coreWeight 0 v N Y Z 21 8 = 0 :=
        ThirdSourceTensorTopFamilySupport811.actual_core_family_off 0 5 1 8 v N Y Z (by decide)
      have h10 : coreWeight 1 v N Y Z 20 8 = 0 :=
        ThirdSourceTensorTopFamilySupport811.actual_core_family_off 1 5 0 8 v N Y Z (by decide)
      have h11 : coreWeight 1 v N Y Z 21 8 = 0 :=
        ThirdSourceTensorTopFamilySupport811.actual_core_family_off 1 5 1 8 v N Y Z (by decide)
      simp [combinedRow,targetRow,ThirdSourceTensorR2C4Actual811.familyColumn,ThirdSourceTensorR2C4Actual811.familySelected1,ThirdSourceTensorR2C4Actual811.familySelected2,ThirdSourceTensorR2C5Actual811.selectedRow,ThirdSourceTensorR2C5Actual811.evenColumn,ThirdSourceTensorR2C5Actual811.oddColumn,b31,b47,b48,h00,h01,h10,h11]
    · have h00 : coreWeight 0 v N Y Z 20 9 = 0 :=
        ThirdSourceTensorTopFamilySupport811.actual_core_family_off 0 5 0 9 v N Y Z (by decide)
      have h01 : coreWeight 0 v N Y Z 21 9 = 0 :=
        ThirdSourceTensorTopFamilySupport811.actual_core_family_off 0 5 1 9 v N Y Z (by decide)
      have h10 : coreWeight 1 v N Y Z 20 9 = 0 :=
        ThirdSourceTensorTopFamilySupport811.actual_core_family_off 1 5 0 9 v N Y Z (by decide)
      have h11 : coreWeight 1 v N Y Z 21 9 = 0 :=
        ThirdSourceTensorTopFamilySupport811.actual_core_family_off 1 5 1 9 v N Y Z (by decide)
      simp [combinedRow,targetRow,ThirdSourceTensorR2C4Actual811.familyColumn,ThirdSourceTensorR2C4Actual811.familySelected1,ThirdSourceTensorR2C4Actual811.familySelected2,ThirdSourceTensorR2C5Actual811.selectedRow,ThirdSourceTensorR2C5Actual811.evenColumn,ThirdSourceTensorR2C5Actual811.oddColumn,b31,b47,b48,h00,h01,h10,h11]
    · have h00 : coreWeight 0 v N Y Z 20 10 = 0 :=
        ThirdSourceTensorTopFamilySupport811.actual_core_family_off 0 5 0 10 v N Y Z (by decide)
      have h01 : coreWeight 0 v N Y Z 21 10 = 0 :=
        ThirdSourceTensorTopFamilySupport811.actual_core_family_off 0 5 1 10 v N Y Z (by decide)
      have h10 : coreWeight 1 v N Y Z 20 10 = 0 :=
        ThirdSourceTensorTopFamilySupport811.actual_core_family_off 1 5 0 10 v N Y Z (by decide)
      have h11 : coreWeight 1 v N Y Z 21 10 = 0 :=
        ThirdSourceTensorTopFamilySupport811.actual_core_family_off 1 5 1 10 v N Y Z (by decide)
      simp [combinedRow,targetRow,ThirdSourceTensorR2C4Actual811.familyColumn,ThirdSourceTensorR2C4Actual811.familySelected1,ThirdSourceTensorR2C4Actual811.familySelected2,ThirdSourceTensorR2C5Actual811.selectedRow,ThirdSourceTensorR2C5Actual811.evenColumn,ThirdSourceTensorR2C5Actual811.oddColumn,b31,b47,b48,h00,h01,h10,h11]
    · have h00 : coreWeight 0 v N Y Z 20 11 = 0 :=
        ThirdSourceTensorTopFamilySupport811.actual_core_family_off 0 5 0 11 v N Y Z (by decide)
      have h01 : coreWeight 0 v N Y Z 21 11 = 0 :=
        ThirdSourceTensorTopFamilySupport811.actual_core_family_off 0 5 1 11 v N Y Z (by decide)
      have h10 : coreWeight 1 v N Y Z 20 11 = 0 :=
        ThirdSourceTensorTopFamilySupport811.actual_core_family_off 1 5 0 11 v N Y Z (by decide)
      have h11 : coreWeight 1 v N Y Z 21 11 = 0 :=
        ThirdSourceTensorTopFamilySupport811.actual_core_family_off 1 5 1 11 v N Y Z (by decide)
      simp [combinedRow,targetRow,ThirdSourceTensorR2C4Actual811.familyColumn,ThirdSourceTensorR2C4Actual811.familySelected1,ThirdSourceTensorR2C4Actual811.familySelected2,ThirdSourceTensorR2C5Actual811.selectedRow,ThirdSourceTensorR2C5Actual811.evenColumn,ThirdSourceTensorR2C5Actual811.oddColumn,b31,b47,b48,h00,h01,h10,h11]
    · have h00 : coreWeight 0 v N Y Z 20 12 = 0 :=
        ThirdSourceTensorTopFamilySupport811.actual_core_family_off 0 5 0 12 v N Y Z (by decide)
      have h01 : coreWeight 0 v N Y Z 21 12 = 0 :=
        ThirdSourceTensorTopFamilySupport811.actual_core_family_off 0 5 1 12 v N Y Z (by decide)
      have h10 : coreWeight 1 v N Y Z 20 12 = 0 :=
        ThirdSourceTensorTopFamilySupport811.actual_core_family_off 1 5 0 12 v N Y Z (by decide)
      have h11 : coreWeight 1 v N Y Z 21 12 = 0 :=
        ThirdSourceTensorTopFamilySupport811.actual_core_family_off 1 5 1 12 v N Y Z (by decide)
      simp [combinedRow,targetRow,ThirdSourceTensorR2C4Actual811.familyColumn,ThirdSourceTensorR2C4Actual811.familySelected1,ThirdSourceTensorR2C4Actual811.familySelected2,ThirdSourceTensorR2C5Actual811.selectedRow,ThirdSourceTensorR2C5Actual811.evenColumn,ThirdSourceTensorR2C5Actual811.oddColumn,b31,b47,b48,h00,h01,h10,h11]
    · have h00 : coreWeight 0 v N Y Z 20 13 = 0 :=
        ThirdSourceTensorTopFamilySupport811.actual_core_family_off 0 5 0 13 v N Y Z (by decide)
      have h01 : coreWeight 0 v N Y Z 21 13 = 0 :=
        ThirdSourceTensorTopFamilySupport811.actual_core_family_off 0 5 1 13 v N Y Z (by decide)
      have h10 : coreWeight 1 v N Y Z 20 13 = 0 :=
        ThirdSourceTensorTopFamilySupport811.actual_core_family_off 1 5 0 13 v N Y Z (by decide)
      have h11 : coreWeight 1 v N Y Z 21 13 = 0 :=
        ThirdSourceTensorTopFamilySupport811.actual_core_family_off 1 5 1 13 v N Y Z (by decide)
      simp [combinedRow,targetRow,ThirdSourceTensorR2C4Actual811.familyColumn,ThirdSourceTensorR2C4Actual811.familySelected1,ThirdSourceTensorR2C4Actual811.familySelected2,ThirdSourceTensorR2C5Actual811.selectedRow,ThirdSourceTensorR2C5Actual811.evenColumn,ThirdSourceTensorR2C5Actual811.oddColumn,b31,b47,b48,h00,h01,h10,h11]
    · have h00 : coreWeight 0 v N Y Z 20 14 = 0 :=
        ThirdSourceTensorTopFamilySupport811.actual_core_family_off 0 5 0 14 v N Y Z (by decide)
      have h01 : coreWeight 0 v N Y Z 21 14 = 0 :=
        ThirdSourceTensorTopFamilySupport811.actual_core_family_off 0 5 1 14 v N Y Z (by decide)
      have h10 : coreWeight 1 v N Y Z 20 14 = 0 :=
        ThirdSourceTensorTopFamilySupport811.actual_core_family_off 1 5 0 14 v N Y Z (by decide)
      have h11 : coreWeight 1 v N Y Z 21 14 = 0 :=
        ThirdSourceTensorTopFamilySupport811.actual_core_family_off 1 5 1 14 v N Y Z (by decide)
      simp [combinedRow,targetRow,ThirdSourceTensorR2C4Actual811.familyColumn,ThirdSourceTensorR2C4Actual811.familySelected1,ThirdSourceTensorR2C4Actual811.familySelected2,ThirdSourceTensorR2C5Actual811.selectedRow,ThirdSourceTensorR2C5Actual811.evenColumn,ThirdSourceTensorR2C5Actual811.oddColumn,b31,b47,b48,h00,h01,h10,h11]
    · have h00 : coreWeight 0 v N Y Z 20 15 = 0 :=
        ThirdSourceTensorTopFamilySupport811.actual_core_family_off 0 5 0 15 v N Y Z (by decide)
      have h01 : coreWeight 0 v N Y Z 21 15 = 0 :=
        ThirdSourceTensorTopFamilySupport811.actual_core_family_off 0 5 1 15 v N Y Z (by decide)
      have h10 : coreWeight 1 v N Y Z 20 15 = 0 :=
        ThirdSourceTensorTopFamilySupport811.actual_core_family_off 1 5 0 15 v N Y Z (by decide)
      have h11 : coreWeight 1 v N Y Z 21 15 = 0 :=
        ThirdSourceTensorTopFamilySupport811.actual_core_family_off 1 5 1 15 v N Y Z (by decide)
      simp [combinedRow,targetRow,ThirdSourceTensorR2C4Actual811.familyColumn,ThirdSourceTensorR2C4Actual811.familySelected1,ThirdSourceTensorR2C4Actual811.familySelected2,ThirdSourceTensorR2C5Actual811.selectedRow,ThirdSourceTensorR2C5Actual811.evenColumn,ThirdSourceTensorR2C5Actual811.oddColumn,b31,b47,b48,h00,h01,h10,h11]
    · have h00 : coreWeight 0 v N Y Z 20 16 = 0 :=
        ThirdSourceTensorTopFamilySupport811.actual_core_family_off 0 5 0 16 v N Y Z (by decide)
      have h01 : coreWeight 0 v N Y Z 21 16 = 0 :=
        ThirdSourceTensorTopFamilySupport811.actual_core_family_off 0 5 1 16 v N Y Z (by decide)
      have h10 : coreWeight 1 v N Y Z 20 16 = 0 :=
        ThirdSourceTensorTopFamilySupport811.actual_core_family_off 1 5 0 16 v N Y Z (by decide)
      have h11 : coreWeight 1 v N Y Z 21 16 = 0 :=
        ThirdSourceTensorTopFamilySupport811.actual_core_family_off 1 5 1 16 v N Y Z (by decide)
      simp [combinedRow,targetRow,ThirdSourceTensorR2C4Actual811.familyColumn,ThirdSourceTensorR2C4Actual811.familySelected1,ThirdSourceTensorR2C4Actual811.familySelected2,ThirdSourceTensorR2C5Actual811.selectedRow,ThirdSourceTensorR2C5Actual811.evenColumn,ThirdSourceTensorR2C5Actual811.oddColumn,b31,b47,b48,h00,h01,h10,h11]
    · have h00 : coreWeight 0 v N Y Z 20 17 = 0 :=
        ThirdSourceTensorTopFamilySupport811.actual_core_family_off 0 5 0 17 v N Y Z (by decide)
      have h01 : coreWeight 0 v N Y Z 21 17 = 0 :=
        ThirdSourceTensorTopFamilySupport811.actual_core_family_off 0 5 1 17 v N Y Z (by decide)
      have h10 : coreWeight 1 v N Y Z 20 17 = 0 :=
        ThirdSourceTensorTopFamilySupport811.actual_core_family_off 1 5 0 17 v N Y Z (by decide)
      have h11 : coreWeight 1 v N Y Z 21 17 = 0 :=
        ThirdSourceTensorTopFamilySupport811.actual_core_family_off 1 5 1 17 v N Y Z (by decide)
      simp [combinedRow,targetRow,ThirdSourceTensorR2C4Actual811.familyColumn,ThirdSourceTensorR2C4Actual811.familySelected1,ThirdSourceTensorR2C4Actual811.familySelected2,ThirdSourceTensorR2C5Actual811.selectedRow,ThirdSourceTensorR2C5Actual811.evenColumn,ThirdSourceTensorR2C5Actual811.oddColumn,b31,b47,b48,h00,h01,h10,h11]
    · have h00 : coreWeight 0 v N Y Z 20 18 = 0 :=
        ThirdSourceTensorTopFamilySupport811.actual_core_family_off 0 5 0 18 v N Y Z (by decide)
      have h01 : coreWeight 0 v N Y Z 21 18 = 0 :=
        ThirdSourceTensorTopFamilySupport811.actual_core_family_off 0 5 1 18 v N Y Z (by decide)
      have h10 : coreWeight 1 v N Y Z 20 18 = 0 :=
        ThirdSourceTensorTopFamilySupport811.actual_core_family_off 1 5 0 18 v N Y Z (by decide)
      have h11 : coreWeight 1 v N Y Z 21 18 = 0 :=
        ThirdSourceTensorTopFamilySupport811.actual_core_family_off 1 5 1 18 v N Y Z (by decide)
      simp [combinedRow,targetRow,ThirdSourceTensorR2C4Actual811.familyColumn,ThirdSourceTensorR2C4Actual811.familySelected1,ThirdSourceTensorR2C4Actual811.familySelected2,ThirdSourceTensorR2C5Actual811.selectedRow,ThirdSourceTensorR2C5Actual811.evenColumn,ThirdSourceTensorR2C5Actual811.oddColumn,b31,b47,b48,h00,h01,h10,h11]
    · have h00 : coreWeight 0 v N Y Z 20 19 = 0 :=
        ThirdSourceTensorTopFamilySupport811.actual_core_family_off 0 5 0 19 v N Y Z (by decide)
      have h01 : coreWeight 0 v N Y Z 21 19 = 0 :=
        ThirdSourceTensorTopFamilySupport811.actual_core_family_off 0 5 1 19 v N Y Z (by decide)
      have h10 : coreWeight 1 v N Y Z 20 19 = 0 :=
        ThirdSourceTensorTopFamilySupport811.actual_core_family_off 1 5 0 19 v N Y Z (by decide)
      have h11 : coreWeight 1 v N Y Z 21 19 = 0 :=
        ThirdSourceTensorTopFamilySupport811.actual_core_family_off 1 5 1 19 v N Y Z (by decide)
      simp [combinedRow,targetRow,ThirdSourceTensorR2C4Actual811.familyColumn,ThirdSourceTensorR2C4Actual811.familySelected1,ThirdSourceTensorR2C4Actual811.familySelected2,ThirdSourceTensorR2C5Actual811.selectedRow,ThirdSourceTensorR2C5Actual811.evenColumn,ThirdSourceTensorR2C5Actual811.oddColumn,b31,b47,b48,h00,h01,h10,h11]
    · simpa [combinedRow,targetRow,ThirdSourceTensorR2C4Actual811.familyColumn,ThirdSourceTensorR2C4Actual811.familySelected1,ThirdSourceTensorR2C4Actual811.familySelected2,ThirdSourceTensorR2C5Actual811.selectedRow,ThirdSourceTensorR2C5Actual811.evenColumn,ThirdSourceTensorR2C5Actual811.oddColumn,h0,h1,b31,b47,b48,E,O] using
        ThirdSourceTensorR2C4Actual811.actual_sixfold_balance 5 v N Y Z hOuter hMoment hY hProjection.frame
    · simpa [combinedRow,targetRow,ThirdSourceTensorR2C4Actual811.familyColumn,ThirdSourceTensorR2C4Actual811.familySelected1,ThirdSourceTensorR2C4Actual811.familySelected2,ThirdSourceTensorR2C5Actual811.selectedRow,ThirdSourceTensorR2C5Actual811.evenColumn,ThirdSourceTensorR2C5Actual811.oddColumn,linear_even_binding,zero_even_binding,b31,b47,b48] using
        ThirdSourceTensorR2C5Actual811.actual_sixfold_balance 5 v N Y Z hOuter hMoment hY hProjection
#print axioms actual_coefficient_row
end
end JonesRec.Holonomic.ThirdSourceTensorTopFamilyAssemblyAll811

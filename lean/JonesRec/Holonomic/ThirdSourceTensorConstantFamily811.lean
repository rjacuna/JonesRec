import JonesRec.Holonomic.ThirdSourceTensorR1C1Literal811

/-! Three exact source coordinates share one actual incident coefficient.
Original packet coordinates: R1C1, R5C9 and R6C9, in retained bank order. -/
namespace JonesRec.Holonomic.ThirdSourceTensorConstantFamily811
open ThirdSourceTensorR1C1Actual811
noncomputable section
variable {K : Type*} [Field K]

def zeroRow : Fin 3 → Fin 22 := ![2,10,12]
def targetColumn : Fin 3 → Fin 22 := ![1,9,9]
def selectedRow1 : Fin 3 → Fin 65 := ![6,14,14]
def selectedRow2 : Fin 3 → Fin 65 := ![28,34,34]

theorem actual_family_balance (family : Fin 3) (v N Y Z : K)
    (hOuter : ThirdSourceIndex811.Regular v N 1 Z)
    (hMoment : ThirdSourceMoments811.Regular v N Y) (hY : Y ≠ 0)
    (hColor1 : v^2*N^2-1 ≠ 0) :
    selectedCoefficient6 v N Z *
        ThirdSourceTensorSelectedBinding811.coreSelected v N Y (selectedRow1 family) (targetColumn family) +
      selectedCoefficient28 v N Z *
        ThirdSourceTensorSelectedBinding811.coreSelected v N Y (selectedRow2 family) (targetColumn family) +
      zeroCoefficient2 v N Z *
        ThirdSourceTensorCanonicalBinding811.coreWeight 1 v N Y Z (zeroRow family) (targetColumn family) = 0 := by
  fin_cases family <;> exact actual_coefficient1_1 v N Y Z hOuter hMoment hY hColor1

theorem original_family_balance (family : Fin 3) (v N Y Z : K)
    (hOuter : ThirdSourceIndex811.Regular v N 1 Z)
    (hMoment : ThirdSourceMoments811.Regular v N Y) (hY : Y ≠ 0)
    (hColor1 : v^2*N^2-1 ≠ 0) :
    literal_selectedCoefficient6 v N Z *
        ThirdSourceTensorSelectedBinding811.coreSelected v N Y (selectedRow1 family) (targetColumn family) +
      literal_selectedCoefficient28 v N Z *
        ThirdSourceTensorSelectedBinding811.coreSelected v N Y (selectedRow2 family) (targetColumn family) +
      literal_zeroCoefficient2 v N Z *
        ThirdSourceTensorCanonicalBinding811.coreWeight 1 v N Y Z (zeroRow family) (targetColumn family) = 0 := by
  rw [literal_selectedCoefficient6_binding,literal_selectedCoefficient28_binding,literal_zeroCoefficient2_binding]
  exact actual_family_balance family v N Y Z hOuter hMoment hY hColor1

#print axioms actual_family_balance
#print axioms original_family_balance
end
end JonesRec.Holonomic.ThirdSourceTensorConstantFamily811

import JonesRec.Holonomic.ThirdSourceTensorDiagonalRows811

/-! The complete original lower-node selected family: 27 core rows, covering
54 original coordinates. No scalar certificate or source vanishing premise. -/
namespace JonesRec.Holonomic.ThirdSourceTensorDiagonalFamily811
open ThirdSourceTensorDiagonalRows811 ThirdSourceTensorSelectedBinding811
open ThirdSourceTensorCanonicalBinding811 ThirdSourceTensorOriginalBinding811
open scoped BigOperators
noncomputable section
variable {K : Type*} [Field K]

def lowerRows : Fin 27 → Fin 65 :=
  ![6,8,10,12,14,16,18,20,22,24,26,28,30,34,36,38,44,46,48,50,52,54,56,58,60,62,64]

theorem actual_lower_node (i : Fin 27) :
    (coreBits (coreCoordinates (lowerRows i)).2).2=1 := by
  set_option maxRecDepth 4096 in
    fin_cases i <;> decide

theorem actual_coefficient_row (v N Y Z : K) (i : Fin 27) (s : Fin 22) :
    (∑ j : Fin 22,coreSelected v N Y (lowerRows i) j*coreThird v N Y Z j s)=
      diagonal v N Z*coreSelected v N Y (lowerRows i) s :=
  actual_selected_diagonal_transport v N Y Z (lowerRows i) (actual_lower_node i) s

#print axioms actual_coefficient_row
end
end JonesRec.Holonomic.ThirdSourceTensorDiagonalFamily811

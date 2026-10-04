import JonesRec.Skein.K811Color2MovingPoleSecondCrossChart811
import JonesRec.Holonomic.ThirdSourceMoments811

/-! No linear moment survives: the complete row uses the original four shapes. -/
namespace JonesRec.Skein.K811Color2MovingPoleSecondFourChart811
open Holonomic K811Color2MovingPoleBornCubic811 K811Color2MovingPoleBornCubicChart811
open K811Color2MovingPoleBornRankFourChart811 K811Color2MovingPoleBornDirectChart811
open K811Color2MovingPoleBornMatrixChart811 K811Color2MovingPoleSecondResidue811
open K811Color2MovingPoleSecondScaleChart811 K811Color2MovingPoleSecondCrossChart811
open scoped Matrix BigOperators
noncomputable section
variable {K : Type*} [Field K]
set_option autoImplicit false
set_option maxHeartbeats 3000000

theorem coefficient_linear_zero (v N : K) (r : Fin 2) (j : Fin 13) :
    coefficientWeights v N r j 1=0 := by
  fin_cases r <;> fin_cases j <;>
    simp [coefficientWeights,weights,coefficients0,coefficients1,coefficients2,coefficients3,coefficients4,coefficients5,coefficients6,coefficients7,coefficients8,coefficients9,coefficients10,coefficients11,coefficients12,coefficients13,coefficients14]

theorem scalar_linear_zero (v N : K) (i : Fin 5) : scalarWeights v N i 1=0 := by
  fin_cases i <;> simp [scalarWeights,numerators,weights]

theorem matrix_linear_zero (v N : K) (i j : Fin 11) : matrixWeights v N i j 1=0 := by
  fin_cases i <;> fin_cases j <;>
    simp [matrixWeights,reducedWeights,directWeights,incidentWeights,
      coefficient_linear_zero,scalar_linear_zero]

theorem core_linear_zero (v N : K) (j : Fin 11) : coreWeights v N j 1=0 := by
  simp [coreWeights,matrix_linear_zero]

theorem remaining_linear_zero (v N Z x : K) (it : Fin 11 × Fin 4) :
    remainingWeights44 v N Z x it 1=0 := by
  unfold remainingWeights44 raisedWeights
  split_ifs <;>
    simp [headWeights,multiplyWeights,quotientWeights,core_linear_zero,cross_linear_zero,Matrix.vecHead,Matrix.vecTail,Pi.single_apply]

def fourWeights (v N Z x : K) (it : Fin 11 × Fin 4) : Fin 4 → K :=
  let w := remainingWeights44 v N Z x it
  ![w 0,w 2,w 3,w 4]

theorem four_shape_binding (v N Y Z x : K) (hv : v≠0) (hN : N≠0)
    (it : Fin 11 × Fin 4) :
    dotProduct (fourWeights v N Z x it) (ThirdSourceMoments811.literalShape v N Y) =
      dotProduct (remainingWeights44 v N Z x it) (shapes v N Y) := by
  have he : 1/v^4-2/v^2*Y+Y^2=(Y-1/v^2)^2 := by
    field_simp [hv]
    <;> ring
  have hb : ThirdSourceMoments811.literalShape v N Y = ThirdSourceMoments811.nestedShape v N Y :=
    funext fun a => (ThirdSourceMoments811.nested_fraction_binding v N Y hv hN a).symm
  rw [hb]
  simp only [dotProduct,Fin.sum_univ_succ,Fin.sum_univ_zero]
  dsimp [fourWeights,shapes,ThirdSourceMoments811.nestedShape,ThirdSourceMoments811.nestedDenominator]
  rw [remaining_linear_zero,he]
  ring

/-- The full physical remaining row uses the saved four literal fractions,
with no extra linear-Y moment and no additional source coordinate. -/
theorem actual_remaining_four_chart (v : K) [Ore.QGeneric v] (n k k3 : ℕ)
    (hk : k≤n) (it : Fin 11 × Fin 4) :
    K811Color2MovingPoleSecondFinite811.remaining44 v (v^n) ((v^k)^2) ((v^k3)^2) it =
    dotProduct (fourWeights v (v^n) ((v^k3)^2) ((v^(n+1))^2) it)
      (ThirdSourceMoments811.literalShape v (v^n) ((v^k)^2)) := by
  rw [four_shape_binding v (v^n) ((v^k)^2) ((v^k3)^2) ((v^(n+1))^2)
    Ore.QGeneric.ne_zero (pow_ne_zero _ Ore.QGeneric.ne_zero) it]
  exact actual_remaining_chart44 v n k k3 hk it

#print axioms actual_remaining_four_chart
#print axioms remaining_linear_zero
end
end JonesRec.Skein.K811Color2MovingPoleSecondFourChart811

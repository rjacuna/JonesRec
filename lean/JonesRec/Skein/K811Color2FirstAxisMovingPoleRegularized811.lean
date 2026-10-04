import JonesRec.Skein.K811Color2FirstAxisMovingPoleProducts811.Core
import JonesRec.Holonomic.RankFourPrimitiveBinding811

/-! Exact regularization of the original shifted flux. The top-top entry
retains a second upper zero after one transport-pole factor is removed. -/
namespace JonesRec.Skein.K811Color2FirstAxisMovingPoleRegularized811
open K811Color2FirstAxisMovingPoleProducts811
open Holonomic.RankFourPrimitive811
open scoped BigOperators
noncomputable section
variable {K : Type*} [Field K]
set_option maxHeartbeats 2000000
def quotientNumerator0 (v N X Y : K) : K := (1 : K) * v^8 * N^2 + (-1 : K) * v^16 * N^6
theorem shifted_numerator_factor0 (v N X Y : K) :
    shiftedNumerator0 v N X Y = (X-N^2)*quotientNumerator0 v N X Y := by
  unfold shiftedNumerator0 quotientNumerator0
  ring

def quotientNumerator1 (v N X Y : K) : K := (-1 : K) * v^12 * N^4 * Y^1 + (1 : K) * v^14 * N^6 + (1 : K) * v^16 * N^6 + (-1 : K) * v^18 * N^6 * X^1 + (-1 : K) * v^18 * N^8 + (1 : K) * v^18 * N^8 + (1 : K) * v^22 * N^8 * X^1 * Y^1 + (1 : K) * v^22 * N^10 * Y^1 + (-1 : K) * v^22 * N^10 + (-1 : K) * v^22 * N^10 * Y^1
theorem shifted_numerator_factor1 (v N X Y : K) :
    shiftedNumerator1 v N X Y = (X-N^2)*quotientNumerator1 v N X Y := by
  unfold shiftedNumerator1 quotientNumerator1
  ring

def quotientNumerator2 (v N X Y : K) : K := (-1 : K) * v^8 * N^2 + (1 : K) * v^14 * N^6 + (1 : K) * v^16 * N^6 + (-1 : K) * v^18 * N^8
theorem shifted_numerator_factor2 (v N X Y : K) :
    shiftedNumerator2 v N X Y = (X-N^2)*quotientNumerator2 v N X Y := by
  unfold shiftedNumerator2 quotientNumerator2
  ring

def quotientNumerator3 (v N X Y : K) : K := (X-N^2) * ((-1 : K) * v^18 * N^6 + (-1 : K) * v^18 * N^6 * Y^1 + (1 : K) * v^20 * N^8 + (2 : K) * v^24 * N^10 + (1 : K) * v^24 * N^10 * Y^1 + (1 : K) * v^26 * N^10 + (1 : K) * v^26 * N^10 * Y^1 + (-1 : K) * v^26 * N^12 + (-2 : K) * v^28 * N^12 + (-1 : K) * v^28 * N^12 * Y^1 + (-1 : K) * v^32 * N^14 + (1 : K) * v^34 * N^16)
theorem shifted_numerator_factor3 (v N X Y : K) :
    shiftedNumerator3 v N X Y = (X-N^2)*quotientNumerator3 v N X Y := by
  unfold shiftedNumerator3 quotientNumerator3
  ring

def regularizedShift (v N X Y : K) : Fin 4 → K :=
  ![quotientNumerator0 v N X Y / shiftedDenominator0 v N X Y,quotientNumerator1 v N X Y / shiftedDenominator1 v N X Y,quotientNumerator2 v N X Y / shiftedDenominator2 v N X Y,quotientNumerator3 v N X Y / shiftedDenominator3 v N X Y]

theorem shifted_flux_factor (v N X Y : K) (r : Fin 4) :
    shiftedFlux v N X Y r = (X-N^2)*regularizedShift v N X Y r := by
  fin_cases r
  · change shiftedNumerator0 v N X Y / shiftedDenominator0 v N X Y =
      (X-N^2)*(quotientNumerator0 v N X Y / shiftedDenominator0 v N X Y)
    rw [shifted_numerator_factor0,mul_div_assoc]
  · change shiftedNumerator1 v N X Y / shiftedDenominator1 v N X Y =
      (X-N^2)*(quotientNumerator1 v N X Y / shiftedDenominator1 v N X Y)
    rw [shifted_numerator_factor1,mul_div_assoc]
  · change shiftedNumerator2 v N X Y / shiftedDenominator2 v N X Y =
      (X-N^2)*(quotientNumerator2 v N X Y / shiftedDenominator2 v N X Y)
    rw [shifted_numerator_factor2,mul_div_assoc]
  · change shiftedNumerator3 v N X Y / shiftedDenominator3 v N X Y =
      (X-N^2)*(quotientNumerator3 v N X Y / shiftedDenominator3 v N X Y)
    rw [shifted_numerator_factor3,mul_div_assoc]

theorem regularized_joint_top_zero (v N Y : K) :
    regularizedShift v N (N^2) Y 3 = 0 := by
  simp [regularizedShift,quotientNumerator3]

def divisionWeight (v N X : K) : K :=
  -N^2*X^2*(v^2-1)^4/((v^2*X-1)^2*(v^4*N^2*X-1))

def dividedFlux (v N X Y : K) (r : Fin 4) : K :=
  divisionWeight v N X * regularizedShift v N X Y r

theorem denominator_weight (v N X : K) (h : Regular v N X) :
    denominator v N X * divisionWeight v N X = X-N^2 := by
  unfold denominator divisionWeight
  field_simp [h.v_ne,h.N_ne,h.X_ne,h.quantum,h.self,h.mixed]
  ring_nf
  have hm : -1+X*N^2*v^4 ≠ 0 := by
    convert h.mixed using 1 <;> ring
  field_simp [hm]
  ring

theorem shifted_flux_divided (v N X Y : K) (h : Regular v N X) (r : Fin 4) :
    shiftedFlux v N X Y r = denominator v N X * dividedFlux v N X Y r := by
  rw [dividedFlux,← mul_assoc,denominator_weight v N X h]
  exact shifted_flux_factor v N X Y r

theorem divided_joint_top_zero (v N Y : K) :
    dividedFlux v N (N^2) Y 3 = 0 := by
  rw [dividedFlux,regularized_joint_top_zero,mul_zero]

#print axioms shifted_flux_factor
#print axioms regularized_joint_top_zero
#print axioms shifted_flux_divided
#print axioms divided_joint_top_zero
end
end JonesRec.Skein.K811Color2FirstAxisMovingPoleRegularized811

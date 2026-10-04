import JonesRec.Holonomic.ThirdSourceTensorSavedTopFirst174811
import JonesRec.Holonomic.ThirdSourceTensorThirdMomentRows174811
import JonesRec.Holonomic.ThirdSourceTensorSavedTopCancellation2_811
import JonesRec.Holonomic.ThirdSourceTensorSavedTopMixed811.C09
import JonesRec.Holonomic.ThirdSourceTensorSavedTopScaled811.C10
import JonesRec.Holonomic.ThirdSourceTensorSavedTopScaled811.C11
import JonesRec.Holonomic.ThirdSourceTensorSavedTopMixed811.C12
import JonesRec.Holonomic.ThirdSourceTensorSavedTopScaled811.C13
import JonesRec.Holonomic.ThirdSourceTensorSavedTopMixed811.C14
namespace JonesRec.Holonomic.ThirdSourceTensorSavedTopSecond174811
open ThirdSourceTensorSavedTopLiteral811 ThirdSourceTensorMomentRows174811
open ThirdSourceTensorThirdMomentRows174811 ThirdSourceTensorNodeAffine811
open ThirdSourceTensorPhi1Transport811 ThirdSourceTensorPhi2Transport811 ThirdSourceTensorPhi3Transport811
open ThirdSourceTensorBoundarySource811 ThirdSourceTensorOriginalBinding811
open ThirdCoupledSource811 ThirdSourceIndex811
open scoped Matrix BigOperators
noncomputable section
variable {K : Type*} [Field K] [Algebra ℚ K]
set_option autoImplicit false
set_option maxHeartbeats 2000000
def savedCoreRow (f : Fin 6) (v : K) (n k : ℕ) (e : Fin 2) : Fin 174 → K :=
  coefficient9 v (v^n) ((v^k)^2) • selectedBasis (secondEven f) e+
  coefficient10 v (v^n) ((v^k)^2) • selectedBasis (thirdEven f) e+
  coefficient11 v (v^n) ((v^k)^2) • boundaryRow 0 v n k (ThirdSourceTensorR2C5Actual811.evenColumn f) e+
  coefficient12 v (v^n) ((v^k)^2) • boundaryRow 0 v n k (ThirdSourceTensorR2C5Actual811.oddColumn f) e+
  coefficient13 v (v^n) ((v^k)^2) • boundaryRow 1 v n k (ThirdSourceTensorR2C5Actual811.evenColumn f) e+
  coefficient14 v (v^n) ((v^k)^2) • boundaryRow 1 v n k (ThirdSourceTensorR2C5Actual811.oddColumn f) e
theorem saved_core_binding (f : Fin 6) (v : K) (n k : ℕ) (e : Fin 2)
    (h : Regular v (v^n) 1 ((v^k)^2))
    (hp : ThirdSourceGuard811.ProjectionRegular v (v^n) ((v^k)^2)) :
    savedCoreRow f v n k e=secondRow f v n k e := by
  ext j
  simp only [savedCoreRow,secondRow,missingRow,residueRow,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,
    secondEven,thirdEven,thirdOdd,ThirdSourceTensorPhi2MissingFinite811.C,
    ThirdSourceTensorTopFamilyAssemblyAll811.E,ThirdSourceTensorTopFamilyAssemblyAll811.O,
    ThirdSourceTensorSavedTopMixed811.C09.coefficient_binding v (v^n) ((v^k)^2) h hp,
    ThirdSourceTensorSavedTopScaled811.C10.coefficient_binding v (v^n) ((v^k)^2) h hp,
    ThirdSourceTensorSavedTopScaled811.C11.coefficient_binding v (v^n) ((v^k)^2) h hp,
    ThirdSourceTensorSavedTopMixed811.C12.coefficient_binding v (v^n) ((v^k)^2) h hp,
    ThirdSourceTensorSavedTopScaled811.C13.coefficient_binding v (v^n) ((v^k)^2) h hp,
    ThirdSourceTensorSavedTopMixed811.C14.coefficient_binding v (v^n) ((v^k)^2) h hp]
  rw [ThirdSourceTensorSavedTopCancellation811.missing_odd_coefficient v (v^n) ((v^k)^2) h]
  ring
def savedFutureRow (f : Fin 6) (v : K) (n k : ℕ) (e : Fin 2) : Fin 174 → K :=
  normalizedLeaf v (v^n) ((v^k)^2) e 0 • savedCoreRow f v n k 0+
  normalizedLeaf v (v^n) ((v^k)^2) e 1 • savedCoreRow f v n k 1
theorem actual_saved_future_row (f : Fin 6) (v : K) [Ore.QGeneric v]
    (hv : Transcendental ℚ v) (n k : ℕ) (hk : k<n) (e : Fin 2) :
    actualCoupled174 v n (k+1) ((finProdFinEquiv (secondEven f,e)).castAdd 44) =
      dotProduct (savedFutureRow f v n k e) (actualCoupled174 v n k) := by
  have h : Regular v (v^n) 1 ((v^k)^2) := by simpa using regular_at v n 0 k hk
  have hp : ThirdSourceGuard811.ProjectionRegular v (v^n) ((v^k)^2) := by
    simpa only [←pow_mul,Nat.mul_comm] using ThirdSourceGuard811.projection_regular_at v hv n k
  simp only [savedFutureRow,saved_core_binding f v n k _ h hp]
  simpa only [futureSecondRow,ThirdSourceTensorPhi2Transport811.second_coupled_index] using
    actual_future_second_row f v hv n k hk e
#print axioms saved_core_binding
#print axioms actual_saved_future_row
end
end JonesRec.Holonomic.ThirdSourceTensorSavedTopSecond174811

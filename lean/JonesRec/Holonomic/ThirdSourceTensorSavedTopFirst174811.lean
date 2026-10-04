import JonesRec.Holonomic.ThirdSourceTensorSavedTopAffine811
import JonesRec.Holonomic.ThirdSourceTensorMomentRows174811
import JonesRec.Holonomic.ThirdSourceTensorThirdMomentRows174811
import JonesRec.Holonomic.ThirdSourceTensorSavedTopScaled811.C02
import JonesRec.Holonomic.ThirdSourceTensorSavedTopScaled811.C03
import JonesRec.Holonomic.ThirdSourceTensorSavedTopScaled811.C04
import JonesRec.Holonomic.ThirdSourceTensorSavedTopScaled811.C05
import JonesRec.Holonomic.ThirdSourceTensorSavedTopScaled811.C06
import JonesRec.Holonomic.ThirdSourceTensorSavedTopScaled811.C07
import JonesRec.Holonomic.ThirdSourceTensorSavedTopScaled811.C08
namespace JonesRec.Holonomic.ThirdSourceTensorSavedTopFirst174811
open ThirdSourceTensorSavedTopLiteral811 ThirdSourceTensorMomentRows174811
open ThirdSourceTensorNodeAffine811 ThirdSourceTensorPhi1Transport811
open ThirdSourceTensorPhi2Transport811 ThirdSourceTensorPhi3Transport811
open ThirdSourceTensorBoundarySource811 ThirdSourceTensorOriginalBinding811
open ThirdCoupledSource811 ThirdSourceIndex811
open scoped Matrix BigOperators
noncomputable section
variable {K : Type*} [Field K] [Algebra ℚ K]
set_option autoImplicit false
set_option maxHeartbeats 2000000

def savedCoreRow (f : Fin 6) (v : K) (n k : ℕ) (e : Fin 2) : Fin 174 → K :=
  coefficient0 v (v^n) ((v^k)^2) • selectedBasis (firstEven f) e+
  coefficient1 v (v^n) ((v^k)^2) • selectedBasis (firstOdd f) e+
  coefficient2 v (v^n) ((v^k)^2) • selectedBasis (secondEven f) e+
  coefficient3 v (v^n) ((v^k)^2) • selectedBasis (thirdEven f) e+
  coefficient4 v (v^n) ((v^k)^2) • selectedBasis (thirdOdd f) e+
  coefficient5 v (v^n) ((v^k)^2) • boundaryRow 0 v n k (ThirdSourceTensorR2C5Actual811.evenColumn f) e+
  coefficient6 v (v^n) ((v^k)^2) • boundaryRow 0 v n k (ThirdSourceTensorR2C5Actual811.oddColumn f) e+
  coefficient7 v (v^n) ((v^k)^2) • boundaryRow 1 v n k (ThirdSourceTensorR2C5Actual811.evenColumn f) e+
  coefficient8 v (v^n) ((v^k)^2) • boundaryRow 1 v n k (ThirdSourceTensorR2C5Actual811.oddColumn f) e

omit [Algebra ℚ K] in
theorem saved_core_binding (f : Fin 6) (v : K) (n k : ℕ) (e : Fin 2)
    (h : Regular v (v^n) 1 ((v^k)^2))
    (hp : ThirdSourceGuard811.ProjectionRegular v (v^n) ((v^k)^2)) :
    savedCoreRow f v n k e = firstRow f v n k e := by
  ext j
  simp only [savedCoreRow,firstRow,residueRow,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,
    secondEven,thirdEven,thirdOdd,
    ThirdSourceTensorSavedTopAffine811.coefficient0_binding v (v^n) ((v^k)^2) h,
    ThirdSourceTensorSavedTopAffine811.coefficient1_binding v (v^n) ((v^k)^2) h,
    ThirdSourceTensorSavedTopScaled811.C02.coefficient_binding v (v^n) ((v^k)^2) h hp,
    ThirdSourceTensorSavedTopScaled811.C03.coefficient_binding v (v^n) ((v^k)^2) h hp,
    ThirdSourceTensorSavedTopScaled811.C04.coefficient_binding v (v^n) ((v^k)^2) h hp,
    ThirdSourceTensorSavedTopScaled811.C05.coefficient_binding v (v^n) ((v^k)^2) h hp,
    ThirdSourceTensorSavedTopScaled811.C06.coefficient_binding v (v^n) ((v^k)^2) h hp,
    ThirdSourceTensorSavedTopScaled811.C07.coefficient_binding v (v^n) ((v^k)^2) h hp,
    ThirdSourceTensorSavedTopScaled811.C08.coefficient_binding v (v^n) ((v^k)^2) h hp]
  ring

def savedFutureRow (f : Fin 6) (v : K) (n k : ℕ) (e : Fin 2) : Fin 174 → K :=
  normalizedLeaf v (v^n) ((v^k)^2) e 0 • savedCoreRow f v n k 0+
  normalizedLeaf v (v^n) ((v^k)^2) e 1 • savedCoreRow f v n k 1

theorem actual_saved_future_row (f : Fin 6) (v : K) [Ore.QGeneric v]
    (hv : Transcendental ℚ v) (n k : ℕ) (hk : k<n) (e : Fin 2) :
    actualCoupled174 v n (k+1) ((finProdFinEquiv (firstEven f,e)).castAdd 44) =
      dotProduct (savedFutureRow f v n k e) (actualCoupled174 v n k) := by
  have h : Regular v (v^n) 1 ((v^k)^2) := by simpa using regular_at v n 0 k hk
  have hp : ThirdSourceGuard811.ProjectionRegular v (v^n) ((v^k)^2) := by
    simpa only [←pow_mul,Nat.mul_comm] using ThirdSourceGuard811.projection_regular_at v hv n k
  simp only [savedFutureRow,saved_core_binding f v n k _ h hp]
  simpa only [futureFirstRow,ThirdSourceTensorPhi1Actual811.first_coupled_index] using
    actual_future_first_row f v hv n k hk e

#print axioms saved_core_binding
#print axioms actual_saved_future_row
end
end JonesRec.Holonomic.ThirdSourceTensorSavedTopFirst174811

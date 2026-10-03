import JonesRec.Holonomic.ThirdSourceTensorPhi3Transport811

namespace JonesRec.Holonomic.ThirdSourceTensorThirdMomentRows174811
open ThirdSourceTensorMomentRows174811 ThirdSourceTensorPhi3Transport811
open ThirdSourceTensorPhi3Guard811 ThirdSourceTensorPhi2Transport811
open ThirdSourceTensorNodeAffine811 ThirdSourceTensorOriginalBinding811 ThirdCoupledSource811
open scoped Matrix BigOperators
noncomputable section
variable {K : Type*} [Field K] [Algebra ℚ K]
set_option autoImplicit false

def thirdRow (family : Fin 6) (v : K) (n k3 : ℕ) (e : Fin 2) : Fin 174 → K :=
    (a0 v (v^n) ((v^k3)^2)+v^2*a1 v (v^n) ((v^k3)^2)) • selectedBasis (thirdEven family) e+
    B v (v^n) ((v^k3)^2) • selectedBasis (thirdOdd family) e-
    (v^4*a1 v (v^n) ((v^k3)^2)) • selectedBasis (secondEven family) e-
    (v^4*b1 v (v^n) ((v^k3)^2)/B v (v^n) ((v^k3)^2)) • missingRow family v n k3 e+
    v^4 • residueRow family v n k3 e

theorem actual_third_readout (family : Fin 6) (v : K) [Ore.QGeneric v]
    (hv : Transcendental ℚ v) (n k3 : ℕ) (hk : k3≤n) (e : Fin 2) :
    dotProduct (thirdRow family v n k3 e) (actualCoupled174 v n k3) =
      thirdRowCertificate family v n k3 e := by
  simp only [thirdRow,thirdRowCertificate,add_dotProduct,sub_dotProduct,smul_dotProduct,
    smul_eq_mul,actual_selected_basis,actual_missing_readout family v hv n k3 hk e,
    actual_residue_readout family v hv n k3 hk e,div_eq_mul_inv]
  ring

def futureThirdRow (family : Fin 6) (v : K) (n k3 : ℕ) (e : Fin 2) : Fin 174 → K :=
  normalizedLeaf v (v^n) ((v^k3)^2) e 0 • thirdRow family v n k3 0+
  normalizedLeaf v (v^n) ((v^k3)^2) e 1 • thirdRow family v n k3 1

theorem actual_future_third_row (family : Fin 6) (v : K) [Ore.QGeneric v]
    (hv : Transcendental ℚ v) (n k3 : ℕ) (hk : k3<n) (e : Fin 2) :
    actualCoupled174 v n (k3+1) (thirdCoupled family e) =
      dotProduct (futureThirdRow family v n k3 e) (actualCoupled174 v n k3) := by
  rw [futureThirdRow,add_dotProduct,smul_dotProduct,smul_dotProduct]
  simp only [smul_eq_mul,actual_third_readout family v hv n k3 (Nat.le_of_lt hk)]
  exact ThirdSourceTensorPhi3Transport811.actual_future_coupled_certificate family v hv n k3 hk e

#print axioms actual_third_readout
#print axioms actual_future_third_row
end
end JonesRec.Holonomic.ThirdSourceTensorThirdMomentRows174811

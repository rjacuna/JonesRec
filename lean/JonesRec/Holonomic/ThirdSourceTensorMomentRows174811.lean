import JonesRec.Holonomic.ThirdSourceTensorPhi2Transport811
import JonesRec.Holonomic.ThirdSourceTensorBoundarySource811

/-! Literal coupled174 rows defined from proved moment coefficients and
original endpoint selectors. They require no equality to legacy Sage M174. -/
namespace JonesRec.Holonomic.ThirdSourceTensorMomentRows174811
open ThirdSourceTensorTopFamilyAssemblyAll811 ThirdSourceTensorTopFamilyFiniteAll811
open ThirdSourceTensorPhi1Transport811 ThirdSourceTensorPhi1Finite811
open ThirdSourceTensorPhi1Actual811 ThirdSourceTensorPhi2Transport811
open ThirdSourceTensorNodeAffine811 ThirdSourceTensorOriginalBinding811
open ThirdSourceTensorBoundarySource811 ThirdCoupledSource811
open scoped Matrix BigOperators
noncomputable section
variable {K : Type*} [Field K] [Algebra ℚ K]
set_option autoImplicit false
set_option maxHeartbeats 2000000

def selectedBasis (r : Fin 65) (e : Fin 2) : Fin 174 → K :=
  Pi.single ((finProdFinEquiv (r,e)).castAdd 44) 1

theorem actual_selected_basis (v : K) (n k3 : ℕ) (r : Fin 65) (e : Fin 2) :
    dotProduct (selectedBasis r e) (actualCoupled174 v n k3) =
      actualQuotient130 v n k3 (finProdFinEquiv (r,e)) := by
  simp [selectedBasis,single_dotProduct,actualCoupled174]

def residueRow (family : Fin 6) (v : K) (n k3 : ℕ) (e : Fin 2) : Fin 174 → K :=
    E 0 v (v^n) 1 ((v^k3)^2) • selectedBasis (ThirdSourceTensorR2C4Actual811.familySelected1 family) e+
    E 1 v (v^n) 1 ((v^k3)^2) • selectedBasis (ThirdSourceTensorR2C4Actual811.familySelected2 family) e+
    O 0 v (v^n) 1 ((v^k3)^2) • selectedBasis (ThirdSourceTensorR2C5Actual811.selectedRow family) e+
    E 2 v (v^n) 1 ((v^k3)^2) • boundaryRow 0 v n k3 (ThirdSourceTensorR2C5Actual811.evenColumn family) e+
    O 2 v (v^n) 1 ((v^k3)^2) • boundaryRow 0 v n k3 (ThirdSourceTensorR2C5Actual811.oddColumn family) e+
    E 3 v (v^n) 1 ((v^k3)^2) • boundaryRow 1 v n k3 (ThirdSourceTensorR2C5Actual811.evenColumn family) e+
    O 4 v (v^n) 1 ((v^k3)^2) • boundaryRow 1 v n k3 (ThirdSourceTensorR2C5Actual811.oddColumn family) e

theorem actual_residue_readout (family : Fin 6) (v : K) [Ore.QGeneric v]
    (hv : Transcendental ℚ v) (n k3 : ℕ) (hk : k3≤n) (e : Fin 2) :
    dotProduct (residueRow family v n k3 e) (actualCoupled174 v n k3) =
      residueCertificate family v n k3 e := by
  have hb (kind : Fin 2) (r : Fin 22) :
      dotProduct (boundaryRow kind v n k3 r e) (actualCoupled174 v n k3) =
      primitiveBoundary kind v n k3 e r :=
    (actual_boundary_readout kind v hv n k3 hk r e).symm
  simp only [residueRow,residueCertificate,add_dotProduct,smul_dotProduct,
    smul_eq_mul,actual_selected_basis,hb,ThirdSourceTensorPhi1Finite811.actual_selected_moment]

def firstRow (family : Fin 6) (v : K) (n k3 : ℕ) (e : Fin 2) : Fin 174 → K :=
    (a0 v (v^n) ((v^k3)^2)+v^4*(v^n)^2*a1 v (v^n) ((v^k3)^2)) • selectedBasis (firstEven family) e+
    (b0 v (v^n) ((v^k3)^2)+v^4*(v^n)^2*b1 v (v^n) ((v^k3)^2)) • selectedBasis (firstOdd family) e-
    (v^4*(v^n)^2) • residueRow family v n k3 e

theorem actual_first_readout (family : Fin 6) (v : K) [Ore.QGeneric v]
    (hv : Transcendental ℚ v) (n k3 : ℕ) (hk : k3≤n) (e : Fin 2) :
    dotProduct (firstRow family v n k3 e) (actualCoupled174 v n k3) =
      firstRowCertificate family v n k3 e := by
  simp only [firstRow,firstRowCertificate,add_dotProduct,sub_dotProduct,smul_dotProduct,
    smul_eq_mul,actual_selected_basis,actual_residue_readout family v hv n k3 hk e]

def missingRow (family : Fin 6) (v : K) (n k3 : ℕ) (e : Fin 2) : Fin 174 → K :=
    ThirdSourceTensorPhi2MissingFinite811.C 0 v (v^n) 1 ((v^k3)^2) •
      selectedBasis (ThirdSourceTensorR2C5Actual811.selectedRow family) e+
    ThirdSourceTensorPhi2MissingFinite811.C 1 v (v^n) 1 ((v^k3)^2) •
      boundaryRow 0 v n k3 (ThirdSourceTensorR2C5Actual811.oddColumn family) e+
    ThirdSourceTensorPhi2MissingFinite811.C 2 v (v^n) 1 ((v^k3)^2) •
      boundaryRow 1 v n k3 (ThirdSourceTensorR2C5Actual811.oddColumn family) e

theorem actual_missing_readout (family : Fin 6) (v : K) [Ore.QGeneric v]
    (hv : Transcendental ℚ v) (n k3 : ℕ) (hk : k3≤n) (e : Fin 2) :
    dotProduct (missingRow family v n k3 e) (actualCoupled174 v n k3) =
      missingCertificate family v n k3 e := by
  have hb (kind : Fin 2) :
      dotProduct (boundaryRow kind v n k3 (ThirdSourceTensorR2C5Actual811.oddColumn family) e)
        (actualCoupled174 v n k3) = primitiveBoundary kind v n k3 e (ThirdSourceTensorR2C5Actual811.oddColumn family) :=
    (actual_boundary_readout kind v hv n k3 hk (ThirdSourceTensorR2C5Actual811.oddColumn family) e).symm
  simp only [missingRow,missingCertificate,add_dotProduct,smul_dotProduct,
    smul_eq_mul,actual_selected_basis,hb]

def secondRow (family : Fin 6) (v : K) (n k3 : ℕ) (e : Fin 2) : Fin 174 → K :=
    (a0 v (v^n) ((v^k3)^2)+v^2*a1 v (v^n) ((v^k3)^2)) • selectedBasis (secondEven family) e+
    missingRow family v n k3 e-v^2 • residueRow family v n k3 e

theorem actual_second_readout (family : Fin 6) (v : K) [Ore.QGeneric v]
    (hv : Transcendental ℚ v) (n k3 : ℕ) (hk : k3≤n) (e : Fin 2) :
    dotProduct (secondRow family v n k3 e) (actualCoupled174 v n k3) =
      secondRowCertificate family v n k3 e := by
  simp only [secondRow,secondRowCertificate,add_dotProduct,sub_dotProduct,smul_dotProduct,
    smul_eq_mul,actual_selected_basis,actual_missing_readout family v hv n k3 hk e,
    actual_residue_readout family v hv n k3 hk e]

def futureFirstRow (family : Fin 6) (v : K) (n k3 : ℕ) (e : Fin 2) : Fin 174 → K :=
  normalizedLeaf v (v^n) ((v^k3)^2) e 0 • firstRow family v n k3 0+
  normalizedLeaf v (v^n) ((v^k3)^2) e 1 • firstRow family v n k3 1

def futureSecondRow (family : Fin 6) (v : K) (n k3 : ℕ) (e : Fin 2) : Fin 174 → K :=
  normalizedLeaf v (v^n) ((v^k3)^2) e 0 • secondRow family v n k3 0+
  normalizedLeaf v (v^n) ((v^k3)^2) e 1 • secondRow family v n k3 1

theorem actual_future_first_row (family : Fin 6) (v : K) [Ore.QGeneric v]
    (hv : Transcendental ℚ v) (n k3 : ℕ) (hk : k3<n) (e : Fin 2) :
    actualCoupled174 v n (k3+1) (firstCoupled family e) =
      dotProduct (futureFirstRow family v n k3 e) (actualCoupled174 v n k3) := by
  rw [futureFirstRow,add_dotProduct,smul_dotProduct,smul_dotProduct]
  simp only [smul_eq_mul,actual_first_readout family v hv n k3 (Nat.le_of_lt hk)]
  exact ThirdSourceTensorPhi1Actual811.actual_future_coupled_certificate family v hv n k3 hk e

theorem actual_future_second_row (family : Fin 6) (v : K) [Ore.QGeneric v]
    (hv : Transcendental ℚ v) (n k3 : ℕ) (hk : k3<n) (e : Fin 2) :
    actualCoupled174 v n (k3+1) (secondCoupled family e) =
      dotProduct (futureSecondRow family v n k3 e) (actualCoupled174 v n k3) := by
  rw [futureSecondRow,add_dotProduct,smul_dotProduct,smul_dotProduct]
  simp only [smul_eq_mul,actual_second_readout family v hv n k3 (Nat.le_of_lt hk)]
  exact ThirdSourceTensorPhi2Transport811.actual_future_coupled_certificate family v hv n k3 hk e

#print axioms actual_residue_readout
#print axioms actual_missing_readout
#print axioms actual_first_readout
#print axioms actual_second_readout
#print axioms actual_future_first_row
#print axioms actual_future_second_row
end
end JonesRec.Holonomic.ThirdSourceTensorMomentRows174811

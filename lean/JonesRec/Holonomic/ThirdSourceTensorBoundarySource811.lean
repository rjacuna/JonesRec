import JonesRec.Holonomic.ThirdSourceTensorTopFamilyFinite811
import JonesRec.Holonomic.SecondSourceLower811
import JonesRec.Holonomic.SecondSourceTerminalBinding811
import JonesRec.Holonomic.TerminalFirstRecovery811
import JonesRec.Holonomic.PhysicalCoupledRow174811

/-! Express both true primitive faces in the actual coupled174 coordinates.
Coefficient rows are defined from the checked endpoint selectors; no saved
transport-matrix alias or vanishing premise is supplied. -/
namespace JonesRec.Holonomic.ThirdSourceTensorBoundarySource811
open ThirdSourceTensorCoreFinite811 ThirdSourceTensorTopFamilyFinite811
open ThirdCoupledSource811 ThirdEndpointSource811
open scoped Matrix BigOperators
noncomputable section
variable {K : Type*} [Field K] [Algebra ℚ K]
set_option autoImplicit false
set_option maxHeartbeats 2000000

def lowerRow (kind : Fin 2) (v : K) (n : ℕ) (r : Fin 22) (e : Fin 2) : Fin 32 → K :=
  SecondSourceTwoPrimitive811.actualPrimitive kind v n 0 •
    SecondSourceLower811.serializedLowerMatrix v (v^n) (finProdFinEquiv (r,e))

def upperRow (kind : Fin 2) (v : K) (n k3 : ℕ) (r : Fin 22) (e : Fin 2) : Fin 12 → K :=
  Matrix.vecMul
    (SecondSourceTwoPrimitiveCanonical811.canonicalProduct kind v (v^n) ((v^n)^2)
      ((v^k3)^2) (finProdFinEquiv (r,e)))
    (SecondSourceTerminalBinding811.originalSerializedPointMatrix v (v^n) ((v^k3)^2) *
      TerminalFirstRecovery811.recoveryMatrix16x12 v (v^n))

omit [Algebra ℚ K] in
theorem actual_lower_flux (kind : Fin 2) (v : K) [Ore.QGeneric v]
    (n k3 : ℕ) (r : Fin 22) (e : Fin 2) :
    SecondSourceTwoPrimitive811.actualFlux kind v n 0 k3 (finProdFinEquiv (r,e)) =
      dotProduct (lowerRow kind v n r e) (actualLowerFamily32 v n k3) := by
  unfold SecondSourceTwoPrimitive811.actualFlux
  rw [SecondSourceLower811.actual_lower_family v n k3]
  simp only [lowerRow, smul_dotProduct, Matrix.mulVec, smul_eq_mul]

theorem actual_upper_face (kind : Fin 2) (v : K) [Ore.QGeneric v]
    (hv : Transcendental ℚ v) (n k3 : ℕ) (hk : k3≤n) (r : Fin 22) (e : Fin 2) :
    dotProduct
      (ThirdSourceTensorCanonicalBinding811.coreProduct kind v (v^n) ((v^n)^2) ((v^k3)^2) r)
      (sourceSlice v n n k3 e) =
      dotProduct (upperRow kind v n k3 r e) (actualTerminalFamily12 v n k3) := by
  change dotProduct _ (fun s : Fin 22 => serializedSource44 v n n k3 (finProdFinEquiv (s,e))) = _
  rw [← product_contraction]
  rw [SecondSourceTerminalBinding811.actual_original_terminal_point v n k3 hk,
    TerminalFirstRecovery811.actual_terminal_matrix_recovery v hv n k3,
    Matrix.mulVec_mulVec]
  unfold upperRow
  rw [Matrix.dotProduct_mulVec]

def boundaryRow (kind : Fin 2) (v : K) (n k3 : ℕ) (r : Fin 22) (e : Fin 2) : Fin 174 → K :=
  Fin.append (0 : Fin 130 → K)
    (Fin.append (-lowerRow kind v n r e) (upperRow kind v n k3 r e))

theorem actual_boundary_readout (kind : Fin 2) (v : K) [Ore.QGeneric v]
    (hv : Transcendental ℚ v) (n k3 : ℕ) (hk : k3≤n) (r : Fin 22) (e : Fin 2) :
    primitiveBoundary kind v n k3 e r =
      dotProduct (boundaryRow kind v n k3 r e) (actualCoupled174 v n k3) := by
  unfold primitiveBoundary boundaryRow actualCoupled174
  rw [PhysicalCoupledRow174811.append_dotProduct,
    PhysicalCoupledRow174811.append_dotProduct]
  simp only [zero_dotProduct, zero_add, neg_dotProduct]
  rw [actual_upper_face kind v hv n k3 hk r e, actual_lower_flux kind v n k3 r e]
  ring

#print axioms actual_lower_flux
#print axioms actual_upper_face
#print axioms actual_boundary_readout
end
end JonesRec.Holonomic.ThirdSourceTensorBoundarySource811

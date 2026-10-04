import JonesRec.Holonomic.SavedUnitPhi0All811.C0Selected00.Actual
import JonesRec.Holonomic.SavedUnitPhi0All811.C1Selected01.Actual
import JonesRec.Holonomic.ThirdSourceTensorNodeAffine811
namespace JonesRec.Holonomic.SavedUnitPhi0Basis811
open ThirdSourceIndex811 ThirdSourceTensorNodeAffine811
open SavedUnitPhi0All811.C0Selected00.Actual
noncomputable section
variable {K : Type*} [Field K]
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000
theorem denominator_factor (v N Z : K) :
    leftDen v N Z = (N^2-Z)*(v^2*Z-1)^2 := by
  dsimp [leftDen,Recon.PolynomialCircuit.eval]
  ring
theorem coefficient_binding (v N Z : K) (h : Regular v N 1 Z) :
    leftNum v N Z / leftDen v N Z = a0 v N Z := by
  rw [denominator_factor]
  dsimp [leftNum,Recon.PolynomialCircuit.eval,a0,indexFactor,leafFlat,ChannelState811.upper]
  field_simp [h.N_ne,h.v_ne,h.x3_ne,h.quantum,h.self,h.interior,h.mixed] <;> ring
theorem second_basis_binding (v N Z : K) :
    SavedUnitPhi0All811.C1Selected01.Actual.leftNum v N Z /
      SavedUnitPhi0All811.C1Selected01.Actual.leftDen v N Z =
      leftNum v N Z / leftDen v N Z := by rfl
theorem actual_basis_binding (v : K) [Ore.QGeneric v] (n k : ℕ) (hk : k<n) :
    leftNum v (v^n) ((v^k)^2) / leftDen v (v^n) ((v^k)^2) =
      a0 v (v^n) ((v^k)^2) := by
  apply coefficient_binding
  simpa using regular_at v n 0 k hk
#print axioms coefficient_binding
#print axioms second_basis_binding
#print axioms actual_basis_binding
end
end JonesRec.Holonomic.SavedUnitPhi0Basis811

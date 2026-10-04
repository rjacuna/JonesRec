import JonesRec.Holonomic.ThirdSourceTensorSavedTopLiteral811
namespace JonesRec.Holonomic.ThirdSourceTensorSavedTopAffine811
open JonesRec.Holonomic.ThirdSourceTensorSavedTopLiteral811
open ThirdSourceTensorNodeAffine811 ThirdSourceIndex811
noncomputable section
variable {K : Type*} [Field K]
set_option autoImplicit false
set_option maxHeartbeats 2000000
theorem denominator0_factor (v N Z : K) : denominator0 v N Z=(N^2-Z)*(v^2*Z-1)^2 := by
  dsimp [denominator0,ThirdSourceTensorSavedTopLiteral811.xs,Recon.PolynomialCircuit.eval]
  ring
theorem coefficient0_binding (v N Z : K) (h : Regular v N 1 Z) :
    coefficient0 v N Z=a0 v N Z+v^4*N^2*a1 v N Z := by
  unfold coefficient0
  rw [denominator0_factor]
  dsimp [numerator0,ThirdSourceTensorSavedTopLiteral811.xs,Recon.PolynomialCircuit.eval,a0,a1,b0,b1,indexFactor,leafFlat,ChannelState811.upper]
  field_simp [h.N_ne,h.v_ne,h.x3_ne,h.quantum,h.self,h.interior,h.mixed,h.color3] <;> ring
#print axioms coefficient0_binding
theorem denominator1_factor (v N Z : K) : denominator1 v N Z=N^2*v^2*((N^2-Z)*(v^2*Z-1)^2) := by
  dsimp [denominator1,ThirdSourceTensorSavedTopLiteral811.xs,Recon.PolynomialCircuit.eval]
  ring
theorem coefficient1_binding (v N Z : K) (h : Regular v N 1 Z) :
    coefficient1 v N Z=b0 v N Z+v^4*N^2*b1 v N Z := by
  unfold coefficient1
  rw [denominator1_factor]
  dsimp [numerator1,ThirdSourceTensorSavedTopLiteral811.xs,Recon.PolynomialCircuit.eval,a0,a1,b0,b1,indexFactor,leafFlat,ChannelState811.upper]
  field_simp [h.N_ne,h.v_ne,h.x3_ne,h.quantum,h.self,h.interior,h.mixed,h.color3] <;> ring
#print axioms coefficient1_binding
end
end JonesRec.Holonomic.ThirdSourceTensorSavedTopAffine811

import JonesRec.Skein.K811PhysicalColorLowerActualLiterals
namespace JonesRec.Skein.K811PhysicalColorLowerAll32
open K811PhysicalColorLowerActualLiterals K811PhysicalColorLowerCoefficients
open K811PhysicalColorLowerDomain K811PhysicalColorLowerMatrix K811PhysicalOffset1Literals
open Holonomic.PhysicalSecondPrimitiveData811 Holonomic.PhysicalCoupledRow174811
set_option maxHeartbeats 0
set_option maxRecDepth 100000
noncomputable section
variable {K : Type*} [Field K] [Algebra ℚ K]
local instance : CharZero K := algebraRat.charZero K
/-- All32 true lower channels equal the original frozen C174 coefficient addresses. -/
theorem lower32_literals (v N Z : K) (h : LowerRegular v N Z) (j : Fin 32) :
    lowerRow32 v N (originalPrimitiveRow v N 1 Z) j =
      Recon.RationalCircuit.eval ![v,N,Z] (originalInput ⟨130+j.val,by omega⟩) := by
  rw [actual_lower_model]
  fin_cases j
  · convert lower_literal0 v N Z h using 1 <;> rfl
  · convert lower_literal0 v N Z h using 1 <;> rfl
  · convert lower_literal2 v N Z h using 1 <;> rfl
  · convert lower_literal2 v N Z h using 1 <;> rfl
  · convert lower_literal4 v N Z h using 1 <;> rfl
  · convert lower_literal4 v N Z h using 1 <;> rfl
  · convert lower_literal6 v N Z h using 1 <;> rfl
  · convert lower_literal6 v N Z h using 1 <;> rfl
  · convert lower_literal8 v N Z h using 1 <;> rfl
  · convert lower_literal8 v N Z h using 1 <;> rfl
  · convert lower_literal10 v N Z h using 1 <;> rfl
  · convert lower_literal10 v N Z h using 1 <;> rfl
  · convert lower_literal0 v N Z h using 1 <;> rfl
  · convert lower_literal0 v N Z h using 1 <;> rfl
  · convert lower_literal14 v N Z h using 1 <;> rfl
  · convert lower_literal14 v N Z h using 1 <;> rfl
  · convert lower_literal4 v N Z h using 1 <;> rfl
  · convert lower_literal4 v N Z h using 1 <;> rfl
  · convert lower_literal18 v N Z h using 1 <;> rfl
  · convert lower_literal18 v N Z h using 1 <;> rfl
  · convert lower_literal0 v N Z h using 1 <;> rfl
  · convert lower_literal0 v N Z h using 1 <;> rfl
  · convert lower_literal22 v N Z h using 1 <;> rfl
  · convert lower_literal22 v N Z h using 1 <;> rfl
  · convert lower_literal8 v N Z h using 1 <;> rfl
  · convert lower_literal8 v N Z h using 1 <;> rfl
  · convert lower_literal26 v N Z h using 1 <;> rfl
  · convert lower_literal26 v N Z h using 1 <;> rfl
  · convert lower_literal28 v N Z h using 1 <;> rfl
  · convert lower_literal28 v N Z h using 1 <;> rfl
  · convert lower_literal30 v N Z h using 1 <;> rfl
  · convert lower_literal30 v N Z h using 1 <;> rfl
theorem actual_lower32_literals (v : K) (hv : Transcendental ℚ v) (n k3 : ℕ) (j : Fin 32) :
    lowerRow32 v (v^n) (originalPrimitiveRow v (v^n) 1 (v^(2*k3))) j =
      Recon.RationalCircuit.eval ![v,v^n,v^(2*k3)] (originalInput ⟨130+j.val,by omega⟩) := by
  exact lower32_literals _ _ _ (lower_regular_at v hv n k3) j
#print axioms lower32_literals
#print axioms actual_lower32_literals
end
end JonesRec.Skein.K811PhysicalColorLowerAll32

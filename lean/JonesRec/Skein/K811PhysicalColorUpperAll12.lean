import JonesRec.Skein.K811PhysicalColorUpperActualLiterals
namespace JonesRec.Skein.K811PhysicalColorUpperAll12
open K811PhysicalColorUpperSharedFractions K811PhysicalColorUpperActualLiterals K811PhysicalColorUpperModel K811PhysicalColorUpperDomain K811PhysicalOffset1Literals
open Holonomic.PhysicalCoupledRow174811 Holonomic.PhysicalSecondPrimitiveTopCoefficients811
set_option maxHeartbeats 0
set_option maxRecDepth 100000
noncomputable section
variable {K : Type*} [Field K] [Algebra ℚ K]
theorem upper12_literals (v N Z : K) (h : UpperRegular v N Z) (hv : v ≠ 0) (j : Fin 12) : upperModel v N Z j = Recon.RationalCircuit.eval ![v,N,Z] (originalInput ⟨162+j.val,by omega⟩) := by
  fin_cases j
  · exact upper_literal0 v N Z h hv
  · exact upper_literal1 v N Z h hv
  · exact upper_literal2 v N Z h hv
  · exact upper_literal3 v N Z h hv
  · exact upper_literal4 v N Z h hv
  · exact upper_literal5 v N Z h hv
  · exact upper_literal6 v N Z h hv
  · exact upper_literal7 v N Z h hv
  · exact upper_literal8 v N Z h hv
  · exact upper_literal9 v N Z h hv
  · exact upper_literal10 v N Z h hv
  · exact upper_literal11 v N Z h hv
theorem actual_upper12_literals (v : K) [Ore.QGeneric v] (hv : Transcendental ℚ v) (n k3 : ℕ) (hk : k3≤n) (j : Fin 12) :
    upperRow12 v n k3 (canonicalTop12 v (v^n) ((v^k3)^2)) j =
      Recon.RationalCircuit.eval ![v,v^n,(v^k3)^2] (originalInput ⟨162+j.val,by omega⟩) := by
  rw [actual_upper_model]
  apply upper12_literals
  · have hz : (v^k3)^2 = v^(2*k3) := by rw [← pow_mul,Nat.mul_comm]
    rw [hz]
    exact upper_regular_at v hv n k3 hk
  · exact Ore.QGeneric.ne_zero
#print axioms upper12_literals
#print axioms actual_upper12_literals
end
end JonesRec.Skein.K811PhysicalColorUpperAll12

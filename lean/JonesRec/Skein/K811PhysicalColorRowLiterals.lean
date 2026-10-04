import JonesRec.Skein.K811PhysicalColorLowerAll32
import JonesRec.Skein.K811PhysicalColorUpperAll12
namespace JonesRec.Skein.K811PhysicalColorRowLiterals
open K811PhysicalOffset1Literals K811PhysicalColorLowerAll32 K811PhysicalColorUpperAll12
open Holonomic.PhysicalCoupledRow174811 Holonomic.PhysicalSecondPrimitiveData811
open Holonomic.PhysicalSecondPrimitiveTopCoefficients811
set_option maxHeartbeats 0
set_option maxRecDepth 100000
noncomputable section
variable {K : Type*} [Field K] [Algebra ℚ K]
/-- The quotient130 coefficients are the first130 entries of the immutable literal row. -/
def literalQuotient130 (v N Z : K) (j : Fin 130) : K :=
  Recon.RationalCircuit.eval ![v,N,Z] (originalInput ⟨j.val,by omega⟩)
/-- Equality of the actual lower/upper coefficient construction and the stored
row. The finite-source color law additionally needs interior and terminal proofs. -/
theorem actual_color_row_literals (v : K) [Ore.QGeneric v]
    (hv : Transcendental ℚ v) (n k3 : ℕ) (hk : k3≤n) :
    colorRow174 v n k3 (literalQuotient130 v (v^n) ((v^k3)^2))
      (originalPrimitiveRow v (v^n) 1 ((v^k3)^2))
      (canonicalTop12 v (v^n) ((v^k3)^2)) =
    fun j => Recon.RationalCircuit.eval ![v,v^n,(v^k3)^2] (originalInput j) := by
  funext j
  unfold colorRow174
  refine Fin.addCases (m:=130) (n:=44) (fun i => ?_) (fun i => ?_) j
  · simp only [Fin.append_left,literalQuotient130]
    rfl
  · refine Fin.addCases (m:=32) (n:=12) (fun k => ?_) (fun k => ?_) i
    · simp only [Fin.append_right,Fin.append_left]
      have hz : (v^k3)^2=v^(2*k3) := by rw [← pow_mul,Nat.mul_comm]
      rw [hz]
      exact actual_lower32_literals v hv n k3 k
    · simp only [Fin.append_right]
      have hi : Fin.natAdd 130 (Fin.natAdd 32 k) = (⟨162+k.val,by omega⟩ : Fin 174) := by
        apply Fin.ext
        change 130+(32+k.val)=162+k.val
        omega
      rw [hi]
      exact actual_upper12_literals v hv n k3 hk k
#print axioms actual_color_row_literals
end
end JonesRec.Skein.K811PhysicalColorRowLiterals

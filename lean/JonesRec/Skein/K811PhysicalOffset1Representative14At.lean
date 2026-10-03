import JonesRec.Skein.K811PhysicalOffset1LiteralDomain
namespace JonesRec.Skein.K811PhysicalOffset1Representative14At
open K811PhysicalOffset1Literals K811PhysicalOffset1LiteralGuards
open K811PhysicalOffset1LiteralDomain K811PhysicalOffset1Representative14
set_option maxHeartbeats 0
noncomputable section
variable {K : Type*} [Field K] [Algebra ℚ K]
theorem expression_regular (v N Z : K) (h : OriginalRegular v N Z) :
    Recon.RationalCircuit.Regular ![v,N,Z] output := by
  exact ⟨⟨⟨input_regular 14 v N Z h,⟨True.intro,⟨output_regular 0 14 v N Z h,shape0_regular v N Z⟩⟩⟩,
    ⟨True.intro,⟨output_regular 1 14 v N Z h,shape1_regular v N Z h⟩⟩⟩,
    ⟨True.intro,⟨output_regular 4 14 v N Z h,shape4_regular v N Z h⟩⟩⟩
theorem literal_reduction (v N Z : K) (h : OriginalRegular v N Z) :
    Recon.RationalCircuit.eval ![v,N,Z] (originalInput 14) =
      Recon.RationalCircuit.eval ![v,N,Z] (originalOutput 0 14) +
      Recon.RationalCircuit.eval ![v,N,Z] (originalOutput 1 14) * (1/(Z-1/(v^4*N^2))) +
      Recon.RationalCircuit.eval ![v,N,Z] (originalOutput 4 14) * (1/(Z-1/2)) := by
  have hz := rational_output_zero ![v,N,Z] (expression_regular v N Z h)
  change (Recon.RationalCircuit.eval ![v,N,Z] (originalInput 14) +
    (((-1:ℤ):K))*(Recon.RationalCircuit.eval ![v,N,Z] (originalOutput 0 14)*Recon.RationalCircuit.eval ![v,N,Z] shape0)) +
    (((-1:ℤ):K))*(Recon.RationalCircuit.eval ![v,N,Z] (originalOutput 1 14)*Recon.RationalCircuit.eval ![v,N,Z] shape1) +
    (((-1:ℤ):K))*(Recon.RationalCircuit.eval ![v,N,Z] (originalOutput 4 14)*Recon.RationalCircuit.eval ![v,N,Z] shape4) = 0 at hz
  have hv : v ≠ 0 := by simpa using h.f1
  have hN : N ≠ 0 := by simpa using h.f0
  rw [shape0_eval,shape1_eval v N Z hv hN,shape4_eval] at hz
  linear_combination hz
theorem literal_reduction_at (v : K) (hv : Transcendental ℚ v) (n k : ℕ) :
    Recon.RationalCircuit.eval ![v,v^n,v^(2*k)] (originalInput 14) =
      Recon.RationalCircuit.eval ![v,v^n,v^(2*k)] (originalOutput 0 14) +
      Recon.RationalCircuit.eval ![v,v^n,v^(2*k)] (originalOutput 1 14) * (1/(v^(2*k)-1/(v^4*(v^n)^2))) +
      Recon.RationalCircuit.eval ![v,v^n,v^(2*k)] (originalOutput 4 14) * (1/(v^(2*k)-1/2)) :=
  literal_reduction v (v^n) (v^(2*k)) (original_regular_at v hv n k)
#print axioms expression_regular
#print axioms literal_reduction_at
end
end JonesRec.Skein.K811PhysicalOffset1Representative14At

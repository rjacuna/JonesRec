import JonesRec.Skein.K811PhysicalOffset1LiteralDomain
import JonesRec.Skein.K811PhysicalOffset1Representative14
import JonesRec.Skein.K811PhysicalOffset1Representative50
import JonesRec.Skein.K811PhysicalOffset1Representative56
import JonesRec.Skein.K811PhysicalOffset1Representative60
import JonesRec.Skein.K811PhysicalOffset1Representative62
import JonesRec.Skein.K811PhysicalOffset1Representative64
import JonesRec.Skein.K811PhysicalOffset1Representative68
import JonesRec.Skein.K811PhysicalOffset1Representative76
import JonesRec.Skein.K811PhysicalOffset1Representative84
import JonesRec.Skein.K811PhysicalOffset1Representative88
import JonesRec.Skein.K811PhysicalOffset1Representative92
import JonesRec.Skein.K811PhysicalOffset1Representative94
import JonesRec.Skein.K811PhysicalOffset1Representative96
import JonesRec.Skein.K811PhysicalOffset1Representative98
import JonesRec.Skein.K811PhysicalOffset1Representative100
import JonesRec.Skein.K811PhysicalOffset1Representative104
import JonesRec.Skein.K811PhysicalOffset1Representative112
import JonesRec.Skein.K811PhysicalOffset1Representative126
import JonesRec.Skein.K811PhysicalOffset1Representative128
import JonesRec.Skein.K811PhysicalOffset1Representative132
import JonesRec.Skein.K811PhysicalOffset1Representative134
import JonesRec.Skein.K811PhysicalOffset1Representative136
import JonesRec.Skein.K811PhysicalOffset1Representative144
import JonesRec.Skein.K811PhysicalOffset1Representative152
import JonesRec.Skein.K811PhysicalOffset1Representative158
import JonesRec.Skein.K811PhysicalOffset1Representative160
import JonesRec.Skein.K811PhysicalOffset1Representative162
import JonesRec.Skein.K811PhysicalOffset1Representative168
import JonesRec.Skein.K811PhysicalOffset1Representative172
namespace JonesRec.Skein.K811PhysicalOffset1RemainingScalar
open K811PhysicalOffset1Literals K811PhysicalOffset1LiteralGuards K811PhysicalOffset1LiteralDomain
set_option maxHeartbeats 0
noncomputable section
variable {K : Type*} [Field K] [Algebra ℚ K]
abbrev shape0 := K811PhysicalOffset1Representative14.shape0
abbrev shape1 := K811PhysicalOffset1Representative14.shape1
abbrev shape4 := K811PhysicalOffset1Representative14.shape4
def remaining : Fin 29 → Fin 174 := ![14, 50, 56, 60, 62, 64, 68, 76, 84, 88, 92, 94, 96, 98, 100, 104, 112, 126, 128, 132, 134, 136, 144, 152, 158, 160, 162, 168, 172]
def residual (j : Fin 174) : Recon.RationalCircuit.Expr 3 :=
  .add (.add (.add (originalInput j) (.mul (.int (-1)) (.mul (originalOutput 0 j) shape0)))
    (.mul (.int (-1)) (.mul (originalOutput 1 j) shape1)))
    (.mul (.int (-1)) (.mul (originalOutput 4 j) shape4))
theorem expression_regular (j : Fin 174) (v N Z : K) (h : OriginalRegular v N Z) :
    Recon.RationalCircuit.Regular ![v,N,Z] (residual j) := by
  exact ⟨⟨⟨input_regular j v N Z h,⟨True.intro,⟨output_regular 0 j v N Z h,shape0_regular v N Z⟩⟩⟩,
    ⟨True.intro,⟨output_regular 1 j v N Z h,shape1_regular v N Z h⟩⟩⟩,
    ⟨True.intro,⟨output_regular 4 j v N Z h,shape4_regular v N Z h⟩⟩⟩
theorem remaining_zero (c : Fin 29) (v N Z : K) (h : OriginalRegular v N Z) :
    Recon.RationalCircuit.eval ![v,N,Z] (residual (remaining c)) = 0 := by
  fin_cases c
  · exact K811PhysicalOffset1Representative14.rational_output_zero ![v,N,Z] (expression_regular 14 v N Z h)
  · exact K811PhysicalOffset1Representative50.rational_output_zero ![v,N,Z] (expression_regular 50 v N Z h)
  · exact K811PhysicalOffset1Representative56.rational_output_zero ![v,N,Z] (expression_regular 56 v N Z h)
  · exact K811PhysicalOffset1Representative60.rational_output_zero ![v,N,Z] (expression_regular 60 v N Z h)
  · exact K811PhysicalOffset1Representative62.rational_output_zero ![v,N,Z] (expression_regular 62 v N Z h)
  · exact K811PhysicalOffset1Representative64.rational_output_zero ![v,N,Z] (expression_regular 64 v N Z h)
  · exact K811PhysicalOffset1Representative68.rational_output_zero ![v,N,Z] (expression_regular 68 v N Z h)
  · exact K811PhysicalOffset1Representative76.rational_output_zero ![v,N,Z] (expression_regular 76 v N Z h)
  · exact K811PhysicalOffset1Representative84.rational_output_zero ![v,N,Z] (expression_regular 84 v N Z h)
  · exact K811PhysicalOffset1Representative88.rational_output_zero ![v,N,Z] (expression_regular 88 v N Z h)
  · exact K811PhysicalOffset1Representative92.rational_output_zero ![v,N,Z] (expression_regular 92 v N Z h)
  · exact K811PhysicalOffset1Representative94.rational_output_zero ![v,N,Z] (expression_regular 94 v N Z h)
  · exact K811PhysicalOffset1Representative96.rational_output_zero ![v,N,Z] (expression_regular 96 v N Z h)
  · exact K811PhysicalOffset1Representative98.rational_output_zero ![v,N,Z] (expression_regular 98 v N Z h)
  · exact K811PhysicalOffset1Representative100.rational_output_zero ![v,N,Z] (expression_regular 100 v N Z h)
  · exact K811PhysicalOffset1Representative104.rational_output_zero ![v,N,Z] (expression_regular 104 v N Z h)
  · exact K811PhysicalOffset1Representative112.rational_output_zero ![v,N,Z] (expression_regular 112 v N Z h)
  · exact K811PhysicalOffset1Representative126.rational_output_zero ![v,N,Z] (expression_regular 126 v N Z h)
  · exact K811PhysicalOffset1Representative128.rational_output_zero ![v,N,Z] (expression_regular 128 v N Z h)
  · exact K811PhysicalOffset1Representative132.rational_output_zero ![v,N,Z] (expression_regular 132 v N Z h)
  · exact K811PhysicalOffset1Representative134.rational_output_zero ![v,N,Z] (expression_regular 134 v N Z h)
  · exact K811PhysicalOffset1Representative136.rational_output_zero ![v,N,Z] (expression_regular 136 v N Z h)
  · exact K811PhysicalOffset1Representative144.rational_output_zero ![v,N,Z] (expression_regular 144 v N Z h)
  · exact K811PhysicalOffset1Representative152.rational_output_zero ![v,N,Z] (expression_regular 152 v N Z h)
  · exact K811PhysicalOffset1Representative158.rational_output_zero ![v,N,Z] (expression_regular 158 v N Z h)
  · exact K811PhysicalOffset1Representative160.rational_output_zero ![v,N,Z] (expression_regular 160 v N Z h)
  · exact K811PhysicalOffset1Representative162.rational_output_zero ![v,N,Z] (expression_regular 162 v N Z h)
  · exact K811PhysicalOffset1Representative168.rational_output_zero ![v,N,Z] (expression_regular 168 v N Z h)
  · exact K811PhysicalOffset1Representative172.rational_output_zero ![v,N,Z] (expression_regular 172 v N Z h)
theorem literal_reduction (c : Fin 29) (v N Z : K) (h : OriginalRegular v N Z) :
    Recon.RationalCircuit.eval ![v,N,Z] (originalInput (remaining c)) =
      Recon.RationalCircuit.eval ![v,N,Z] (originalOutput 0 (remaining c)) +
      Recon.RationalCircuit.eval ![v,N,Z] (originalOutput 1 (remaining c)) * (1/(Z-1/(v^4*N^2))) +
      Recon.RationalCircuit.eval ![v,N,Z] (originalOutput 4 (remaining c)) * (1/(Z-1/2)) := by
  have hz := remaining_zero c v N Z h
  change (Recon.RationalCircuit.eval ![v,N,Z] (originalInput (remaining c)) +
    (((-1:ℤ):K))*(Recon.RationalCircuit.eval ![v,N,Z] (originalOutput 0 (remaining c))*Recon.RationalCircuit.eval ![v,N,Z] shape0)) +
    (((-1:ℤ):K))*(Recon.RationalCircuit.eval ![v,N,Z] (originalOutput 1 (remaining c))*Recon.RationalCircuit.eval ![v,N,Z] shape1) +
    (((-1:ℤ):K))*(Recon.RationalCircuit.eval ![v,N,Z] (originalOutput 4 (remaining c))*Recon.RationalCircuit.eval ![v,N,Z] shape4) = 0 at hz
  have hv : v ≠ 0 := by simpa using h.f1
  have hN : N ≠ 0 := by simpa using h.f0
  rw [shape0_eval,shape1_eval v N Z hv hN,shape4_eval] at hz
  linear_combination hz
theorem literal_reduction_at (c : Fin 29) (v : K) (hv : Transcendental ℚ v) (n k : ℕ) :
    Recon.RationalCircuit.eval ![v,v^n,v^(2*k)] (originalInput (remaining c)) =
      Recon.RationalCircuit.eval ![v,v^n,v^(2*k)] (originalOutput 0 (remaining c)) +
      Recon.RationalCircuit.eval ![v,v^n,v^(2*k)] (originalOutput 1 (remaining c)) * (1/(v^(2*k)-1/(v^4*(v^n)^2))) +
      Recon.RationalCircuit.eval ![v,v^n,v^(2*k)] (originalOutput 4 (remaining c)) * (1/(v^(2*k)-1/2)) :=
  literal_reduction c v (v^n) (v^(2*k)) (original_regular_at v hv n k)

#print axioms remaining_zero
#print axioms literal_reduction_at
end
end JonesRec.Skein.K811PhysicalOffset1RemainingScalar

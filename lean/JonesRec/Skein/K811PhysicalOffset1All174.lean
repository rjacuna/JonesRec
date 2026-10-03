import JonesRec.Skein.K811PhysicalOffset1RemainingScalar
import JonesRec.Skein.K811PhysicalOffset1Class2Source
namespace JonesRec.Skein.K811PhysicalOffset1All174
open K811PhysicalOffset1Literals K811PhysicalOffset1Classes
open K811PhysicalOffset1RemainingScalar K811PhysicalOffset1LiteralSourceClasses
open scoped BigOperators
set_option maxHeartbeats 0
set_option maxRecDepth 100000
noncomputable section
variable {K : Type*} [Field K] [Algebra ℚ K]
theorem representative_cases : ∀ j : Fin 174,
    representative j = 0 ∨ representative j = 2 ∨ representative j = 8 ∨
      ∃ c : Fin 29, representative j = remaining c := by decide +kernel
def coefficientIds : Fin 69 → ℕ := ![31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99]
theorem output_code_cover : ∀ (k : Fin 6) (j : Fin 174),
    outputCode k j = none ∨ ∃ c : Fin 69, outputCode k j = some (coefficientIds c) := by decide +kernel
theorem coefficient_independent (c : Fin 69) (v N Z : K) :
    Recon.RationalCircuit.eval ![v,N,Z] (literalFraction (coefficientIds c)) =
      Recon.RationalCircuit.eval ![v,N,1] (literalFraction (coefficientIds c)) := by
  fin_cases c <;> rfl
theorem output_independent (k : Fin 6) (j : Fin 174) (v N Z : K) :
    Recon.RationalCircuit.eval ![v,N,Z] (originalOutput k j) =
      Recon.RationalCircuit.eval ![v,N,1] (originalOutput k j) := by
  rcases output_code_cover k j with h | ⟨c,h⟩
  · simp [originalOutput,h,decode,Recon.RationalCircuit.eval]
  · simpa [originalOutput,h,decode] using coefficient_independent c v N Z
theorem scalar0_at (v : K) (hv : Transcendental ℚ v) (n k : ℕ) :
    Recon.RationalCircuit.eval ![v,v^n,v^(2*k)] (originalInput 0) =
      Recon.RationalCircuit.eval ![v,v^n,v^(2*k)] (originalOutput 0 0) +
      Recon.RationalCircuit.eval ![v,v^n,v^(2*k)] (originalOutput 1 0) * (1/(v^(2*k)-1/(v^4*(v^n)^2))) +
      Recon.RationalCircuit.eval ![v,v^n,v^(2*k)] (originalOutput 4 0) * (1/(v^(2*k)-1/2)) := by
  change Recon.RationalCircuit.eval _ fraction0 = Recon.RationalCircuit.eval _ fraction31 +
    Recon.RationalCircuit.eval _ fraction32 * _ + Recon.RationalCircuit.eval _ (.int 0) * _
  rw [fraction0_eval,fraction31_eval,fraction32_eval]
  simp only [Recon.RationalCircuit.eval,Int.cast_zero,zero_mul,add_zero]
  exact Holonomic.PhysicalReductionOffset1Coordinate0Witness811.actual_original_coefficient_reduction_at v hv n k
theorem scalar2_at (v : K) (hv : Transcendental ℚ v) (n k : ℕ) :
    Recon.RationalCircuit.eval ![v,v^n,v^(2*k)] (originalInput 2) =
      Recon.RationalCircuit.eval ![v,v^n,v^(2*k)] (originalOutput 0 2) +
      Recon.RationalCircuit.eval ![v,v^n,v^(2*k)] (originalOutput 1 2) * (1/(v^(2*k)-1/(v^4*(v^n)^2))) +
      Recon.RationalCircuit.eval ![v,v^n,v^(2*k)] (originalOutput 4 2) * (1/(v^(2*k)-1/2)) := by
  change Recon.RationalCircuit.eval _ fraction1 = Recon.RationalCircuit.eval _ fraction32 +
    Recon.RationalCircuit.eval _ fraction33 * _ + Recon.RationalCircuit.eval _ (.int 0) * _
  rw [K811PhysicalOffset1Class2Source.fraction1_eval,K811PhysicalOffset1Class2Source.fraction32_coordinate2,
    K811PhysicalOffset1Class2Source.fraction33_eval]
  simp only [Recon.RationalCircuit.eval,Int.cast_zero,zero_mul,add_zero]
  exact Holonomic.PhysicalReductionOffset1Coordinate2Witness811.actual_original_coefficient_reduction_at v hv n k
theorem scalar_at (v : K) (hv : Transcendental ℚ v) (n k : ℕ) (j : Fin 174) :
    Recon.RationalCircuit.eval ![v,v^n,v^(2*k)] (originalInput j) =
      Recon.RationalCircuit.eval ![v,v^n,v^(2*k)] (originalOutput 0 j) +
      Recon.RationalCircuit.eval ![v,v^n,v^(2*k)] (originalOutput 1 j) * (1/(v^(2*k)-1/(v^4*(v^n)^2))) +
      Recon.RationalCircuit.eval ![v,v^n,v^(2*k)] (originalOutput 4 j) * (1/(v^(2*k)-1/2)) := by
  rw [input_alias j,output_alias 0 j,output_alias 1 j,output_alias 4 j]
  rcases representative_cases j with h | h | h | ⟨c,h⟩
  · rw [h]; exact scalar0_at v hv n k
  · rw [h]; exact scalar2_at v hv n k
  · rw [h]
    change Recon.RationalCircuit.eval _ (.int 0) = Recon.RationalCircuit.eval _ (.int 0) +
      Recon.RationalCircuit.eval _ (.int 0) * _ + Recon.RationalCircuit.eval _ (.int 0) * _
    simp [Recon.RationalCircuit.eval]
  · rw [h]; exact literal_reduction_at c v hv n k

def moment4 (v : K) (n : ℕ) (j : Fin 174) : K :=
  ∑ k ∈ Finset.range (n+1), (1/(v^(2*k)-1/2)) * Holonomic.ThirdCoupledSource811.actualCoupled174 v n k j
/-- All true source channels and every finite-box endpoint are retained.
This reduces the pinned literal Crow; identifying that Crow with the actual
color/source matrix is separate, and no annihilation premise is used. -/
theorem actual_old_contribution (v : K) (hv : Transcendental ℚ v) (n : ℕ) (j : Fin 174) :
    oldContribution v n j =
      Recon.RationalCircuit.eval ![v,v^n,1] (originalOutput 0 j) * moment0 v n j +
      Recon.RationalCircuit.eval ![v,v^n,1] (originalOutput 1 j) * moment1 v n j +
      Recon.RationalCircuit.eval ![v,v^n,1] (originalOutput 4 j) * moment4 v n j := by
  unfold oldContribution moment0 moment1 moment4
  simp_rw [scalar_at v hv n,output_independent,add_mul,mul_assoc]
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib]
  simp only [← Finset.mul_sum]
theorem actual_full_old_box (v : K) (hv : Transcendental ℚ v) (n : ℕ) :
    ∑ j : Fin 174, oldContribution v n j =
      (∑ j : Fin 174, Recon.RationalCircuit.eval ![v,v^n,1] (originalOutput 0 j) * moment0 v n j) +
      (∑ j : Fin 174, Recon.RationalCircuit.eval ![v,v^n,1] (originalOutput 1 j) * moment1 v n j) +
      (∑ j : Fin 174, Recon.RationalCircuit.eval ![v,v^n,1] (originalOutput 4 j) * moment4 v n j) := by
  simp_rw [actual_old_contribution v hv n]
  simp only [Finset.sum_add_distrib]
#print axioms scalar_at
#print axioms output_independent
#print axioms actual_old_contribution
#print axioms actual_full_old_box
end
end JonesRec.Skein.K811PhysicalOffset1All174

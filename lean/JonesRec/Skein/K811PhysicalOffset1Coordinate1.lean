import JonesRec.Holonomic.PhysicalReductionOffset1Coordinate1Witness811
import JonesRec.Holonomic.ThirdSourceReadout811

/-! The original offset-one coordinate-one scalar reducer acts on the literal
coupled source, over its complete old outer box. Output offsets one and175
are moment blocks of the same coupled coordinate one, not two coupled slots.
This is one source contribution, not the complete1319-coordinate color map. -/
namespace JonesRec.Skein.K811PhysicalOffset1Coordinate1
open Holonomic.PhysicalReductionOffset1Coordinate1Witness811
open Holonomic.PhysicalFirstLiteral811 Holonomic.ThirdCoupledSource811
open scoped BigOperators
noncomputable section
variable {K : Type*} [Field K]

private theorem coefficient1_constant (v N Z : K) :
    outputCoefficient1 v N Z = outputCoefficient1 v N 1 := by rfl
private theorem coefficient175_constant (v N Z : K) :
    outputCoefficient175 v N Z = outputCoefficient175 v N 1 := by rfl

def oldInputContribution (v : K) (n : ℕ) : K :=
  ∑ k ∈ Finset.range (n+1),
    (numerator0_1 v (v^n) (v^(2*k)) / denominator0_1 v (v^n) (v^(2*k))) *
      actualCoupled174 v n k 1

def sourceMoment0 (v : K) (n : ℕ) : K :=
  ∑ k ∈ Finset.range (n+1), actualCoupled174 v n k 1

def sourceMoment1 (v : K) (n : ℕ) : K :=
  ∑ k ∈ Finset.range (n+1),
    (1/(v^(2*k)-1/(v^4*(v^n)^2))) * actualCoupled174 v n k 1

variable [Algebra ℚ K]

/-- Actual source-coordinate reduction, with every old-box endpoint retained.
The transcendence guard supplies each original denominator independently of
source values. No source-zero or annihilation premise is used. -/
theorem actual_old_box_reduction (v : K) (hv : Transcendental ℚ v) (n : ℕ) :
    oldInputContribution v n =
      outputCoefficient1 v (v^n) 1 * sourceMoment0 v n +
      outputCoefficient175 v (v^n) 1 * sourceMoment1 v n := by
  unfold oldInputContribution sourceMoment0 sourceMoment1
  simp_rw [actual_original_coefficient_reduction_at v hv n]
  simp_rw [coefficient1_constant, coefficient175_constant, add_mul, mul_assoc]
  rw [Finset.sum_add_distrib]
  simp only [← Finset.mul_sum]

#print axioms actual_old_box_reduction
end
end JonesRec.Skein.K811PhysicalOffset1Coordinate1

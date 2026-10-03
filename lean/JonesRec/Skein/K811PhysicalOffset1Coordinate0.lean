import JonesRec.Holonomic.PhysicalReductionOffset1Coordinate0Witness811
import JonesRec.Holonomic.ThirdSourceReadout811

/-! The original offset-one coordinate-zero scalar reducer acts on the literal
coupled source, over its complete old outer box. Output offsets zero and174
are moment blocks of the same coupled coordinate zero, not two coupled slots.
This is one source contribution, not the complete1319-coordinate color map. -/
namespace JonesRec.Skein.K811PhysicalOffset1Coordinate0
open Holonomic.PhysicalReductionOffset1Coordinate0Witness811
open Holonomic.PhysicalFirstLiteral811 Holonomic.ThirdCoupledSource811
open scoped BigOperators
noncomputable section
variable {K : Type*} [Field K]

private theorem coefficient0_constant (v N Z : K) :
    outputCoefficient0 v N Z = outputCoefficient0 v N 1 := by rfl
private theorem coefficient174_constant (v N Z : K) :
    outputCoefficient174 v N Z = outputCoefficient174 v N 1 := by rfl

def oldInputContribution (v : K) (n : ℕ) : K :=
  ∑ k ∈ Finset.range (n+1),
    (numerator0_1 v (v^n) (v^(2*k)) / denominator0_1 v (v^n) (v^(2*k))) *
      actualCoupled174 v n k 0

def sourceMoment0 (v : K) (n : ℕ) : K :=
  ∑ k ∈ Finset.range (n+1), actualCoupled174 v n k 0

def sourceMoment1 (v : K) (n : ℕ) : K :=
  ∑ k ∈ Finset.range (n+1),
    (1/(v^(2*k)-1/(v^4*(v^n)^2))) * actualCoupled174 v n k 0

variable [Algebra ℚ K]

/-- Actual source-coordinate reduction, with every old-box endpoint retained.
The transcendence guard supplies each original denominator independently of
source values. No source-zero or annihilation premise is used. -/
theorem actual_old_box_reduction (v : K) (hv : Transcendental ℚ v) (n : ℕ) :
    oldInputContribution v n =
      outputCoefficient0 v (v^n) 1 * sourceMoment0 v n +
      outputCoefficient174 v (v^n) 1 * sourceMoment1 v n := by
  unfold oldInputContribution sourceMoment0 sourceMoment1
  simp_rw [actual_original_coefficient_reduction_at v hv n]
  simp_rw [coefficient0_constant, coefficient174_constant, add_mul, mul_assoc]
  rw [Finset.sum_add_distrib]
  simp only [← Finset.mul_sum]

#print axioms actual_old_box_reduction
end
end JonesRec.Skein.K811PhysicalOffset1Coordinate0

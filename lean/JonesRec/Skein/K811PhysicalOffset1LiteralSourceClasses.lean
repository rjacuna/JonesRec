import JonesRec.Skein.K811PhysicalOffset1Literals
import JonesRec.Holonomic.ThirdSourceReadout811

/-! Literal class reducers applied to the actual coupled finite source.
The original C174-to-channel transport remains a separate obligation. -/
namespace JonesRec.Skein.K811PhysicalOffset1LiteralSourceClasses
open K811PhysicalOffset1Literals
open Holonomic.ThirdCoupledSource811
open Holonomic.PhysicalReductionOffset1Coordinate0Witness811
open scoped BigOperators
noncomputable section
variable {K : Type*} [Field K]

def oldContribution (v : K) (n : ℕ) (j : Fin 174) : K :=
  ∑ k ∈ Finset.range (n+1),
    Recon.RationalCircuit.eval ![v,v^n,v^(2*k)] (originalInput j) *
      actualCoupled174 v n k j

def moment0 (v : K) (n : ℕ) (j : Fin 174) : K :=
  ∑ k ∈ Finset.range (n+1), actualCoupled174 v n k j

def moment1 (v : K) (n : ℕ) (j : Fin 174) : K :=
  ∑ k ∈ Finset.range (n+1),
    (1/(v^(2*k)-1/(v^4*(v^n)^2))) * actualCoupled174 v n k j

theorem actual_zero_class_contribution (v : K) (n : ℕ) (c : Fin 54) :
    oldContribution v n (zeroCoordinates c) = 0 := by
  simp [oldContribution, zero_input_alias, Recon.RationalCircuit.eval]

variable [Algebra ℚ K]

theorem actual_class0_reduction (v : K) (hv : Transcendental ℚ v)
    (n : ℕ) (c : Fin 4) :
    oldContribution v n (class0Coordinates c) =
      Recon.RationalCircuit.eval ![v,v^n,1] (originalOutput 0 (class0Coordinates c)) *
        moment0 v n (class0Coordinates c) +
      Recon.RationalCircuit.eval ![v,v^n,1] (originalOutput 1 (class0Coordinates c)) *
        moment1 v n (class0Coordinates c) := by
  unfold oldContribution moment0 moment1
  simp_rw [class0_input_alias, fraction0_eval,
    actual_original_coefficient_reduction_at v hv n]
  have ha (Z : K) : outputCoefficient0 v (v^n) Z = outputCoefficient0 v (v^n) 1 := rfl
  have hb (Z : K) : outputCoefficient174 v (v^n) Z = outputCoefficient174 v (v^n) 1 := rfl
  simp_rw [ha, hb, add_mul, mul_assoc]
  rw [Finset.sum_add_distrib]
  simp only [← Finset.mul_sum]
  rw [class0_output_alias, class0_output_alias]
  simp only [class0Output, Matrix.cons_val_zero, Matrix.cons_val_one,
    fraction31_eval, fraction32_eval]

#print axioms actual_zero_class_contribution
#print axioms actual_class0_reduction
end
end JonesRec.Skein.K811PhysicalOffset1LiteralSourceClasses

import JonesRec.Skein.K811PhysicalOffset1Classes
import JonesRec.Skein.K811PhysicalOffset1LiteralSourceClasses
import JonesRec.Holonomic.PhysicalReductionOffset1Coordinate2Witness811

/-! The coordinate-two scalar proof applies to every literal recipe in its
class, acting on each respective actual coupled source coordinate. -/
namespace JonesRec.Skein.K811PhysicalOffset1Class2Source
open K811PhysicalOffset1Literals K811PhysicalOffset1Classes
open K811PhysicalOffset1LiteralSourceClasses
open Holonomic.PhysicalReductionOffset1Coordinate2Witness811
open scoped BigOperators
noncomputable section
variable {K : Type*} [Field K]

theorem fraction1_eval (v N Z : K) :
    Recon.RationalCircuit.eval ![v,N,Z] fraction1 =
      Holonomic.PhysicalFirstLiteral811.numerator1_1 v N Z /
        Holonomic.PhysicalFirstLiteral811.denominator1_1 v N Z := by
  simp [fraction1,numerator1,denominator1,Recon.RationalCircuit.eval,
    Holonomic.PhysicalFirstLiteral811.numerator1_1,
    Holonomic.PhysicalFirstLiteral811.denominator1_1,div_eq_mul_inv]

theorem fraction32_coordinate2 (v N Z : K) :
    Recon.RationalCircuit.eval ![v,N,Z] fraction32 = outputCoefficient2 v N Z := by
  simp [fraction32,numerator32,denominator32,Recon.RationalCircuit.eval,
    outputCoefficient2,xs,Holonomic.PhysicalReductionOffset1Coordinate2.node10]
  congr 1 <;> ring

theorem fraction33_eval (v N Z : K) :
    Recon.RationalCircuit.eval ![v,N,Z] fraction33 = outputCoefficient176 v N Z := by
  simp [fraction33,numerator33,denominator33,Recon.RationalCircuit.eval,
    outputCoefficient176,xs,Holonomic.PhysicalReductionOffset1Coordinate2.node13]
  congr 1 <;> ring

variable [Algebra ℚ K]

theorem actual_class2_reduction (v : K) (hv : Transcendental ℚ v)
    (n : ℕ) (j : Fin 174) (hj : representative j = 2) :
    oldContribution v n j =
      Recon.RationalCircuit.eval ![v,v^n,1] (originalOutput 0 j) * moment0 v n j +
      Recon.RationalCircuit.eval ![v,v^n,1] (originalOutput 1 j) * moment1 v n j := by
  have hi : originalInput j = fraction1 := by rw [input_alias j,hj]; rfl
  have h0 : originalOutput 0 j = fraction32 := by rw [output_alias 0 j,hj]; rfl
  have h1 : originalOutput 1 j = fraction33 := by rw [output_alias 1 j,hj]; rfl
  unfold oldContribution moment0 moment1
  simp_rw [hi,fraction1_eval,actual_original_coefficient_reduction_at v hv n]
  have ha (Z : K) : outputCoefficient2 v (v^n) Z = outputCoefficient2 v (v^n) 1 := rfl
  have hb (Z : K) : outputCoefficient176 v (v^n) Z = outputCoefficient176 v (v^n) 1 := rfl
  simp_rw [ha,hb,add_mul,mul_assoc]
  rw [Finset.sum_add_distrib]
  simp only [← Finset.mul_sum]
  rw [h0,h1,fraction32_coordinate2,fraction33_eval]

#print axioms fraction1_eval
#print axioms fraction32_coordinate2
#print axioms fraction33_eval
#print axioms actual_class2_reduction
end
end JonesRec.Skein.K811PhysicalOffset1Class2Source

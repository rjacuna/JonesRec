import JonesRec.Holonomic.PhysicalSecondLocal00Data811
import JonesRec.Skein.K811PhysicalFirstCompactAliases
import JonesRec.Skein.K811PhysicalOffset1Literals
import JonesRec.Holonomic.PhysicalSecondSelectedM811.Data
import JonesRec.Holonomic.ThirdSourceMoments811
namespace JonesRec.Skein.K811PhysicalLocal00RemainingAliases
open JonesRec.Holonomic.PhysicalSecondLocal00Data811
set_option maxHeartbeats 0
set_option maxRecDepth 100000
noncomputable section
variable {K : Type*} [Field K]
theorem leaf_node2 (v N Y Z : K) : originalNodes v N Y Z 2 = K811PhysicalFirstCompactAliases.compact0 v N Y Z := by
  simp only [JonesRec.Holonomic.PhysicalSecondLocal00Data811.originalNodes,Matrix.cons_val,JonesRec.Holonomic.PhysicalSecondLocal00Data811.p2,JonesRec.Holonomic.PhysicalSecondLocal00Data811.p3,K811PhysicalFirstCompactAliases.compact0,K811PhysicalSecondLocal08Data811.originalNode2,K811PhysicalSecondLocal08Data811.p2,K811PhysicalSecondLocal08Data811.p3]
  all_goals (congr 1 <;> ring)
#print axioms leaf_node2
theorem leaf_node3 (v N Y Z : K) : originalNodes v N Y Z 3 = Recon.RationalCircuit.eval ![v,N,Z] K811PhysicalOffset1Literals.fraction0 := by
  simp only [JonesRec.Holonomic.PhysicalSecondLocal00Data811.originalNodes,Matrix.cons_val,JonesRec.Holonomic.PhysicalSecondLocal00Data811.p5,JonesRec.Holonomic.PhysicalSecondLocal00Data811.p6,K811PhysicalOffset1Literals.fraction0,K811PhysicalOffset1Literals.numerator0,K811PhysicalOffset1Literals.denominator0,Recon.RationalCircuit.eval,Matrix.cons_val,div_eq_mul_inv]
  all_goals (congr 1 <;> ring)
#print axioms leaf_node3
theorem leaf_node4 (v N Y Z : K) : originalNodes v N Y Z 4 = Holonomic.ThirdSourceMoments811.literalShape v N Y 0 := by
  simp only [JonesRec.Holonomic.PhysicalSecondLocal00Data811.originalNodes,Matrix.cons_val,JonesRec.Holonomic.PhysicalSecondLocal00Data811.p1,JonesRec.Holonomic.PhysicalSecondLocal00Data811.p1,Holonomic.ThirdSourceMoments811.literalShape,Holonomic.ThirdSourceMoments811.literalNumerator,Holonomic.ThirdSourceMoments811.literalDenominator,Matrix.cons_val]
  all_goals (congr 1 <;> ring)
#print axioms leaf_node4
theorem leaf_node6 (v N Y Z : K) : originalNodes v N Y Z 6 = Recon.RationalCircuit.eval ![v,N,Z] K811PhysicalOffset1Literals.fraction1 := by
  simp only [JonesRec.Holonomic.PhysicalSecondLocal00Data811.originalNodes,Matrix.cons_val,JonesRec.Holonomic.PhysicalSecondLocal00Data811.p8,JonesRec.Holonomic.PhysicalSecondLocal00Data811.p9,K811PhysicalOffset1Literals.fraction1,K811PhysicalOffset1Literals.numerator1,K811PhysicalOffset1Literals.denominator1,Recon.RationalCircuit.eval,Matrix.cons_val,div_eq_mul_inv]
  all_goals (congr 1 <;> ring)
#print axioms leaf_node6
theorem leaf_node7 (v N Y Z : K) : originalNodes v N Y Z 7 = Holonomic.ThirdSourceMoments811.literalShape v N Y 1 := by
  simp only [JonesRec.Holonomic.PhysicalSecondLocal00Data811.originalNodes,Matrix.cons_val,JonesRec.Holonomic.PhysicalSecondLocal00Data811.p11,JonesRec.Holonomic.PhysicalSecondLocal00Data811.p12,Holonomic.ThirdSourceMoments811.literalShape,Holonomic.ThirdSourceMoments811.literalNumerator,Holonomic.ThirdSourceMoments811.literalDenominator,Matrix.cons_val]
  all_goals (congr 1 <;> ring)
#print axioms leaf_node7
end
end JonesRec.Skein.K811PhysicalLocal00RemainingAliases

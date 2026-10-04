import JonesRec.Holonomic.PhysicalSecondLocal04Data811
import JonesRec.Skein.K811PhysicalFirstCompactAliases
import JonesRec.Skein.K811PhysicalOffset1Literals
import JonesRec.Holonomic.PhysicalSecondSelectedM811.Data
import JonesRec.Holonomic.ThirdSourceMoments811
namespace JonesRec.Skein.K811PhysicalLocal04RemainingAliases
open JonesRec.Holonomic.PhysicalSecondLocal04Data811
set_option maxHeartbeats 0
set_option maxRecDepth 100000
noncomputable section
variable {K : Type*} [Field K]
theorem leaf_node2 (v N Y Z : K) : originalNode2 v N Y Z = K811PhysicalFirstCompactAliases.compact1 v N Y Z := by
  simp only [JonesRec.Holonomic.PhysicalSecondLocal04Data811.originalNode2,JonesRec.Holonomic.PhysicalSecondLocal04Data811.p2,JonesRec.Holonomic.PhysicalSecondLocal04Data811.p3,K811PhysicalFirstCompactAliases.compact1,K811PhysicalSecondLocal12Data811.originalNode2,K811PhysicalSecondLocal12Data811.p2,K811PhysicalSecondLocal12Data811.p3]
  all_goals (congr 1 <;> ring)
#print axioms leaf_node2
theorem leaf_node3 (v N Y Z : K) : originalNode3 v N Y Z = Recon.RationalCircuit.eval ![v,N,Z] K811PhysicalOffset1Literals.fraction1 := by
  simp only [JonesRec.Holonomic.PhysicalSecondLocal04Data811.originalNode3,JonesRec.Holonomic.PhysicalSecondLocal04Data811.p5,JonesRec.Holonomic.PhysicalSecondLocal04Data811.p6,K811PhysicalOffset1Literals.fraction1,K811PhysicalOffset1Literals.numerator1,K811PhysicalOffset1Literals.denominator1,Recon.RationalCircuit.eval,Matrix.cons_val,div_eq_mul_inv]
  all_goals (congr 1 <;> ring)
#print axioms leaf_node3
theorem leaf_node4 (v N Y Z : K) : originalNode4 v N Y Z = Holonomic.ThirdSourceMoments811.literalShape v N Y 0 := by
  simp only [JonesRec.Holonomic.PhysicalSecondLocal04Data811.originalNode4,JonesRec.Holonomic.PhysicalSecondLocal04Data811.p1,JonesRec.Holonomic.PhysicalSecondLocal04Data811.p1,Holonomic.ThirdSourceMoments811.literalShape,Holonomic.ThirdSourceMoments811.literalNumerator,Holonomic.ThirdSourceMoments811.literalDenominator,Matrix.cons_val]
  all_goals (congr 1 <;> ring)
#print axioms leaf_node4
theorem leaf_node6 (v N Y Z : K) : originalNode6 v N Y Z = Recon.RationalCircuit.eval ![v,N,Z] K811PhysicalOffset1Literals.fraction2 := by
  simp only [JonesRec.Holonomic.PhysicalSecondLocal04Data811.originalNode6,JonesRec.Holonomic.PhysicalSecondLocal04Data811.p8,JonesRec.Holonomic.PhysicalSecondLocal04Data811.p9,K811PhysicalOffset1Literals.fraction2,K811PhysicalOffset1Literals.numerator2,K811PhysicalOffset1Literals.denominator2,Recon.RationalCircuit.eval,Matrix.cons_val,div_eq_mul_inv]
  all_goals (congr 1 <;> ring)
#print axioms leaf_node6
theorem leaf_node7 (v N Y Z : K) : originalNode7 v N Y Z = Holonomic.ThirdSourceMoments811.literalShape v N Y 1 := by
  simp only [JonesRec.Holonomic.PhysicalSecondLocal04Data811.originalNode7,JonesRec.Holonomic.PhysicalSecondLocal04Data811.p11,JonesRec.Holonomic.PhysicalSecondLocal04Data811.p12,Holonomic.ThirdSourceMoments811.literalShape,Holonomic.ThirdSourceMoments811.literalNumerator,Holonomic.ThirdSourceMoments811.literalDenominator,Matrix.cons_val]
  all_goals (congr 1 <;> ring)
#print axioms leaf_node7
end
end JonesRec.Skein.K811PhysicalLocal04RemainingAliases

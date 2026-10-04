import JonesRec.Skein.K811PhysicalSecondLocal26Data811
import JonesRec.Skein.K811PhysicalFirstCompactAliases
import JonesRec.Skein.K811PhysicalOffset1Literals
import JonesRec.Holonomic.PhysicalSecondSelectedM811.Data
import JonesRec.Holonomic.ThirdSourceMoments811
namespace JonesRec.Skein.K811PhysicalLocal26RemainingAliases
open JonesRec.Skein.K811PhysicalSecondLocal26Data811
set_option maxHeartbeats 0
set_option maxRecDepth 100000
noncomputable section
variable {K : Type*} [Field K]
theorem leaf_node2 (v N Y Z : K) : originalNode2 v N Y Z = Recon.RationalCircuit.eval ![v,N,Z] K811PhysicalOffset1Literals.fraction9 := by
  simp only [JonesRec.Skein.K811PhysicalSecondLocal26Data811.originalNode2,JonesRec.Skein.K811PhysicalSecondLocal26Data811.p2,JonesRec.Skein.K811PhysicalSecondLocal26Data811.p3,K811PhysicalOffset1Literals.fraction9,K811PhysicalOffset1Literals.numerator9,K811PhysicalOffset1Literals.denominator9,Recon.RationalCircuit.eval,Matrix.cons_val,div_eq_mul_inv]
  all_goals (congr 1 <;> ring)
#print axioms leaf_node2
theorem leaf_node3 (v N Y Z : K) : originalNode3 v N Y Z = Holonomic.ThirdSourceMoments811.literalShape v N Y 2 := by
  simp only [JonesRec.Skein.K811PhysicalSecondLocal26Data811.originalNode3,JonesRec.Skein.K811PhysicalSecondLocal26Data811.p5,JonesRec.Skein.K811PhysicalSecondLocal26Data811.p6,Holonomic.ThirdSourceMoments811.literalShape,Holonomic.ThirdSourceMoments811.literalNumerator,Holonomic.ThirdSourceMoments811.literalDenominator,Matrix.cons_val]
  all_goals (congr 1 <;> ring)
#print axioms leaf_node3
theorem leaf_node5 (v N Y Z : K) : originalNode5 v N Y Z = Recon.RationalCircuit.eval ![v,N,Z] K811PhysicalOffset1Literals.fraction18 := by
  simp only [JonesRec.Skein.K811PhysicalSecondLocal26Data811.originalNode5,JonesRec.Skein.K811PhysicalSecondLocal26Data811.p12,JonesRec.Skein.K811PhysicalSecondLocal26Data811.p13,K811PhysicalOffset1Literals.fraction18,K811PhysicalOffset1Literals.numerator18,K811PhysicalOffset1Literals.denominator18,Recon.RationalCircuit.eval,Matrix.cons_val,div_eq_mul_inv]
  all_goals (congr 1 <;> ring)
#print axioms leaf_node5
theorem leaf_node6 (v N Y Z : K) : originalNode6 v N Y Z = Holonomic.ThirdSourceMoments811.literalShape v N Y 3 := by
  simp only [JonesRec.Skein.K811PhysicalSecondLocal26Data811.originalNode6,JonesRec.Skein.K811PhysicalSecondLocal26Data811.p15,JonesRec.Skein.K811PhysicalSecondLocal26Data811.p16,Holonomic.ThirdSourceMoments811.literalShape,Holonomic.ThirdSourceMoments811.literalNumerator,Holonomic.ThirdSourceMoments811.literalDenominator,Matrix.cons_val]
  all_goals (congr 1 <;> ring)
#print axioms leaf_node6
theorem leaf_node20 (v N Y Z : K) : originalNode20 v N Y Z = Holonomic.PhysicalSecondSelectedM811.Data.value4 v N Y Z := by
  simp only [JonesRec.Skein.K811PhysicalSecondLocal26Data811.originalNode20,JonesRec.Skein.K811PhysicalSecondLocal26Data811.p39,JonesRec.Skein.K811PhysicalSecondLocal26Data811.p40,Holonomic.PhysicalSecondSelectedM811.Data.value4,Holonomic.PhysicalSecondSelectedM811.Data.numerator4,Holonomic.PhysicalSecondSelectedM811.Data.denominator4]
  all_goals (congr 1 <;> ring)
#print axioms leaf_node20
theorem leaf_node32 (v N Y Z : K) : originalNode32 v N Y Z = Holonomic.PhysicalSecondSelectedM811.Data.value15 v N Y Z := by
  simp only [JonesRec.Skein.K811PhysicalSecondLocal26Data811.originalNode32,JonesRec.Skein.K811PhysicalSecondLocal26Data811.p39,JonesRec.Skein.K811PhysicalSecondLocal26Data811.p64,Holonomic.PhysicalSecondSelectedM811.Data.value15,Holonomic.PhysicalSecondSelectedM811.Data.numerator15,Holonomic.PhysicalSecondSelectedM811.Data.denominator15]
  all_goals (congr 1 <;> ring)
#print axioms leaf_node32
theorem leaf_node44 (v N Y Z : K) : originalNode44 v N Y Z = Holonomic.PhysicalSecondSelectedM811.Data.value19 v N Y Z := by
  simp only [JonesRec.Skein.K811PhysicalSecondLocal26Data811.originalNode44,JonesRec.Skein.K811PhysicalSecondLocal26Data811.p87,JonesRec.Skein.K811PhysicalSecondLocal26Data811.p88,Holonomic.PhysicalSecondSelectedM811.Data.value19,Holonomic.PhysicalSecondSelectedM811.Data.numerator19,Holonomic.PhysicalSecondSelectedM811.Data.denominator19]
  all_goals (congr 1 <;> ring)
#print axioms leaf_node44
end
end JonesRec.Skein.K811PhysicalLocal26RemainingAliases

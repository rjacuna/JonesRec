import JonesRec.Skein.K811PhysicalSecondLocal08Data811
import JonesRec.Skein.K811PhysicalColorRowLiterals
namespace JonesRec.Skein.K811PhysicalLocal08QuotientAliases
open K811PhysicalSecondLocal08Data811 K811PhysicalOffset1Literals K811PhysicalColorRowLiterals
set_option maxHeartbeats 0
set_option maxRecDepth 100000
noncomputable section
variable {K : Type*} [Field K]
theorem quotient18_alias (v N Y Z : K) : originalNode3 v N Y Z = literalQuotient130 v N Z 18 := by
  change originalNode3 v N Y Z = Recon.RationalCircuit.eval ![v,N,Z] fraction1
  simp only [originalNode3,p5,p6,fraction1,numerator1,denominator1,Recon.RationalCircuit.eval,Matrix.cons_val,div_eq_mul_inv]
  congr 1 <;> first | ring | (congr 1 <;> ring)
#print axioms quotient18_alias
theorem quotient62_alias (v N Y Z : K) : originalNode6 v N Y Z = literalQuotient130 v N Z 62 := by
  change originalNode6 v N Y Z = Recon.RationalCircuit.eval ![v,N,Z] fraction6
  simp only [originalNode6,p15,p16,fraction6,numerator6,denominator6,Recon.RationalCircuit.eval,Matrix.cons_val,div_eq_mul_inv]
  congr 1 <;> first | ring | (congr 1 <;> ring)
#print axioms quotient62_alias
theorem quotient94_alias (v N Y Z : K) : originalNode9 v N Y Z = literalQuotient130 v N Z 94 := by
  change originalNode9 v N Y Z = Recon.RationalCircuit.eval ![v,N,Z] fraction13
  simp only [originalNode9,p25,p26,fraction13,numerator13,denominator13,Recon.RationalCircuit.eval,Matrix.cons_val,div_eq_mul_inv]
  congr 1 <;> first | ring | (congr 1 <;> ring)
#print axioms quotient94_alias
end
end JonesRec.Skein.K811PhysicalLocal08QuotientAliases

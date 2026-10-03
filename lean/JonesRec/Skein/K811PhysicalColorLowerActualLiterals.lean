import JonesRec.Skein.K811PhysicalColorLowerSharedFractions
import JonesRec.Skein.K811PhysicalColorLowerMatrix
namespace JonesRec.Skein.K811PhysicalColorLowerActualLiterals
open K811PhysicalColorLowerSharedPolynomial K811PhysicalColorLowerSharedFractions K811PhysicalColorLowerCoefficients K811PhysicalColorLowerDomain K811PhysicalColorLowerMatrix
open K811PhysicalOffset1Literals Holonomic.PhysicalSecondPrimitiveData811 Holonomic.PhysicalCoupledRow174811
set_option maxHeartbeats 0
set_option maxRecDepth 100000
noncomputable section
variable {K : Type*} [Field K] [Algebra ℚ K]
local instance : CharZero K := algebraRat.charZero K
theorem lower_literal0 (v N Z : K) (h : LowerRegular v N Z) : lowerModel v N Z 0 = Recon.RationalCircuit.eval ![v,N,Z] (originalInput 130) := by
  have hz := fraction_sum_zero0 v N Z h
  have hi : originalInput 130 = .int 0 := rfl
  rw [hi]
  simp only [Recon.RationalCircuit.eval,Int.cast_zero]
  apply sub_eq_zero.mp
  change (0) - (0) = 0
  convert hz using 1
  simp only [originalPrimitive0,primitiveNumerator0,primitiveDenominator0,originalPrimitive1,primitiveNumerator1,primitiveDenominator1,originalPrimitive2,primitiveNumerator2,primitiveDenominator2,originalPrimitive3,primitiveNumerator3,primitiveDenominator3,originalPrimitive4,primitiveNumerator4,primitiveDenominator4,originalPrimitive5,primitiveNumerator5,primitiveDenominator5,originalPrimitive6,primitiveNumerator6,primitiveDenominator6,originalPrimitive7,primitiveNumerator7,primitiveDenominator7,originalPrimitive8,primitiveNumerator8,primitiveDenominator8,originalPrimitive9,primitiveNumerator9,primitiveDenominator9,originalPrimitive10,primitiveNumerator10,primitiveDenominator10,originalPrimitive11,primitiveNumerator11,primitiveDenominator11,originalPrimitive12,primitiveNumerator12,primitiveDenominator12,originalPrimitive13,primitiveNumerator13,primitiveDenominator13,originalCoefficient2,coefficientNumerator2,coefficientDenominator2,one_pow,div_one,one_mul,mul_one]
  ring
#print axioms lower_literal0
theorem term_binding2_0 (v N Z : K) : (Recon.PolynomialCircuit.eval ![v,N,Z] numerator2_0)/(Recon.PolynomialCircuit.eval ![v,N,Z] denominator2_0) = (-1 : K)*originalCoefficient0 v N 1 Z*(1) := by
  have hn : (Recon.PolynomialCircuit.eval ![v,N,Z] numerator2_0) = (-1 : K)*coefficientNumerator0 v N 1 Z*(1) := by
    simp only [numerator2_0,Recon.PolynomialCircuit.eval,coefficientNumerator0,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two] <;> ring
  have hd : (Recon.PolynomialCircuit.eval ![v,N,Z] denominator2_0) = coefficientDenominator0 v N 1 Z*(1) := by
    simp only [denominator2_0,Recon.PolynomialCircuit.eval,coefficientDenominator0,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two] <;> ring
  rw [hn,hd]
  simp only [originalCoefficient0,div_eq_mul_inv,mul_inv_rev]
  ring
#print axioms term_binding2_0
theorem term_binding2_1 (v N Z : K) : (Recon.PolynomialCircuit.eval ![v,N,Z] numerator2_1)/(Recon.PolynomialCircuit.eval ![v,N,Z] denominator2_1) = (-1 : K)*originalCoefficient1 v N 1 Z*(1) := by
  have hn : (Recon.PolynomialCircuit.eval ![v,N,Z] numerator2_1) = (-1 : K)*coefficientNumerator1 v N 1 Z*(1) := by
    simp only [numerator2_1,Recon.PolynomialCircuit.eval,coefficientNumerator1,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two] <;> ring
  have hd : (Recon.PolynomialCircuit.eval ![v,N,Z] denominator2_1) = coefficientDenominator1 v N 1 Z*(1) := by
    simp only [denominator2_1,Recon.PolynomialCircuit.eval,coefficientDenominator1,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two] <;> ring
  rw [hn,hd]
  simp only [originalCoefficient1,div_eq_mul_inv,mul_inv_rev]
  ring
#print axioms term_binding2_1
theorem term_binding2_2 (v N Z : K) : (Recon.PolynomialCircuit.eval ![v,N,Z] numerator2_2)/(Recon.PolynomialCircuit.eval ![v,N,Z] denominator2_2) = -Recon.RationalCircuit.eval ![v,N,Z] fraction21 := by
  have hn : (Recon.PolynomialCircuit.eval ![v,N,Z] numerator2_2) = -Recon.RationalCircuit.eval ![v,N,Z] numerator21 := by
    simp only [numerator2_2,K811PhysicalOffset1Literals.numerator21,Recon.PolynomialCircuit.eval,Recon.RationalCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two] <;> ring
  have hd : (Recon.PolynomialCircuit.eval ![v,N,Z] denominator2_2) = Recon.RationalCircuit.eval ![v,N,Z] denominator21 := by
    simp only [denominator2_2,K811PhysicalOffset1Literals.denominator21,Recon.PolynomialCircuit.eval,Recon.RationalCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two] <;> ring
  rw [hn,hd]
  simp only [fraction21,Recon.RationalCircuit.eval,div_eq_mul_inv]
  ring
#print axioms term_binding2_2
theorem lower_literal2 (v N Z : K) (h : LowerRegular v N Z) : lowerModel v N Z 2 = Recon.RationalCircuit.eval ![v,N,Z] (originalInput 132) := by
  have hz := fraction_sum_zero2 v N Z h
  rw [term_binding2_0,term_binding2_1,term_binding2_2] at hz
  have hi : originalInput 132 = fraction21 := rfl
  rw [hi]
  apply sub_eq_zero.mp
  change (-(originalPrimitive0 v N 1 Z)) - (Recon.RationalCircuit.eval ![v,N,Z] fraction21) = 0
  convert hz using 1
  simp only [originalPrimitive0,primitiveNumerator0,primitiveDenominator0,originalPrimitive1,primitiveNumerator1,primitiveDenominator1,originalPrimitive2,primitiveNumerator2,primitiveDenominator2,originalPrimitive3,primitiveNumerator3,primitiveDenominator3,originalPrimitive4,primitiveNumerator4,primitiveDenominator4,originalPrimitive5,primitiveNumerator5,primitiveDenominator5,originalPrimitive6,primitiveNumerator6,primitiveDenominator6,originalPrimitive7,primitiveNumerator7,primitiveDenominator7,originalPrimitive8,primitiveNumerator8,primitiveDenominator8,originalPrimitive9,primitiveNumerator9,primitiveDenominator9,originalPrimitive10,primitiveNumerator10,primitiveDenominator10,originalPrimitive11,primitiveNumerator11,primitiveDenominator11,originalPrimitive12,primitiveNumerator12,primitiveDenominator12,originalPrimitive13,primitiveNumerator13,primitiveDenominator13,originalCoefficient2,coefficientNumerator2,coefficientDenominator2,one_pow,div_one,one_mul,mul_one]
  ring
#print axioms lower_literal2
theorem term_binding4_0 (v N Z : K) : (Recon.PolynomialCircuit.eval ![v,N,Z] numerator4_0)/(Recon.PolynomialCircuit.eval ![v,N,Z] denominator4_0) = (1 : K)*originalCoefficient10 v N 1 Z*(1) := by
  have hn : (Recon.PolynomialCircuit.eval ![v,N,Z] numerator4_0) = (1 : K)*coefficientNumerator10 v N 1 Z*(1) := by
    simp only [numerator4_0,Recon.PolynomialCircuit.eval,coefficientNumerator10,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two] <;> ring
  have hd : (Recon.PolynomialCircuit.eval ![v,N,Z] denominator4_0) = coefficientDenominator10 v N 1 Z*(1) := by
    simp only [denominator4_0,Recon.PolynomialCircuit.eval,coefficientDenominator10,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two] <;> ring
  rw [hn,hd]
  simp only [originalCoefficient10,div_eq_mul_inv,mul_inv_rev]
  ring
#print axioms term_binding4_0
theorem term_binding4_1 (v N Z : K) : (Recon.PolynomialCircuit.eval ![v,N,Z] numerator4_1)/(Recon.PolynomialCircuit.eval ![v,N,Z] denominator4_1) = (1 : K)*originalCoefficient11 v N 1 Z*(1) := by
  have hn : (Recon.PolynomialCircuit.eval ![v,N,Z] numerator4_1) = (1 : K)*coefficientNumerator11 v N 1 Z*(1) := by
    simp only [numerator4_1,Recon.PolynomialCircuit.eval,coefficientNumerator11,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two] <;> ring
  have hd : (Recon.PolynomialCircuit.eval ![v,N,Z] denominator4_1) = coefficientDenominator11 v N 1 Z*(1) := by
    simp only [denominator4_1,Recon.PolynomialCircuit.eval,coefficientDenominator11,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two] <;> ring
  rw [hn,hd]
  simp only [originalCoefficient11,div_eq_mul_inv,mul_inv_rev]
  ring
#print axioms term_binding4_1
theorem term_binding4_2 (v N Z : K) : (Recon.PolynomialCircuit.eval ![v,N,Z] numerator4_2)/(Recon.PolynomialCircuit.eval ![v,N,Z] denominator4_2) = -Recon.RationalCircuit.eval ![v,N,Z] fraction22 := by
  have hn : (Recon.PolynomialCircuit.eval ![v,N,Z] numerator4_2) = -Recon.RationalCircuit.eval ![v,N,Z] numerator22 := by
    simp only [numerator4_2,K811PhysicalOffset1Literals.numerator22,Recon.PolynomialCircuit.eval,Recon.RationalCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two] <;> ring
  have hd : (Recon.PolynomialCircuit.eval ![v,N,Z] denominator4_2) = Recon.RationalCircuit.eval ![v,N,Z] denominator22 := by
    simp only [denominator4_2,K811PhysicalOffset1Literals.denominator22,Recon.PolynomialCircuit.eval,Recon.RationalCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two] <;> ring
  rw [hn,hd]
  simp only [fraction22,Recon.RationalCircuit.eval,div_eq_mul_inv]
  ring
#print axioms term_binding4_2
theorem lower_literal4 (v N Z : K) (h : LowerRegular v N Z) : lowerModel v N Z 4 = Recon.RationalCircuit.eval ![v,N,Z] (originalInput 134) := by
  have hz := fraction_sum_zero4 v N Z h
  rw [term_binding4_0,term_binding4_1,term_binding4_2] at hz
  have hi : originalInput 134 = fraction22 := rfl
  rw [hi]
  apply sub_eq_zero.mp
  change (originalPrimitive4 v N 1 Z) - (Recon.RationalCircuit.eval ![v,N,Z] fraction22) = 0
  convert hz using 1
  simp only [originalPrimitive0,primitiveNumerator0,primitiveDenominator0,originalPrimitive1,primitiveNumerator1,primitiveDenominator1,originalPrimitive2,primitiveNumerator2,primitiveDenominator2,originalPrimitive3,primitiveNumerator3,primitiveDenominator3,originalPrimitive4,primitiveNumerator4,primitiveDenominator4,originalPrimitive5,primitiveNumerator5,primitiveDenominator5,originalPrimitive6,primitiveNumerator6,primitiveDenominator6,originalPrimitive7,primitiveNumerator7,primitiveDenominator7,originalPrimitive8,primitiveNumerator8,primitiveDenominator8,originalPrimitive9,primitiveNumerator9,primitiveDenominator9,originalPrimitive10,primitiveNumerator10,primitiveDenominator10,originalPrimitive11,primitiveNumerator11,primitiveDenominator11,originalPrimitive12,primitiveNumerator12,primitiveDenominator12,originalPrimitive13,primitiveNumerator13,primitiveDenominator13,originalCoefficient2,coefficientNumerator2,coefficientDenominator2,one_pow,div_one,one_mul,mul_one]
  ring
#print axioms lower_literal4
theorem term_binding6_0 (v N Z : K) : (Recon.PolynomialCircuit.eval ![v,N,Z] numerator6_0)/(Recon.PolynomialCircuit.eval ![v,N,Z] denominator6_0) = (-1 : K)*originalCoefficient3 v N 1 Z*(1) := by
  have hn : (Recon.PolynomialCircuit.eval ![v,N,Z] numerator6_0) = (-1 : K)*coefficientNumerator3 v N 1 Z*(1) := by
    simp only [numerator6_0,Recon.PolynomialCircuit.eval,coefficientNumerator3,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two] <;> ring
  have hd : (Recon.PolynomialCircuit.eval ![v,N,Z] denominator6_0) = coefficientDenominator3 v N 1 Z*(1) := by
    simp only [denominator6_0,Recon.PolynomialCircuit.eval,coefficientDenominator3,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two] <;> ring
  rw [hn,hd]
  simp only [originalCoefficient3,div_eq_mul_inv,mul_inv_rev]
  ring
#print axioms term_binding6_0
theorem term_binding6_1 (v N Z : K) : (Recon.PolynomialCircuit.eval ![v,N,Z] numerator6_1)/(Recon.PolynomialCircuit.eval ![v,N,Z] denominator6_1) = (-1 : K)*originalCoefficient4 v N 1 Z*(1) := by
  have hn : (Recon.PolynomialCircuit.eval ![v,N,Z] numerator6_1) = (-1 : K)*coefficientNumerator4 v N 1 Z*(1) := by
    simp only [numerator6_1,Recon.PolynomialCircuit.eval,coefficientNumerator4,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two] <;> ring
  have hd : (Recon.PolynomialCircuit.eval ![v,N,Z] denominator6_1) = coefficientDenominator4 v N 1 Z*(1) := by
    simp only [denominator6_1,Recon.PolynomialCircuit.eval,coefficientDenominator4,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two] <;> ring
  rw [hn,hd]
  simp only [originalCoefficient4,div_eq_mul_inv,mul_inv_rev]
  ring
#print axioms term_binding6_1
theorem term_binding6_2 (v N Z : K) : (Recon.PolynomialCircuit.eval ![v,N,Z] numerator6_2)/(Recon.PolynomialCircuit.eval ![v,N,Z] denominator6_2) = (1 : K)*originalCoefficient12 v N 1 Z*(1) := by
  have hn : (Recon.PolynomialCircuit.eval ![v,N,Z] numerator6_2) = (1 : K)*coefficientNumerator12 v N 1 Z*(1) := by
    simp only [numerator6_2,Recon.PolynomialCircuit.eval,coefficientNumerator12,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two] <;> ring
  have hd : (Recon.PolynomialCircuit.eval ![v,N,Z] denominator6_2) = coefficientDenominator12 v N 1 Z*(1) := by
    simp only [denominator6_2,Recon.PolynomialCircuit.eval,coefficientDenominator12,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two] <;> ring
  rw [hn,hd]
  simp only [originalCoefficient12,div_eq_mul_inv,mul_inv_rev]
  ring
#print axioms term_binding6_2
theorem term_binding6_3 (v N Z : K) : (Recon.PolynomialCircuit.eval ![v,N,Z] numerator6_3)/(Recon.PolynomialCircuit.eval ![v,N,Z] denominator6_3) = (1 : K)*originalCoefficient13 v N 1 Z*(1) := by
  have hn : (Recon.PolynomialCircuit.eval ![v,N,Z] numerator6_3) = (1 : K)*coefficientNumerator13 v N 1 Z*(1) := by
    simp only [numerator6_3,Recon.PolynomialCircuit.eval,coefficientNumerator13,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two] <;> ring
  have hd : (Recon.PolynomialCircuit.eval ![v,N,Z] denominator6_3) = coefficientDenominator13 v N 1 Z*(1) := by
    simp only [denominator6_3,Recon.PolynomialCircuit.eval,coefficientDenominator13,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two] <;> ring
  rw [hn,hd]
  simp only [originalCoefficient13,div_eq_mul_inv,mul_inv_rev]
  ring
#print axioms term_binding6_3
theorem term_binding6_4 (v N Z : K) : (Recon.PolynomialCircuit.eval ![v,N,Z] numerator6_4)/(Recon.PolynomialCircuit.eval ![v,N,Z] denominator6_4) = (1 : K)*originalCoefficient14 v N 1 Z*(1) := by
  have hn : (Recon.PolynomialCircuit.eval ![v,N,Z] numerator6_4) = (1 : K)*coefficientNumerator14 v N 1 Z*(1) := by
    simp only [numerator6_4,Recon.PolynomialCircuit.eval,coefficientNumerator14,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two] <;> ring
  have hd : (Recon.PolynomialCircuit.eval ![v,N,Z] denominator6_4) = coefficientDenominator14 v N 1 Z*(1) := by
    simp only [denominator6_4,Recon.PolynomialCircuit.eval,coefficientDenominator14,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two] <;> ring
  rw [hn,hd]
  simp only [originalCoefficient14,div_eq_mul_inv,mul_inv_rev]
  ring
#print axioms term_binding6_4
theorem term_binding6_5 (v N Z : K) : (Recon.PolynomialCircuit.eval ![v,N,Z] numerator6_5)/(Recon.PolynomialCircuit.eval ![v,N,Z] denominator6_5) = -Recon.RationalCircuit.eval ![v,N,Z] fraction23 := by
  have hn : (Recon.PolynomialCircuit.eval ![v,N,Z] numerator6_5) = -Recon.RationalCircuit.eval ![v,N,Z] numerator23 := by
    simp only [numerator6_5,K811PhysicalOffset1Literals.numerator23,Recon.PolynomialCircuit.eval,Recon.RationalCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two] <;> ring
  have hd : (Recon.PolynomialCircuit.eval ![v,N,Z] denominator6_5) = Recon.RationalCircuit.eval ![v,N,Z] denominator23 := by
    simp only [denominator6_5,K811PhysicalOffset1Literals.denominator23,Recon.PolynomialCircuit.eval,Recon.RationalCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two] <;> ring
  rw [hn,hd]
  simp only [fraction23,Recon.RationalCircuit.eval,div_eq_mul_inv]
  ring
#print axioms term_binding6_5
theorem lower_literal6 (v N Z : K) (h : LowerRegular v N Z) : lowerModel v N Z 6 = Recon.RationalCircuit.eval ![v,N,Z] (originalInput 136) := by
  have hz := fraction_sum_zero6 v N Z h
  rw [term_binding6_0,term_binding6_1,term_binding6_2,term_binding6_3,term_binding6_4,term_binding6_5] at hz
  have hi : originalInput 136 = fraction23 := rfl
  rw [hi]
  apply sub_eq_zero.mp
  change (-(originalPrimitive1 v N 1 Z)+(originalPrimitive5 v N 1 Z)) - (Recon.RationalCircuit.eval ![v,N,Z] fraction23) = 0
  convert hz using 1
  simp only [originalPrimitive0,primitiveNumerator0,primitiveDenominator0,originalPrimitive1,primitiveNumerator1,primitiveDenominator1,originalPrimitive2,primitiveNumerator2,primitiveDenominator2,originalPrimitive3,primitiveNumerator3,primitiveDenominator3,originalPrimitive4,primitiveNumerator4,primitiveDenominator4,originalPrimitive5,primitiveNumerator5,primitiveDenominator5,originalPrimitive6,primitiveNumerator6,primitiveDenominator6,originalPrimitive7,primitiveNumerator7,primitiveDenominator7,originalPrimitive8,primitiveNumerator8,primitiveDenominator8,originalPrimitive9,primitiveNumerator9,primitiveDenominator9,originalPrimitive10,primitiveNumerator10,primitiveDenominator10,originalPrimitive11,primitiveNumerator11,primitiveDenominator11,originalPrimitive12,primitiveNumerator12,primitiveDenominator12,originalPrimitive13,primitiveNumerator13,primitiveDenominator13,originalCoefficient2,coefficientNumerator2,coefficientDenominator2,one_pow,div_one,one_mul,mul_one]
  ring
#print axioms lower_literal6
theorem term_binding8_0 (v N Z : K) : (Recon.PolynomialCircuit.eval ![v,N,Z] numerator8_0)/(Recon.PolynomialCircuit.eval ![v,N,Z] denominator8_0) = (-1 : K)*originalCoefficient5 v N 1 Z*(1) := by
  have hn : (Recon.PolynomialCircuit.eval ![v,N,Z] numerator8_0) = (-1 : K)*coefficientNumerator5 v N 1 Z*(1) := by
    simp only [numerator8_0,Recon.PolynomialCircuit.eval,coefficientNumerator5,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two] <;> ring
  have hd : (Recon.PolynomialCircuit.eval ![v,N,Z] denominator8_0) = coefficientDenominator5 v N 1 Z*(1) := by
    simp only [denominator8_0,Recon.PolynomialCircuit.eval,coefficientDenominator5,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two] <;> ring
  rw [hn,hd]
  simp only [originalCoefficient5,div_eq_mul_inv,mul_inv_rev]
  ring
#print axioms term_binding8_0
theorem term_binding8_1 (v N Z : K) : (Recon.PolynomialCircuit.eval ![v,N,Z] numerator8_1)/(Recon.PolynomialCircuit.eval ![v,N,Z] denominator8_1) = (-1 : K)*originalCoefficient6 v N 1 Z*(1) := by
  have hn : (Recon.PolynomialCircuit.eval ![v,N,Z] numerator8_1) = (-1 : K)*coefficientNumerator6 v N 1 Z*(1) := by
    simp only [numerator8_1,Recon.PolynomialCircuit.eval,coefficientNumerator6,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two] <;> ring
  have hd : (Recon.PolynomialCircuit.eval ![v,N,Z] denominator8_1) = coefficientDenominator6 v N 1 Z*(1) := by
    simp only [denominator8_1,Recon.PolynomialCircuit.eval,coefficientDenominator6,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two] <;> ring
  rw [hn,hd]
  simp only [originalCoefficient6,div_eq_mul_inv,mul_inv_rev]
  ring
#print axioms term_binding8_1
theorem term_binding8_2 (v N Z : K) : (Recon.PolynomialCircuit.eval ![v,N,Z] numerator8_2)/(Recon.PolynomialCircuit.eval ![v,N,Z] denominator8_2) = (-1 : K)*originalCoefficient10 v N 1 Z*(Holonomic.SecondSourceLower811.mixedFactor v N) := by
  have hn : (Recon.PolynomialCircuit.eval ![v,N,Z] numerator8_2) = (-1 : K)*coefficientNumerator10 v N 1 Z*(v^4*N^2) := by
    simp only [numerator8_2,Recon.PolynomialCircuit.eval,coefficientNumerator10,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two] <;> ring
  have hd : (Recon.PolynomialCircuit.eval ![v,N,Z] denominator8_2) = coefficientDenominator10 v N 1 Z*(v^6*N^4-1) := by
    simp only [denominator8_2,Recon.PolynomialCircuit.eval,coefficientDenominator10,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two] <;> ring
  rw [hn,hd]
  simp only [originalCoefficient10,Holonomic.SecondSourceLower811.mixedFactor,div_eq_mul_inv,mul_inv_rev]
  ring
#print axioms term_binding8_2
theorem term_binding8_3 (v N Z : K) : (Recon.PolynomialCircuit.eval ![v,N,Z] numerator8_3)/(Recon.PolynomialCircuit.eval ![v,N,Z] denominator8_3) = (-1 : K)*originalCoefficient11 v N 1 Z*(Holonomic.SecondSourceLower811.mixedFactor v N) := by
  have hn : (Recon.PolynomialCircuit.eval ![v,N,Z] numerator8_3) = (-1 : K)*coefficientNumerator11 v N 1 Z*(v^4*N^2) := by
    simp only [numerator8_3,Recon.PolynomialCircuit.eval,coefficientNumerator11,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two] <;> ring
  have hd : (Recon.PolynomialCircuit.eval ![v,N,Z] denominator8_3) = coefficientDenominator11 v N 1 Z*(v^6*N^4-1) := by
    simp only [denominator8_3,Recon.PolynomialCircuit.eval,coefficientDenominator11,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two] <;> ring
  rw [hn,hd]
  simp only [originalCoefficient11,Holonomic.SecondSourceLower811.mixedFactor,div_eq_mul_inv,mul_inv_rev]
  ring
#print axioms term_binding8_3
theorem lower_literal8 (v N Z : K) (h : LowerRegular v N Z) : lowerModel v N Z 8 = Recon.RationalCircuit.eval ![v,N,Z] (originalInput 138) := by
  have hz := fraction_sum_zero8 v N Z h
  rw [term_binding8_0,term_binding8_1,term_binding8_2,term_binding8_3] at hz
  have hi : originalInput 138 = .int 0 := rfl
  rw [hi]
  simp only [Recon.RationalCircuit.eval,Int.cast_zero]
  apply sub_eq_zero.mp
  change (-(originalPrimitive2 v N 1 Z)-(Holonomic.SecondSourceLower811.mixedFactor v N)*(originalPrimitive4 v N 1 Z)) - (0) = 0
  convert hz using 1
  simp only [originalPrimitive0,primitiveNumerator0,primitiveDenominator0,originalPrimitive1,primitiveNumerator1,primitiveDenominator1,originalPrimitive2,primitiveNumerator2,primitiveDenominator2,originalPrimitive3,primitiveNumerator3,primitiveDenominator3,originalPrimitive4,primitiveNumerator4,primitiveDenominator4,originalPrimitive5,primitiveNumerator5,primitiveDenominator5,originalPrimitive6,primitiveNumerator6,primitiveDenominator6,originalPrimitive7,primitiveNumerator7,primitiveDenominator7,originalPrimitive8,primitiveNumerator8,primitiveDenominator8,originalPrimitive9,primitiveNumerator9,primitiveDenominator9,originalPrimitive10,primitiveNumerator10,primitiveDenominator10,originalPrimitive11,primitiveNumerator11,primitiveDenominator11,originalPrimitive12,primitiveNumerator12,primitiveDenominator12,originalPrimitive13,primitiveNumerator13,primitiveDenominator13,originalCoefficient2,coefficientNumerator2,coefficientDenominator2,one_pow,div_one,one_mul,mul_one]
  ring
#print axioms lower_literal8
theorem term_binding10_0 (v N Z : K) : (Recon.PolynomialCircuit.eval ![v,N,Z] numerator10_0)/(Recon.PolynomialCircuit.eval ![v,N,Z] denominator10_0) = (-1 : K)*originalCoefficient7 v N 1 Z*(1) := by
  have hn : (Recon.PolynomialCircuit.eval ![v,N,Z] numerator10_0) = (-1 : K)*coefficientNumerator7 v N 1 Z*(1) := by
    simp only [numerator10_0,Recon.PolynomialCircuit.eval,coefficientNumerator7,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two] <;> ring
  have hd : (Recon.PolynomialCircuit.eval ![v,N,Z] denominator10_0) = coefficientDenominator7 v N 1 Z*(1) := by
    simp only [denominator10_0,Recon.PolynomialCircuit.eval,coefficientDenominator7,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two] <;> ring
  rw [hn,hd]
  simp only [originalCoefficient7,div_eq_mul_inv,mul_inv_rev]
  ring
#print axioms term_binding10_0
theorem term_binding10_1 (v N Z : K) : (Recon.PolynomialCircuit.eval ![v,N,Z] numerator10_1)/(Recon.PolynomialCircuit.eval ![v,N,Z] denominator10_1) = (-1 : K)*originalCoefficient8 v N 1 Z*(1) := by
  have hn : (Recon.PolynomialCircuit.eval ![v,N,Z] numerator10_1) = (-1 : K)*coefficientNumerator8 v N 1 Z*(1) := by
    simp only [numerator10_1,Recon.PolynomialCircuit.eval,coefficientNumerator8,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two] <;> ring
  have hd : (Recon.PolynomialCircuit.eval ![v,N,Z] denominator10_1) = coefficientDenominator8 v N 1 Z*(1) := by
    simp only [denominator10_1,Recon.PolynomialCircuit.eval,coefficientDenominator8,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two] <;> ring
  rw [hn,hd]
  simp only [originalCoefficient8,div_eq_mul_inv,mul_inv_rev]
  ring
#print axioms term_binding10_1
theorem term_binding10_2 (v N Z : K) : (Recon.PolynomialCircuit.eval ![v,N,Z] numerator10_2)/(Recon.PolynomialCircuit.eval ![v,N,Z] denominator10_2) = (-1 : K)*originalCoefficient9 v N 1 Z*(1) := by
  have hn : (Recon.PolynomialCircuit.eval ![v,N,Z] numerator10_2) = (-1 : K)*coefficientNumerator9 v N 1 Z*(1) := by
    simp only [numerator10_2,Recon.PolynomialCircuit.eval,coefficientNumerator9,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two] <;> ring
  have hd : (Recon.PolynomialCircuit.eval ![v,N,Z] denominator10_2) = coefficientDenominator9 v N 1 Z*(1) := by
    simp only [denominator10_2,Recon.PolynomialCircuit.eval,coefficientDenominator9,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two] <;> ring
  rw [hn,hd]
  simp only [originalCoefficient9,div_eq_mul_inv,mul_inv_rev]
  ring
#print axioms term_binding10_2
theorem term_binding10_3 (v N Z : K) : (Recon.PolynomialCircuit.eval ![v,N,Z] numerator10_3)/(Recon.PolynomialCircuit.eval ![v,N,Z] denominator10_3) = (-1 : K)*originalCoefficient12 v N 1 Z*(Holonomic.SecondSourceLower811.mixedFactor v N) := by
  have hn : (Recon.PolynomialCircuit.eval ![v,N,Z] numerator10_3) = (-1 : K)*coefficientNumerator12 v N 1 Z*(v^4*N^2) := by
    simp only [numerator10_3,Recon.PolynomialCircuit.eval,coefficientNumerator12,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two] <;> ring
  have hd : (Recon.PolynomialCircuit.eval ![v,N,Z] denominator10_3) = coefficientDenominator12 v N 1 Z*(v^6*N^4-1) := by
    simp only [denominator10_3,Recon.PolynomialCircuit.eval,coefficientDenominator12,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two] <;> ring
  rw [hn,hd]
  simp only [originalCoefficient12,Holonomic.SecondSourceLower811.mixedFactor,div_eq_mul_inv,mul_inv_rev]
  ring
#print axioms term_binding10_3
theorem term_binding10_4 (v N Z : K) : (Recon.PolynomialCircuit.eval ![v,N,Z] numerator10_4)/(Recon.PolynomialCircuit.eval ![v,N,Z] denominator10_4) = (-1 : K)*originalCoefficient13 v N 1 Z*(Holonomic.SecondSourceLower811.mixedFactor v N) := by
  have hn : (Recon.PolynomialCircuit.eval ![v,N,Z] numerator10_4) = (-1 : K)*coefficientNumerator13 v N 1 Z*(v^4*N^2) := by
    simp only [numerator10_4,Recon.PolynomialCircuit.eval,coefficientNumerator13,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two] <;> ring
  have hd : (Recon.PolynomialCircuit.eval ![v,N,Z] denominator10_4) = coefficientDenominator13 v N 1 Z*(v^6*N^4-1) := by
    simp only [denominator10_4,Recon.PolynomialCircuit.eval,coefficientDenominator13,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two] <;> ring
  rw [hn,hd]
  simp only [originalCoefficient13,Holonomic.SecondSourceLower811.mixedFactor,div_eq_mul_inv,mul_inv_rev]
  ring
#print axioms term_binding10_4
theorem term_binding10_5 (v N Z : K) : (Recon.PolynomialCircuit.eval ![v,N,Z] numerator10_5)/(Recon.PolynomialCircuit.eval ![v,N,Z] denominator10_5) = (-1 : K)*originalCoefficient14 v N 1 Z*(Holonomic.SecondSourceLower811.mixedFactor v N) := by
  have hn : (Recon.PolynomialCircuit.eval ![v,N,Z] numerator10_5) = (-1 : K)*coefficientNumerator14 v N 1 Z*(v^4*N^2) := by
    simp only [numerator10_5,Recon.PolynomialCircuit.eval,coefficientNumerator14,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two] <;> ring
  have hd : (Recon.PolynomialCircuit.eval ![v,N,Z] denominator10_5) = coefficientDenominator14 v N 1 Z*(v^6*N^4-1) := by
    simp only [denominator10_5,Recon.PolynomialCircuit.eval,coefficientDenominator14,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two] <;> ring
  rw [hn,hd]
  simp only [originalCoefficient14,Holonomic.SecondSourceLower811.mixedFactor,div_eq_mul_inv,mul_inv_rev]
  ring
#print axioms term_binding10_5
theorem lower_literal10 (v N Z : K) (h : LowerRegular v N Z) : lowerModel v N Z 10 = Recon.RationalCircuit.eval ![v,N,Z] (originalInput 140) := by
  have hz := fraction_sum_zero10 v N Z h
  rw [term_binding10_0,term_binding10_1,term_binding10_2,term_binding10_3,term_binding10_4,term_binding10_5] at hz
  have hi : originalInput 140 = .int 0 := rfl
  rw [hi]
  simp only [Recon.RationalCircuit.eval,Int.cast_zero]
  apply sub_eq_zero.mp
  change (-(originalPrimitive3 v N 1 Z)-(Holonomic.SecondSourceLower811.mixedFactor v N)*(originalPrimitive5 v N 1 Z)) - (0) = 0
  convert hz using 1
  simp only [originalPrimitive0,primitiveNumerator0,primitiveDenominator0,originalPrimitive1,primitiveNumerator1,primitiveDenominator1,originalPrimitive2,primitiveNumerator2,primitiveDenominator2,originalPrimitive3,primitiveNumerator3,primitiveDenominator3,originalPrimitive4,primitiveNumerator4,primitiveDenominator4,originalPrimitive5,primitiveNumerator5,primitiveDenominator5,originalPrimitive6,primitiveNumerator6,primitiveDenominator6,originalPrimitive7,primitiveNumerator7,primitiveDenominator7,originalPrimitive8,primitiveNumerator8,primitiveDenominator8,originalPrimitive9,primitiveNumerator9,primitiveDenominator9,originalPrimitive10,primitiveNumerator10,primitiveDenominator10,originalPrimitive11,primitiveNumerator11,primitiveDenominator11,originalPrimitive12,primitiveNumerator12,primitiveDenominator12,originalPrimitive13,primitiveNumerator13,primitiveDenominator13,originalCoefficient2,coefficientNumerator2,coefficientDenominator2,one_pow,div_one,one_mul,mul_one]
  ring
#print axioms lower_literal10
theorem term_binding14_0 (v N Z : K) : (Recon.PolynomialCircuit.eval ![v,N,Z] numerator14_0)/(Recon.PolynomialCircuit.eval ![v,N,Z] denominator14_0) = (-1 : K)*originalCoefficient15 v N 1 Z*(1) := by
  have hn : (Recon.PolynomialCircuit.eval ![v,N,Z] numerator14_0) = (-1 : K)*coefficientNumerator15 v N 1 Z*(1) := by
    simp only [numerator14_0,Recon.PolynomialCircuit.eval,coefficientNumerator15,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two] <;> ring
  have hd : (Recon.PolynomialCircuit.eval ![v,N,Z] denominator14_0) = coefficientDenominator15 v N 1 Z*(1) := by
    simp only [denominator14_0,Recon.PolynomialCircuit.eval,coefficientDenominator15,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two] <;> ring
  rw [hn,hd]
  simp only [originalCoefficient15,div_eq_mul_inv,mul_inv_rev]
  ring
#print axioms term_binding14_0
theorem term_binding14_1 (v N Z : K) : (Recon.PolynomialCircuit.eval ![v,N,Z] numerator14_1)/(Recon.PolynomialCircuit.eval ![v,N,Z] denominator14_1) = (-1 : K)*originalCoefficient16 v N 1 Z*(1) := by
  have hn : (Recon.PolynomialCircuit.eval ![v,N,Z] numerator14_1) = (-1 : K)*coefficientNumerator16 v N 1 Z*(1) := by
    simp only [numerator14_1,Recon.PolynomialCircuit.eval,coefficientNumerator16,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two] <;> ring
  have hd : (Recon.PolynomialCircuit.eval ![v,N,Z] denominator14_1) = coefficientDenominator16 v N 1 Z*(1) := by
    simp only [denominator14_1,Recon.PolynomialCircuit.eval,coefficientDenominator16,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two] <;> ring
  rw [hn,hd]
  simp only [originalCoefficient16,div_eq_mul_inv,mul_inv_rev]
  ring
#print axioms term_binding14_1
theorem term_binding14_2 (v N Z : K) : (Recon.PolynomialCircuit.eval ![v,N,Z] numerator14_2)/(Recon.PolynomialCircuit.eval ![v,N,Z] denominator14_2) = -Recon.RationalCircuit.eval ![v,N,Z] fraction24 := by
  have hn : (Recon.PolynomialCircuit.eval ![v,N,Z] numerator14_2) = -Recon.RationalCircuit.eval ![v,N,Z] numerator24 := by
    simp only [numerator14_2,K811PhysicalOffset1Literals.numerator24,Recon.PolynomialCircuit.eval,Recon.RationalCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two] <;> ring
  have hd : (Recon.PolynomialCircuit.eval ![v,N,Z] denominator14_2) = Recon.RationalCircuit.eval ![v,N,Z] denominator24 := by
    simp only [denominator14_2,K811PhysicalOffset1Literals.denominator24,Recon.PolynomialCircuit.eval,Recon.RationalCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two] <;> ring
  rw [hn,hd]
  simp only [fraction24,Recon.RationalCircuit.eval,div_eq_mul_inv]
  ring
#print axioms term_binding14_2
theorem lower_literal14 (v N Z : K) (h : LowerRegular v N Z) : lowerModel v N Z 14 = Recon.RationalCircuit.eval ![v,N,Z] (originalInput 144) := by
  have hz := fraction_sum_zero14 v N Z h
  rw [term_binding14_0,term_binding14_1,term_binding14_2] at hz
  have hi : originalInput 144 = fraction24 := rfl
  rw [hi]
  apply sub_eq_zero.mp
  change (-(originalPrimitive6 v N 1 Z)) - (Recon.RationalCircuit.eval ![v,N,Z] fraction24) = 0
  convert hz using 1
  simp only [originalPrimitive0,primitiveNumerator0,primitiveDenominator0,originalPrimitive1,primitiveNumerator1,primitiveDenominator1,originalPrimitive2,primitiveNumerator2,primitiveDenominator2,originalPrimitive3,primitiveNumerator3,primitiveDenominator3,originalPrimitive4,primitiveNumerator4,primitiveDenominator4,originalPrimitive5,primitiveNumerator5,primitiveDenominator5,originalPrimitive6,primitiveNumerator6,primitiveDenominator6,originalPrimitive7,primitiveNumerator7,primitiveDenominator7,originalPrimitive8,primitiveNumerator8,primitiveDenominator8,originalPrimitive9,primitiveNumerator9,primitiveDenominator9,originalPrimitive10,primitiveNumerator10,primitiveDenominator10,originalPrimitive11,primitiveNumerator11,primitiveDenominator11,originalPrimitive12,primitiveNumerator12,primitiveDenominator12,originalPrimitive13,primitiveNumerator13,primitiveDenominator13,originalCoefficient2,coefficientNumerator2,coefficientDenominator2,one_pow,div_one,one_mul,mul_one]
  ring
#print axioms lower_literal14
theorem term_binding18_0 (v N Z : K) : (Recon.PolynomialCircuit.eval ![v,N,Z] numerator18_0)/(Recon.PolynomialCircuit.eval ![v,N,Z] denominator18_0) = (-1 : K)*originalCoefficient17 v N 1 Z*(1) := by
  have hn : (Recon.PolynomialCircuit.eval ![v,N,Z] numerator18_0) = (-1 : K)*coefficientNumerator17 v N 1 Z*(1) := by
    simp only [numerator18_0,Recon.PolynomialCircuit.eval,coefficientNumerator17,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two] <;> ring
  have hd : (Recon.PolynomialCircuit.eval ![v,N,Z] denominator18_0) = coefficientDenominator17 v N 1 Z*(1) := by
    simp only [denominator18_0,Recon.PolynomialCircuit.eval,coefficientDenominator17,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two] <;> ring
  rw [hn,hd]
  simp only [originalCoefficient17,div_eq_mul_inv,mul_inv_rev]
  ring
#print axioms term_binding18_0
theorem term_binding18_1 (v N Z : K) : (Recon.PolynomialCircuit.eval ![v,N,Z] numerator18_1)/(Recon.PolynomialCircuit.eval ![v,N,Z] denominator18_1) = (-1 : K)*originalCoefficient18 v N 1 Z*(1) := by
  have hn : (Recon.PolynomialCircuit.eval ![v,N,Z] numerator18_1) = (-1 : K)*coefficientNumerator18 v N 1 Z*(1) := by
    simp only [numerator18_1,Recon.PolynomialCircuit.eval,coefficientNumerator18,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two] <;> ring
  have hd : (Recon.PolynomialCircuit.eval ![v,N,Z] denominator18_1) = coefficientDenominator18 v N 1 Z*(1) := by
    simp only [denominator18_1,Recon.PolynomialCircuit.eval,coefficientDenominator18,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two] <;> ring
  rw [hn,hd]
  simp only [originalCoefficient18,div_eq_mul_inv,mul_inv_rev]
  ring
#print axioms term_binding18_1
theorem term_binding18_2 (v N Z : K) : (Recon.PolynomialCircuit.eval ![v,N,Z] numerator18_2)/(Recon.PolynomialCircuit.eval ![v,N,Z] denominator18_2) = (1 : K)*originalCoefficient12 v N 1 Z*(1) := by
  have hn : (Recon.PolynomialCircuit.eval ![v,N,Z] numerator18_2) = (1 : K)*coefficientNumerator12 v N 1 Z*(1) := by
    simp only [numerator18_2,Recon.PolynomialCircuit.eval,coefficientNumerator12,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two] <;> ring
  have hd : (Recon.PolynomialCircuit.eval ![v,N,Z] denominator18_2) = coefficientDenominator12 v N 1 Z*(1) := by
    simp only [denominator18_2,Recon.PolynomialCircuit.eval,coefficientDenominator12,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two] <;> ring
  rw [hn,hd]
  simp only [originalCoefficient12,div_eq_mul_inv,mul_inv_rev]
  ring
#print axioms term_binding18_2
theorem term_binding18_3 (v N Z : K) : (Recon.PolynomialCircuit.eval ![v,N,Z] numerator18_3)/(Recon.PolynomialCircuit.eval ![v,N,Z] denominator18_3) = (1 : K)*originalCoefficient24 v N 1 Z*(1) := by
  have hn : (Recon.PolynomialCircuit.eval ![v,N,Z] numerator18_3) = (1 : K)*coefficientNumerator24 v N 1 Z*(1) := by
    simp only [numerator18_3,Recon.PolynomialCircuit.eval,coefficientNumerator24,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two] <;> ring
  have hd : (Recon.PolynomialCircuit.eval ![v,N,Z] denominator18_3) = coefficientDenominator24 v N 1 Z*(1) := by
    simp only [denominator18_3,Recon.PolynomialCircuit.eval,coefficientDenominator24,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two] <;> ring
  rw [hn,hd]
  simp only [originalCoefficient24,div_eq_mul_inv,mul_inv_rev]
  ring
#print axioms term_binding18_3
theorem term_binding18_4 (v N Z : K) : (Recon.PolynomialCircuit.eval ![v,N,Z] numerator18_4)/(Recon.PolynomialCircuit.eval ![v,N,Z] denominator18_4) = (1 : K)*originalCoefficient25 v N 1 Z*(1) := by
  have hn : (Recon.PolynomialCircuit.eval ![v,N,Z] numerator18_4) = (1 : K)*coefficientNumerator25 v N 1 Z*(1) := by
    simp only [numerator18_4,Recon.PolynomialCircuit.eval,coefficientNumerator25,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two] <;> ring
  have hd : (Recon.PolynomialCircuit.eval ![v,N,Z] denominator18_4) = coefficientDenominator25 v N 1 Z*(1) := by
    simp only [denominator18_4,Recon.PolynomialCircuit.eval,coefficientDenominator25,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two] <;> ring
  rw [hn,hd]
  simp only [originalCoefficient25,div_eq_mul_inv,mul_inv_rev]
  ring
#print axioms term_binding18_4
theorem term_binding18_5 (v N Z : K) : (Recon.PolynomialCircuit.eval ![v,N,Z] numerator18_5)/(Recon.PolynomialCircuit.eval ![v,N,Z] denominator18_5) = -Recon.RationalCircuit.eval ![v,N,Z] fraction23 := by
  have hn : (Recon.PolynomialCircuit.eval ![v,N,Z] numerator18_5) = -Recon.RationalCircuit.eval ![v,N,Z] numerator23 := by
    simp only [numerator18_5,K811PhysicalOffset1Literals.numerator23,Recon.PolynomialCircuit.eval,Recon.RationalCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two] <;> ring
  have hd : (Recon.PolynomialCircuit.eval ![v,N,Z] denominator18_5) = Recon.RationalCircuit.eval ![v,N,Z] denominator23 := by
    simp only [denominator18_5,K811PhysicalOffset1Literals.denominator23,Recon.PolynomialCircuit.eval,Recon.RationalCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two] <;> ring
  rw [hn,hd]
  simp only [fraction23,Recon.RationalCircuit.eval,div_eq_mul_inv]
  ring
#print axioms term_binding18_5
theorem lower_literal18 (v N Z : K) (h : LowerRegular v N Z) : lowerModel v N Z 18 = Recon.RationalCircuit.eval ![v,N,Z] (originalInput 148) := by
  have hz := fraction_sum_zero18 v N Z h
  rw [term_binding18_0,term_binding18_1,term_binding18_2,term_binding18_3,term_binding18_4,term_binding18_5] at hz
  have hi : originalInput 148 = fraction23 := rfl
  rw [hi]
  apply sub_eq_zero.mp
  change (-(originalPrimitive7 v N 1 Z)+(originalPrimitive10 v N 1 Z)) - (Recon.RationalCircuit.eval ![v,N,Z] fraction23) = 0
  convert hz using 1
  simp only [originalPrimitive0,primitiveNumerator0,primitiveDenominator0,originalPrimitive1,primitiveNumerator1,primitiveDenominator1,originalPrimitive2,primitiveNumerator2,primitiveDenominator2,originalPrimitive3,primitiveNumerator3,primitiveDenominator3,originalPrimitive4,primitiveNumerator4,primitiveDenominator4,originalPrimitive5,primitiveNumerator5,primitiveDenominator5,originalPrimitive6,primitiveNumerator6,primitiveDenominator6,originalPrimitive7,primitiveNumerator7,primitiveDenominator7,originalPrimitive8,primitiveNumerator8,primitiveDenominator8,originalPrimitive9,primitiveNumerator9,primitiveDenominator9,originalPrimitive10,primitiveNumerator10,primitiveDenominator10,originalPrimitive11,primitiveNumerator11,primitiveDenominator11,originalPrimitive12,primitiveNumerator12,primitiveDenominator12,originalPrimitive13,primitiveNumerator13,primitiveDenominator13,originalCoefficient2,coefficientNumerator2,coefficientDenominator2,one_pow,div_one,one_mul,mul_one]
  ring
#print axioms lower_literal18
theorem term_binding22_0 (v N Z : K) : (Recon.PolynomialCircuit.eval ![v,N,Z] numerator22_0)/(Recon.PolynomialCircuit.eval ![v,N,Z] denominator22_0) = (-1 : K)*originalCoefficient19 v N 1 Z*(1) := by
  have hn : (Recon.PolynomialCircuit.eval ![v,N,Z] numerator22_0) = (-1 : K)*coefficientNumerator19 v N 1 Z*(1) := by
    simp only [numerator22_0,Recon.PolynomialCircuit.eval,coefficientNumerator19,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two] <;> ring
  have hd : (Recon.PolynomialCircuit.eval ![v,N,Z] denominator22_0) = coefficientDenominator19 v N 1 Z*(1) := by
    simp only [denominator22_0,Recon.PolynomialCircuit.eval,coefficientDenominator19,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two] <;> ring
  rw [hn,hd]
  simp only [originalCoefficient19,div_eq_mul_inv,mul_inv_rev]
  ring
#print axioms term_binding22_0
theorem term_binding22_1 (v N Z : K) : (Recon.PolynomialCircuit.eval ![v,N,Z] numerator22_1)/(Recon.PolynomialCircuit.eval ![v,N,Z] denominator22_1) = (-1 : K)*originalCoefficient20 v N 1 Z*(1) := by
  have hn : (Recon.PolynomialCircuit.eval ![v,N,Z] numerator22_1) = (-1 : K)*coefficientNumerator20 v N 1 Z*(1) := by
    simp only [numerator22_1,Recon.PolynomialCircuit.eval,coefficientNumerator20,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two] <;> ring
  have hd : (Recon.PolynomialCircuit.eval ![v,N,Z] denominator22_1) = coefficientDenominator20 v N 1 Z*(1) := by
    simp only [denominator22_1,Recon.PolynomialCircuit.eval,coefficientDenominator20,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two] <;> ring
  rw [hn,hd]
  simp only [originalCoefficient20,div_eq_mul_inv,mul_inv_rev]
  ring
#print axioms term_binding22_1
theorem term_binding22_2 (v N Z : K) : (Recon.PolynomialCircuit.eval ![v,N,Z] numerator22_2)/(Recon.PolynomialCircuit.eval ![v,N,Z] denominator22_2) = (1 : K)*originalCoefficient26 v N 1 Z*(-Holonomic.SecondSourceLower811.selfClosedFactor v N) := by
  have hn : (Recon.PolynomialCircuit.eval ![v,N,Z] numerator22_2) = (1 : K)*coefficientNumerator26 v N 1 Z*(v^6*N^4-1) := by
    simp only [numerator22_2,Recon.PolynomialCircuit.eval,coefficientNumerator26,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two] <;> ring
  have hd : (Recon.PolynomialCircuit.eval ![v,N,Z] denominator22_2) = coefficientDenominator26 v N 1 Z*(v^2*N^2*(v^4*N^2-1)) := by
    simp only [denominator22_2,Recon.PolynomialCircuit.eval,coefficientDenominator26,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two] <;> ring
  rw [hn,hd]
  simp only [originalCoefficient26,Holonomic.SecondSourceLower811.selfClosedFactor,div_eq_mul_inv,mul_inv_rev]
  ring
#print axioms term_binding22_2
theorem term_binding22_3 (v N Z : K) : (Recon.PolynomialCircuit.eval ![v,N,Z] numerator22_3)/(Recon.PolynomialCircuit.eval ![v,N,Z] denominator22_3) = (1 : K)*originalCoefficient27 v N 1 Z*(-Holonomic.SecondSourceLower811.selfClosedFactor v N) := by
  have hn : (Recon.PolynomialCircuit.eval ![v,N,Z] numerator22_3) = (1 : K)*coefficientNumerator27 v N 1 Z*(v^6*N^4-1) := by
    simp only [numerator22_3,Recon.PolynomialCircuit.eval,coefficientNumerator27,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two] <;> ring
  have hd : (Recon.PolynomialCircuit.eval ![v,N,Z] denominator22_3) = coefficientDenominator27 v N 1 Z*(v^2*N^2*(v^4*N^2-1)) := by
    simp only [denominator22_3,Recon.PolynomialCircuit.eval,coefficientDenominator27,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two] <;> ring
  rw [hn,hd]
  simp only [originalCoefficient27,Holonomic.SecondSourceLower811.selfClosedFactor,div_eq_mul_inv,mul_inv_rev]
  ring
#print axioms term_binding22_3
theorem term_binding22_4 (v N Z : K) : (Recon.PolynomialCircuit.eval ![v,N,Z] numerator22_4)/(Recon.PolynomialCircuit.eval ![v,N,Z] denominator22_4) = (1 : K)*originalCoefficient28 v N 1 Z*(-Holonomic.SecondSourceLower811.selfClosedFactor v N) := by
  have hn : (Recon.PolynomialCircuit.eval ![v,N,Z] numerator22_4) = (1 : K)*coefficientNumerator28 v N 1 Z*(v^6*N^4-1) := by
    simp only [numerator22_4,Recon.PolynomialCircuit.eval,coefficientNumerator28,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two] <;> ring
  have hd : (Recon.PolynomialCircuit.eval ![v,N,Z] denominator22_4) = coefficientDenominator28 v N 1 Z*(v^2*N^2*(v^4*N^2-1)) := by
    simp only [denominator22_4,Recon.PolynomialCircuit.eval,coefficientDenominator28,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two] <;> ring
  rw [hn,hd]
  simp only [originalCoefficient28,Holonomic.SecondSourceLower811.selfClosedFactor,div_eq_mul_inv,mul_inv_rev]
  ring
#print axioms term_binding22_4
theorem term_binding22_5 (v N Z : K) : (Recon.PolynomialCircuit.eval ![v,N,Z] numerator22_5)/(Recon.PolynomialCircuit.eval ![v,N,Z] denominator22_5) = -Recon.RationalCircuit.eval ![v,N,Z] fraction25 := by
  have hn : (Recon.PolynomialCircuit.eval ![v,N,Z] numerator22_5) = -Recon.RationalCircuit.eval ![v,N,Z] numerator25 := by
    simp only [numerator22_5,K811PhysicalOffset1Literals.numerator25,Recon.PolynomialCircuit.eval,Recon.RationalCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two] <;> ring
  have hd : (Recon.PolynomialCircuit.eval ![v,N,Z] denominator22_5) = Recon.RationalCircuit.eval ![v,N,Z] denominator25 := by
    simp only [denominator22_5,K811PhysicalOffset1Literals.denominator25,Recon.PolynomialCircuit.eval,Recon.RationalCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two] <;> ring
  rw [hn,hd]
  simp only [fraction25,Recon.RationalCircuit.eval,div_eq_mul_inv]
  ring
#print axioms term_binding22_5
theorem lower_literal22 (v N Z : K) (h : LowerRegular v N Z) : lowerModel v N Z 22 = Recon.RationalCircuit.eval ![v,N,Z] (originalInput 152) := by
  have hz := fraction_sum_zero22 v N Z h
  rw [term_binding22_0,term_binding22_1,term_binding22_2,term_binding22_3,term_binding22_4,term_binding22_5] at hz
  have hi : originalInput 152 = fraction25 := rfl
  rw [hi]
  apply sub_eq_zero.mp
  change (-(originalPrimitive8 v N 1 Z)-(Holonomic.SecondSourceLower811.selfClosedFactor v N)*(originalPrimitive11 v N 1 Z)) - (Recon.RationalCircuit.eval ![v,N,Z] fraction25) = 0
  convert hz using 1
  simp only [originalPrimitive0,primitiveNumerator0,primitiveDenominator0,originalPrimitive1,primitiveNumerator1,primitiveDenominator1,originalPrimitive2,primitiveNumerator2,primitiveDenominator2,originalPrimitive3,primitiveNumerator3,primitiveDenominator3,originalPrimitive4,primitiveNumerator4,primitiveDenominator4,originalPrimitive5,primitiveNumerator5,primitiveDenominator5,originalPrimitive6,primitiveNumerator6,primitiveDenominator6,originalPrimitive7,primitiveNumerator7,primitiveDenominator7,originalPrimitive8,primitiveNumerator8,primitiveDenominator8,originalPrimitive9,primitiveNumerator9,primitiveDenominator9,originalPrimitive10,primitiveNumerator10,primitiveDenominator10,originalPrimitive11,primitiveNumerator11,primitiveDenominator11,originalPrimitive12,primitiveNumerator12,primitiveDenominator12,originalPrimitive13,primitiveNumerator13,primitiveDenominator13,originalCoefficient2,coefficientNumerator2,coefficientDenominator2,one_pow,div_one,one_mul,mul_one]
  ring
#print axioms lower_literal22
theorem term_binding26_0 (v N Z : K) : (Recon.PolynomialCircuit.eval ![v,N,Z] numerator26_0)/(Recon.PolynomialCircuit.eval ![v,N,Z] denominator26_0) = (-1 : K)*originalCoefficient21 v N 1 Z*(1) := by
  have hn : (Recon.PolynomialCircuit.eval ![v,N,Z] numerator26_0) = (-1 : K)*coefficientNumerator21 v N 1 Z*(1) := by
    simp only [numerator26_0,Recon.PolynomialCircuit.eval,coefficientNumerator21,coefficientNumerator21part0,coefficientNumerator21part1,coefficientNumerator21part2,coefficientNumerator21part3,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two] <;> ring
  have hd : (Recon.PolynomialCircuit.eval ![v,N,Z] denominator26_0) = coefficientDenominator21 v N 1 Z*(1) := by
    simp only [denominator26_0,Recon.PolynomialCircuit.eval,coefficientDenominator21,coefficientDenominator21part0,coefficientDenominator21part1,coefficientDenominator21part2,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two] <;> ring
  rw [hn,hd]
  simp only [originalCoefficient21,div_eq_mul_inv,mul_inv_rev]
  ring
#print axioms term_binding26_0
theorem term_binding26_1 (v N Z : K) : (Recon.PolynomialCircuit.eval ![v,N,Z] numerator26_1)/(Recon.PolynomialCircuit.eval ![v,N,Z] denominator26_1) = (-1 : K)*originalCoefficient22 v N 1 Z*(1) := by
  have hn : (Recon.PolynomialCircuit.eval ![v,N,Z] numerator26_1) = (-1 : K)*coefficientNumerator22 v N 1 Z*(1) := by
    simp only [numerator26_1,Recon.PolynomialCircuit.eval,coefficientNumerator22,coefficientNumerator22part0,coefficientNumerator22part1,coefficientNumerator22part2,coefficientNumerator22part3,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two] <;> ring
  have hd : (Recon.PolynomialCircuit.eval ![v,N,Z] denominator26_1) = coefficientDenominator22 v N 1 Z*(1) := by
    simp only [denominator26_1,Recon.PolynomialCircuit.eval,coefficientDenominator22,coefficientDenominator22part0,coefficientDenominator22part1,coefficientDenominator22part2,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two] <;> ring
  rw [hn,hd]
  simp only [originalCoefficient22,div_eq_mul_inv,mul_inv_rev]
  ring
#print axioms term_binding26_1
theorem term_binding26_2 (v N Z : K) : (Recon.PolynomialCircuit.eval ![v,N,Z] numerator26_2)/(Recon.PolynomialCircuit.eval ![v,N,Z] denominator26_2) = (-1 : K)*originalCoefficient23 v N 1 Z*(1) := by
  have hn : (Recon.PolynomialCircuit.eval ![v,N,Z] numerator26_2) = (-1 : K)*coefficientNumerator23 v N 1 Z*(1) := by
    simp only [numerator26_2,Recon.PolynomialCircuit.eval,coefficientNumerator23,coefficientNumerator23part0,coefficientNumerator23part1,coefficientNumerator23part2,coefficientNumerator23part3,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two] <;> ring
  have hd : (Recon.PolynomialCircuit.eval ![v,N,Z] denominator26_2) = coefficientDenominator23 v N 1 Z*(1) := by
    simp only [denominator26_2,Recon.PolynomialCircuit.eval,coefficientDenominator23,coefficientDenominator23part0,coefficientDenominator23part1,coefficientDenominator23part2,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two] <;> ring
  rw [hn,hd]
  simp only [originalCoefficient23,div_eq_mul_inv,mul_inv_rev]
  ring
#print axioms term_binding26_2
theorem term_binding26_3 (v N Z : K) : (Recon.PolynomialCircuit.eval ![v,N,Z] numerator26_3)/(Recon.PolynomialCircuit.eval ![v,N,Z] denominator26_3) = (-1 : K)*originalCoefficient12 v N 1 Z*(Holonomic.SecondSourceLower811.mixedFactor v N) := by
  have hn : (Recon.PolynomialCircuit.eval ![v,N,Z] numerator26_3) = (-1 : K)*coefficientNumerator12 v N 1 Z*(v^4*N^2) := by
    simp only [numerator26_3,Recon.PolynomialCircuit.eval,coefficientNumerator12,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two] <;> ring
  have hd : (Recon.PolynomialCircuit.eval ![v,N,Z] denominator26_3) = coefficientDenominator12 v N 1 Z*(v^6*N^4-1) := by
    simp only [denominator26_3,Recon.PolynomialCircuit.eval,coefficientDenominator12,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two] <;> ring
  rw [hn,hd]
  simp only [originalCoefficient12,Holonomic.SecondSourceLower811.mixedFactor,div_eq_mul_inv,mul_inv_rev]
  ring
#print axioms term_binding26_3
theorem term_binding26_4 (v N Z : K) : (Recon.PolynomialCircuit.eval ![v,N,Z] numerator26_4)/(Recon.PolynomialCircuit.eval ![v,N,Z] denominator26_4) = (-1 : K)*originalCoefficient24 v N 1 Z*(Holonomic.SecondSourceLower811.mixedFactor v N) := by
  have hn : (Recon.PolynomialCircuit.eval ![v,N,Z] numerator26_4) = (-1 : K)*coefficientNumerator24 v N 1 Z*(v^4*N^2) := by
    simp only [numerator26_4,Recon.PolynomialCircuit.eval,coefficientNumerator24,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two] <;> ring
  have hd : (Recon.PolynomialCircuit.eval ![v,N,Z] denominator26_4) = coefficientDenominator24 v N 1 Z*(v^6*N^4-1) := by
    simp only [denominator26_4,Recon.PolynomialCircuit.eval,coefficientDenominator24,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two] <;> ring
  rw [hn,hd]
  simp only [originalCoefficient24,Holonomic.SecondSourceLower811.mixedFactor,div_eq_mul_inv,mul_inv_rev]
  ring
#print axioms term_binding26_4
theorem term_binding26_5 (v N Z : K) : (Recon.PolynomialCircuit.eval ![v,N,Z] numerator26_5)/(Recon.PolynomialCircuit.eval ![v,N,Z] denominator26_5) = (-1 : K)*originalCoefficient25 v N 1 Z*(Holonomic.SecondSourceLower811.mixedFactor v N) := by
  have hn : (Recon.PolynomialCircuit.eval ![v,N,Z] numerator26_5) = (-1 : K)*coefficientNumerator25 v N 1 Z*(v^4*N^2) := by
    simp only [numerator26_5,Recon.PolynomialCircuit.eval,coefficientNumerator25,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two] <;> ring
  have hd : (Recon.PolynomialCircuit.eval ![v,N,Z] denominator26_5) = coefficientDenominator25 v N 1 Z*(v^6*N^4-1) := by
    simp only [denominator26_5,Recon.PolynomialCircuit.eval,coefficientDenominator25,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two] <;> ring
  rw [hn,hd]
  simp only [originalCoefficient25,Holonomic.SecondSourceLower811.mixedFactor,div_eq_mul_inv,mul_inv_rev]
  ring
#print axioms term_binding26_5
theorem term_binding26_6 (v N Z : K) : (Recon.PolynomialCircuit.eval ![v,N,Z] numerator26_6)/(Recon.PolynomialCircuit.eval ![v,N,Z] denominator26_6) = (-1 : K)*originalCoefficient26 v N 1 Z*(Holonomic.SecondSourceLower811.selfTopFactor v N) := by
  have hn : (Recon.PolynomialCircuit.eval ![v,N,Z] numerator26_6) = (-1 : K)*coefficientNumerator26 v N 1 Z*(v^2) := by
    simp only [numerator26_6,Recon.PolynomialCircuit.eval,coefficientNumerator26,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two] <;> ring
  have hd : (Recon.PolynomialCircuit.eval ![v,N,Z] denominator26_6) = coefficientDenominator26 v N 1 Z*(v^4*N^2-1) := by
    simp only [denominator26_6,Recon.PolynomialCircuit.eval,coefficientDenominator26,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two] <;> ring
  rw [hn,hd]
  simp only [originalCoefficient26,Holonomic.SecondSourceLower811.selfTopFactor,div_eq_mul_inv,mul_inv_rev]
  ring
#print axioms term_binding26_6
theorem term_binding26_7 (v N Z : K) : (Recon.PolynomialCircuit.eval ![v,N,Z] numerator26_7)/(Recon.PolynomialCircuit.eval ![v,N,Z] denominator26_7) = (-1 : K)*originalCoefficient27 v N 1 Z*(Holonomic.SecondSourceLower811.selfTopFactor v N) := by
  have hn : (Recon.PolynomialCircuit.eval ![v,N,Z] numerator26_7) = (-1 : K)*coefficientNumerator27 v N 1 Z*(v^2) := by
    simp only [numerator26_7,Recon.PolynomialCircuit.eval,coefficientNumerator27,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two] <;> ring
  have hd : (Recon.PolynomialCircuit.eval ![v,N,Z] denominator26_7) = coefficientDenominator27 v N 1 Z*(v^4*N^2-1) := by
    simp only [denominator26_7,Recon.PolynomialCircuit.eval,coefficientDenominator27,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two] <;> ring
  rw [hn,hd]
  simp only [originalCoefficient27,Holonomic.SecondSourceLower811.selfTopFactor,div_eq_mul_inv,mul_inv_rev]
  ring
#print axioms term_binding26_7
theorem term_binding26_8 (v N Z : K) : (Recon.PolynomialCircuit.eval ![v,N,Z] numerator26_8)/(Recon.PolynomialCircuit.eval ![v,N,Z] denominator26_8) = (-1 : K)*originalCoefficient28 v N 1 Z*(Holonomic.SecondSourceLower811.selfTopFactor v N) := by
  have hn : (Recon.PolynomialCircuit.eval ![v,N,Z] numerator26_8) = (-1 : K)*coefficientNumerator28 v N 1 Z*(v^2) := by
    simp only [numerator26_8,Recon.PolynomialCircuit.eval,coefficientNumerator28,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two] <;> ring
  have hd : (Recon.PolynomialCircuit.eval ![v,N,Z] denominator26_8) = coefficientDenominator28 v N 1 Z*(v^4*N^2-1) := by
    simp only [denominator26_8,Recon.PolynomialCircuit.eval,coefficientDenominator28,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two] <;> ring
  rw [hn,hd]
  simp only [originalCoefficient28,Holonomic.SecondSourceLower811.selfTopFactor,div_eq_mul_inv,mul_inv_rev]
  ring
#print axioms term_binding26_8
theorem lower_literal26 (v N Z : K) (h : LowerRegular v N Z) : lowerModel v N Z 26 = Recon.RationalCircuit.eval ![v,N,Z] (originalInput 156) := by
  have hz := fraction_sum_zero26 v N Z h
  rw [term_binding26_0,term_binding26_1,term_binding26_2,term_binding26_3,term_binding26_4,term_binding26_5,term_binding26_6,term_binding26_7,term_binding26_8] at hz
  have hi : originalInput 156 = .int 0 := rfl
  rw [hi]
  simp only [Recon.RationalCircuit.eval,Int.cast_zero]
  apply sub_eq_zero.mp
  change (-(originalPrimitive9 v N 1 Z)-(Holonomic.SecondSourceLower811.mixedFactor v N)*(originalPrimitive10 v N 1 Z)-(Holonomic.SecondSourceLower811.selfTopFactor v N)*(originalPrimitive11 v N 1 Z)) - (0) = 0
  convert hz using 1
  simp only [originalPrimitive0,primitiveNumerator0,primitiveDenominator0,originalPrimitive1,primitiveNumerator1,primitiveDenominator1,originalPrimitive2,primitiveNumerator2,primitiveDenominator2,originalPrimitive3,primitiveNumerator3,primitiveDenominator3,originalPrimitive4,primitiveNumerator4,primitiveDenominator4,originalPrimitive5,primitiveNumerator5,primitiveDenominator5,originalPrimitive6,primitiveNumerator6,primitiveDenominator6,originalPrimitive7,primitiveNumerator7,primitiveDenominator7,originalPrimitive8,primitiveNumerator8,primitiveDenominator8,originalPrimitive9,primitiveNumerator9,primitiveDenominator9,originalPrimitive10,primitiveNumerator10,primitiveDenominator10,originalPrimitive11,primitiveNumerator11,primitiveDenominator11,originalPrimitive12,primitiveNumerator12,primitiveDenominator12,originalPrimitive13,primitiveNumerator13,primitiveDenominator13,originalCoefficient2,coefficientNumerator2,coefficientDenominator2,one_pow,div_one,one_mul,mul_one]
  ring
#print axioms lower_literal26
theorem term_binding28_0 (v N Z : K) : (Recon.PolynomialCircuit.eval ![v,N,Z] numerator28_0)/(Recon.PolynomialCircuit.eval ![v,N,Z] denominator28_0) = (-1 : K)*originalCoefficient29 v N 1 Z*(1) := by
  have hn : (Recon.PolynomialCircuit.eval ![v,N,Z] numerator28_0) = (-1 : K)*coefficientNumerator29 v N 1 Z*(1) := by
    simp only [numerator28_0,Recon.PolynomialCircuit.eval,coefficientNumerator29,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two] <;> ring
  have hd : (Recon.PolynomialCircuit.eval ![v,N,Z] denominator28_0) = coefficientDenominator29 v N 1 Z*(1) := by
    simp only [denominator28_0,Recon.PolynomialCircuit.eval,coefficientDenominator29,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two] <;> ring
  rw [hn,hd]
  simp only [originalCoefficient29,div_eq_mul_inv,mul_inv_rev]
  ring
#print axioms term_binding28_0
theorem term_binding28_1 (v N Z : K) : (Recon.PolynomialCircuit.eval ![v,N,Z] numerator28_1)/(Recon.PolynomialCircuit.eval ![v,N,Z] denominator28_1) = (-1 : K)*originalCoefficient30 v N 1 Z*(1) := by
  have hn : (Recon.PolynomialCircuit.eval ![v,N,Z] numerator28_1) = (-1 : K)*coefficientNumerator30 v N 1 Z*(1) := by
    simp only [numerator28_1,Recon.PolynomialCircuit.eval,coefficientNumerator30,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two] <;> ring
  have hd : (Recon.PolynomialCircuit.eval ![v,N,Z] denominator28_1) = coefficientDenominator30 v N 1 Z*(1) := by
    simp only [denominator28_1,Recon.PolynomialCircuit.eval,coefficientDenominator30,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two] <;> ring
  rw [hn,hd]
  simp only [originalCoefficient30,div_eq_mul_inv,mul_inv_rev]
  ring
#print axioms term_binding28_1
theorem term_binding28_2 (v N Z : K) : (Recon.PolynomialCircuit.eval ![v,N,Z] numerator28_2)/(Recon.PolynomialCircuit.eval ![v,N,Z] denominator28_2) = -Recon.RationalCircuit.eval ![v,N,Z] fraction26 := by
  have hn : (Recon.PolynomialCircuit.eval ![v,N,Z] numerator28_2) = -Recon.RationalCircuit.eval ![v,N,Z] numerator26 := by
    simp only [numerator28_2,K811PhysicalOffset1Literals.numerator26,Recon.PolynomialCircuit.eval,Recon.RationalCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two] <;> ring
  have hd : (Recon.PolynomialCircuit.eval ![v,N,Z] denominator28_2) = Recon.RationalCircuit.eval ![v,N,Z] denominator26 := by
    simp only [denominator28_2,K811PhysicalOffset1Literals.denominator26,Recon.PolynomialCircuit.eval,Recon.RationalCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two] <;> ring
  rw [hn,hd]
  simp only [fraction26,Recon.RationalCircuit.eval,div_eq_mul_inv]
  ring
#print axioms term_binding28_2
theorem lower_literal28 (v N Z : K) (h : LowerRegular v N Z) : lowerModel v N Z 28 = Recon.RationalCircuit.eval ![v,N,Z] (originalInput 158) := by
  have hz := fraction_sum_zero28 v N Z h
  rw [term_binding28_0,term_binding28_1,term_binding28_2] at hz
  have hi : originalInput 158 = fraction26 := rfl
  rw [hi]
  apply sub_eq_zero.mp
  change (-(originalPrimitive12 v N 1 Z)) - (Recon.RationalCircuit.eval ![v,N,Z] fraction26) = 0
  convert hz using 1
  simp only [originalPrimitive0,primitiveNumerator0,primitiveDenominator0,originalPrimitive1,primitiveNumerator1,primitiveDenominator1,originalPrimitive2,primitiveNumerator2,primitiveDenominator2,originalPrimitive3,primitiveNumerator3,primitiveDenominator3,originalPrimitive4,primitiveNumerator4,primitiveDenominator4,originalPrimitive5,primitiveNumerator5,primitiveDenominator5,originalPrimitive6,primitiveNumerator6,primitiveDenominator6,originalPrimitive7,primitiveNumerator7,primitiveDenominator7,originalPrimitive8,primitiveNumerator8,primitiveDenominator8,originalPrimitive9,primitiveNumerator9,primitiveDenominator9,originalPrimitive10,primitiveNumerator10,primitiveDenominator10,originalPrimitive11,primitiveNumerator11,primitiveDenominator11,originalPrimitive12,primitiveNumerator12,primitiveDenominator12,originalPrimitive13,primitiveNumerator13,primitiveDenominator13,originalCoefficient2,coefficientNumerator2,coefficientDenominator2,one_pow,div_one,one_mul,mul_one]
  ring
#print axioms lower_literal28
theorem term_binding30_0 (v N Z : K) : (Recon.PolynomialCircuit.eval ![v,N,Z] numerator30_0)/(Recon.PolynomialCircuit.eval ![v,N,Z] denominator30_0) = (-1 : K)*originalCoefficient31 v N 1 Z*(1) := by
  have hn : (Recon.PolynomialCircuit.eval ![v,N,Z] numerator30_0) = (-1 : K)*coefficientNumerator31 v N 1 Z*(1) := by
    simp only [numerator30_0,Recon.PolynomialCircuit.eval,coefficientNumerator31,coefficientNumerator31part0,coefficientNumerator31part1,coefficientNumerator31part2,coefficientNumerator31part3,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two] <;> ring
  have hd : (Recon.PolynomialCircuit.eval ![v,N,Z] denominator30_0) = coefficientDenominator31 v N 1 Z*(1) := by
    simp only [denominator30_0,Recon.PolynomialCircuit.eval,coefficientDenominator31,coefficientDenominator31part0,coefficientDenominator31part1,coefficientDenominator31part2,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two] <;> ring
  rw [hn,hd]
  simp only [originalCoefficient31,div_eq_mul_inv,mul_inv_rev]
  ring
#print axioms term_binding30_0
theorem term_binding30_1 (v N Z : K) : (Recon.PolynomialCircuit.eval ![v,N,Z] numerator30_1)/(Recon.PolynomialCircuit.eval ![v,N,Z] denominator30_1) = (-1 : K)*originalCoefficient32 v N 1 Z*(1) := by
  have hn : (Recon.PolynomialCircuit.eval ![v,N,Z] numerator30_1) = (-1 : K)*coefficientNumerator32 v N 1 Z*(1) := by
    simp only [numerator30_1,Recon.PolynomialCircuit.eval,coefficientNumerator32,coefficientNumerator32part0,coefficientNumerator32part1,coefficientNumerator32part2,coefficientNumerator32part3,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two] <;> ring
  have hd : (Recon.PolynomialCircuit.eval ![v,N,Z] denominator30_1) = coefficientDenominator32 v N 1 Z*(1) := by
    simp only [denominator30_1,Recon.PolynomialCircuit.eval,coefficientDenominator32,coefficientDenominator32part0,coefficientDenominator32part1,coefficientDenominator32part2,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two] <;> ring
  rw [hn,hd]
  simp only [originalCoefficient32,div_eq_mul_inv,mul_inv_rev]
  ring
#print axioms term_binding30_1
theorem term_binding30_2 (v N Z : K) : (Recon.PolynomialCircuit.eval ![v,N,Z] numerator30_2)/(Recon.PolynomialCircuit.eval ![v,N,Z] denominator30_2) = (-1 : K)*originalCoefficient33 v N 1 Z*(1) := by
  have hn : (Recon.PolynomialCircuit.eval ![v,N,Z] numerator30_2) = (-1 : K)*coefficientNumerator33 v N 1 Z*(1) := by
    simp only [numerator30_2,Recon.PolynomialCircuit.eval,coefficientNumerator33,coefficientNumerator33part0,coefficientNumerator33part1,coefficientNumerator33part2,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two] <;> ring
  have hd : (Recon.PolynomialCircuit.eval ![v,N,Z] denominator30_2) = coefficientDenominator33 v N 1 Z*(1) := by
    simp only [denominator30_2,Recon.PolynomialCircuit.eval,coefficientDenominator33,coefficientDenominator33part0,coefficientDenominator33part1,coefficientDenominator33part2,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two] <;> ring
  rw [hn,hd]
  simp only [originalCoefficient33,div_eq_mul_inv,mul_inv_rev]
  ring
#print axioms term_binding30_2
theorem term_binding30_3 (v N Z : K) : (Recon.PolynomialCircuit.eval ![v,N,Z] numerator30_3)/(Recon.PolynomialCircuit.eval ![v,N,Z] denominator30_3) = -Recon.RationalCircuit.eval ![v,N,Z] fraction27 := by
  have hn : (Recon.PolynomialCircuit.eval ![v,N,Z] numerator30_3) = -Recon.RationalCircuit.eval ![v,N,Z] numerator27 := by
    simp only [numerator30_3,K811PhysicalOffset1Literals.numerator27,Recon.PolynomialCircuit.eval,Recon.RationalCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two] <;> ring
  have hd : (Recon.PolynomialCircuit.eval ![v,N,Z] denominator30_3) = Recon.RationalCircuit.eval ![v,N,Z] denominator27 := by
    simp only [denominator30_3,K811PhysicalOffset1Literals.denominator27,Recon.PolynomialCircuit.eval,Recon.RationalCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two] <;> ring
  rw [hn,hd]
  simp only [fraction27,Recon.RationalCircuit.eval,div_eq_mul_inv]
  ring
#print axioms term_binding30_3
theorem lower_literal30 (v N Z : K) (h : LowerRegular v N Z) : lowerModel v N Z 30 = Recon.RationalCircuit.eval ![v,N,Z] (originalInput 160) := by
  have hz := fraction_sum_zero30 v N Z h
  rw [term_binding30_0,term_binding30_1,term_binding30_2,term_binding30_3] at hz
  have hi : originalInput 160 = fraction27 := rfl
  rw [hi]
  apply sub_eq_zero.mp
  change (-(originalPrimitive13 v N 1 Z)) - (Recon.RationalCircuit.eval ![v,N,Z] fraction27) = 0
  convert hz using 1
  simp only [originalPrimitive0,primitiveNumerator0,primitiveDenominator0,originalPrimitive1,primitiveNumerator1,primitiveDenominator1,originalPrimitive2,primitiveNumerator2,primitiveDenominator2,originalPrimitive3,primitiveNumerator3,primitiveDenominator3,originalPrimitive4,primitiveNumerator4,primitiveDenominator4,originalPrimitive5,primitiveNumerator5,primitiveDenominator5,originalPrimitive6,primitiveNumerator6,primitiveDenominator6,originalPrimitive7,primitiveNumerator7,primitiveDenominator7,originalPrimitive8,primitiveNumerator8,primitiveDenominator8,originalPrimitive9,primitiveNumerator9,primitiveDenominator9,originalPrimitive10,primitiveNumerator10,primitiveDenominator10,originalPrimitive11,primitiveNumerator11,primitiveDenominator11,originalPrimitive12,primitiveNumerator12,primitiveDenominator12,originalPrimitive13,primitiveNumerator13,primitiveDenominator13,originalCoefficient2,coefficientNumerator2,coefficientDenominator2,one_pow,div_one,one_mul,mul_one]
  ring
#print axioms lower_literal30
end
end JonesRec.Skein.K811PhysicalColorLowerActualLiterals

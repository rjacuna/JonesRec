import JonesRec.Skein.K811PhysicalColorUpperModel
import JonesRec.Skein.K811PhysicalColorUpperDomain
import JonesRec.Skein.K811PhysicalOffset1Literals
namespace JonesRec.Skein.K811PhysicalColorUpperActualLiterals
open K811PhysicalColorUpperSharedPolynomial K811PhysicalColorUpperSharedFractions K811PhysicalColorUpperModel
open Holonomic.PhysicalSecondCreatedPrefix811 Holonomic.TerminalFirstRecipes811
open K811PhysicalOffset1Literals
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
noncomputable section
variable {K : Type*} [Field K] [Algebra ℚ K]
local instance : CharZero K := algebraRat.charZero K
def constantN : Recon.PolynomialCircuit.Expr 3 := (.add (.add (.int 0) (.int (1))) (.mul (.mul (.int (-1)) (.pow (.var 0) 6)) (.pow (.var 1) 4)))
def constantD : Recon.PolynomialCircuit.Expr 3 := (.add (.add (.int 0) (.mul (.mul (.int (-1)) (.pow (.var 0) 5)) (.pow (.var 1) 4))) (.mul (.mul (.int (1)) (.pow (.var 0) 7)) (.pow (.var 1) 4)))
def mixedN : Recon.PolynomialCircuit.Expr 3 := (.add (.add (.int 0) (.int (-1))) (.mul (.mul (.int (1)) (.pow (.var 0) 6)) (.pow (.var 1) 4)))
def mixedD : Recon.PolynomialCircuit.Expr 3 := (.add (.int 0) (.mul (.mul (.int (1)) (.pow (.var 0) 9)) (.pow (.var 1) 6)))
def childN : Recon.PolynomialCircuit.Expr 3 := (.add (.add (.int 0) (.mul (.mul (.int (-1)) (.pow (.var 0) 2)) (.pow (.var 1) 2))) (.mul (.mul (.int (1)) (.pow (.var 0) 4)) (.pow (.var 1) 2)))
def childD : Recon.PolynomialCircuit.Expr 3 := (.add (.add (.int 0) (.int (-1))) (.mul (.mul (.int (1)) (.pow (.var 0) 6)) (.pow (.var 1) 4)))
def faceN : Recon.PolynomialCircuit.Expr 3 := (.add (.add (.add (.add (.add (.add (.add (.add (.int 0) (.int (-1))) (.mul (.int (1)) (.pow (.var 0) 2))) (.mul (.mul (.int (-1)) (.pow (.var 0) 2)) (.pow (.var 1) 2))) (.mul (.mul (.mul (.int (1)) (.pow (.var 0) 2)) (.pow (.var 1) 2)) (.pow (.var 2) 1))) (.mul (.mul (.int (1)) (.pow (.var 0) 4)) (.pow (.var 1) 2))) (.mul (.mul (.mul (.int (-1)) (.pow (.var 0) 4)) (.pow (.var 1) 2)) (.pow (.var 2) 1))) (.mul (.mul (.mul (.int (1)) (.pow (.var 0) 4)) (.pow (.var 1) 4)) (.pow (.var 2) 1))) (.mul (.mul (.mul (.int (-1)) (.pow (.var 0) 6)) (.pow (.var 1) 4)) (.pow (.var 2) 1)))
def faceD : Recon.PolynomialCircuit.Expr 3 := (.add (.add (.add (.add (.int 0) (.mul (.int (1)) (.pow (.var 0) 1))) (.mul (.mul (.int (-1)) (.pow (.var 0) 5)) (.pow (.var 1) 2))) (.mul (.mul (.mul (.int (-1)) (.pow (.var 0) 5)) (.pow (.var 1) 2)) (.pow (.var 2) 1))) (.mul (.mul (.mul (.int (1)) (.pow (.var 0) 9)) (.pow (.var 1) 4)) (.pow (.var 2) 1)))
theorem face_binding (v N Z : K) (hv : v ≠ 0) : (Recon.PolynomialCircuit.eval ![v,N,Z] faceN)/(Recon.PolynomialCircuit.eval ![v,N,Z] faceD) = Holonomic.PhysicalSecondCreatedRational811.rationalFaceCoefficient v N Z := by
  have he : v-v⁻¹=(v^2-1)/v := by field_simp <;> ring
  have hN : (Recon.PolynomialCircuit.eval ![v,N,Z] faceN) = -((v^2-1)*(1+v^2*N^2)*(v^2*N^2*Z-1)) := by simp only [faceN,Recon.PolynomialCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two] <;> ring
  have hD : (Recon.PolynomialCircuit.eval ![v,N,Z] faceD) = v*((v^4*N^2-1)*(v^4*N^2*Z-1)) := by simp only [faceD,Recon.PolynomialCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two] <;> ring
  rw [hN,hD]
  unfold Holonomic.PhysicalSecondCreatedRational811.rationalFaceCoefficient
  rw [he]
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring
#print axioms face_binding
theorem child_binding (v N Z : K) (h : UpperRegular v N Z) : (Recon.PolynomialCircuit.eval ![v,N,Z] childN)/(Recon.PolynomialCircuit.eval ![v,N,Z] childD) = childRational v N := by
  have hv : v ≠ 0 := by convert h.f1 using 1 <;> simp only [factor1,Recon.PolynomialCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two] <;> ring
  have hn : N ≠ 0 := by convert h.f0 using 1 <;> simp only [factor0,Recon.PolynomialCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two] <;> ring
  have hm : v^3*N^2-1 ≠ 0 := by convert h.f6 using 1 <;> simp only [factor6,Recon.PolynomialCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two] <;> ring
  have hp : v^3*N^2+1 ≠ 0 := by convert h.f7 using 1 <;> simp only [factor7,Recon.PolynomialCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two] <;> ring
  have hd : v^6*N^4-1 ≠ 0 := by
    have he : v^6*N^4-1=(v^3*N^2-1)*(v^3*N^2+1) := by ring
    rw [he]; exact mul_ne_zero hm hp
  have eN : (Recon.PolynomialCircuit.eval ![v,N,Z] childN) = v^2*N^2*(v^2-1) := by simp only [childN,Recon.PolynomialCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two] <;> ring
  have eD : (Recon.PolynomialCircuit.eval ![v,N,Z] childD) = v^6*N^4-1 := by simp only [childD,Recon.PolynomialCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two] <;> ring
  rw [eN,eD]
  unfold childRational
  field_simp [hv,hn,hd] <;> ring
#print axioms child_binding
theorem constant_binding (v N Z : K) : (Recon.PolynomialCircuit.eval ![v,N,Z] constantN)/(Recon.PolynomialCircuit.eval ![v,N,Z] constantD) = constantCoefficient v N := by
  unfold constantCoefficient
  apply congrArg₂ (fun x y : K => x/y)
  · simp only [constantN,Recon.PolynomialCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two] <;> ring
  · simp only [constantD,Recon.PolynomialCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two] <;> ring
theorem mixed_binding (v N Z : K) : (Recon.PolynomialCircuit.eval ![v,N,Z] mixedN)/(Recon.PolynomialCircuit.eval ![v,N,Z] mixedD) = mixedCoefficient v N := by
  unfold mixedCoefficient
  apply congrArg₂ (fun x y : K => x/y)
  · simp only [mixedN,Recon.PolynomialCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two] <;> ring
  · simp only [mixedD,Recon.PolynomialCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two] <;> ring
theorem term_binding0_0 (v N Z : K) (h : UpperRegular v N Z) (hv : v ≠ 0) : (Recon.PolynomialCircuit.eval ![v,N,Z] numerator0_0)/(Recon.PolynomialCircuit.eval ![v,N,Z] denominator0_0) = Holonomic.PhysicalSecondPrimitiveTopCoefficients811.Data.targetValue0 v N Z := by
  simp only [numerator0_0,denominator0_0,Holonomic.PhysicalSecondPrimitiveTopCoefficients811.Data.targetValue0,Holonomic.PhysicalSecondPrimitiveTopCoefficients811.Data.poly71part0,Holonomic.PhysicalSecondPrimitiveTopCoefficients811.Data.poly71part1,Holonomic.PhysicalSecondPrimitiveTopCoefficients811.Data.poly71,Holonomic.PhysicalSecondPrimitiveTopCoefficients811.Data.poly72part0,Holonomic.PhysicalSecondPrimitiveTopCoefficients811.Data.poly72,Recon.PolynomialCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,div_eq_mul_inv]
  apply congrArg₂ (fun x y : K => x*y)
  · ring
  · apply congrArg (fun x : K => x⁻¹)
    ring
#print axioms term_binding0_0
theorem leafN0_1 (v N Z : K) : (Recon.PolynomialCircuit.eval ![v,N,Z] numerator0_1) = (Recon.PolynomialCircuit.eval ![v,N,Z] faceN)*(Recon.PolynomialCircuit.eval ![v,N,Z] mixedN) := by
  simp only [numerator0_1,faceN,constantN,mixedN,childN,Recon.PolynomialCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two] <;> ring
theorem leafD0_1 (v N Z : K) : (Recon.PolynomialCircuit.eval ![v,N,Z] denominator0_1) = (Recon.PolynomialCircuit.eval ![v,N,Z] faceD)*(Recon.PolynomialCircuit.eval ![v,N,Z] mixedD) := by
  simp only [denominator0_1,faceD,constantD,mixedD,childD,Recon.PolynomialCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two] <;> ring
theorem term_binding0_1 (v N Z : K) (h : UpperRegular v N Z) (hv : v ≠ 0) : (Recon.PolynomialCircuit.eval ![v,N,Z] numerator0_1)/(Recon.PolynomialCircuit.eval ![v,N,Z] denominator0_1) = Holonomic.PhysicalSecondCreatedRational811.rationalFaceCoefficient v N Z*(mixedCoefficient v N) := by
  rw [leafN0_1,leafD0_1,mul_div_mul_comm,face_binding v N Z hv]
  congr 1
  exact mixed_binding v N Z
#print axioms term_binding0_1
def recipeNumerator0_2 : Recon.PolynomialCircuit.Expr 3 := (.add (.add (.int 0) (.int (1))) (.mul (.int (-1)) (.pow (.var 0) 2)))
def recipeDenominator0_2 : Recon.PolynomialCircuit.Expr 3 := (.add (.add (.add (.int 0) (.mul (.mul (.int (1)) (.pow (.var 0) 4)) (.pow (.var 1) 2))) (.mul (.mul (.int (-1)) (.pow (.var 0) 6)) (.pow (.var 1) 2))) (.mul (.mul (.int (1)) (.pow (.var 0) 8)) (.pow (.var 1) 4)))
theorem leafN0_2 (v N Z : K) : (Recon.PolynomialCircuit.eval ![v,N,Z] numerator0_2) = (Recon.PolynomialCircuit.eval ![v,N,Z] faceN)*(Recon.PolynomialCircuit.eval ![v,N,Z] (.mul (.int (-1)) (.mul constantN recipeNumerator0_2))) := by
  simp only [numerator0_2,faceN,constantN,mixedN,childN,recipeNumerator0_2,Recon.PolynomialCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two] <;> ring
theorem leafD0_2 (v N Z : K) : (Recon.PolynomialCircuit.eval ![v,N,Z] denominator0_2) = (Recon.PolynomialCircuit.eval ![v,N,Z] faceD)*(Recon.PolynomialCircuit.eval ![v,N,Z] (.mul constantD recipeDenominator0_2)) := by
  simp only [denominator0_2,faceD,constantD,mixedD,childD,recipeDenominator0_2,Recon.PolynomialCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two] <;> ring
theorem term_binding0_2 (v N Z : K) (h : UpperRegular v N Z) (hv : v ≠ 0) : (Recon.PolynomialCircuit.eval ![v,N,Z] numerator0_2)/(Recon.PolynomialCircuit.eval ![v,N,Z] denominator0_2) = Holonomic.PhysicalSecondCreatedRational811.rationalFaceCoefficient v N Z*(-(constantCoefficient v N)*originalValue v N 1 66) := by
  rw [leafN0_2,leafD0_2,mul_div_mul_comm,face_binding v N Z hv]
  congr 1
  have eR : originalValue v N 1 66 = Recon.PolynomialCircuit.eval ![v,N,1] originalNumerator66 / Recon.PolynomialCircuit.eval ![v,N,1] originalDenominator66 := by rfl
  have eN : (Recon.PolynomialCircuit.eval ![v,N,Z] recipeNumerator0_2) = Recon.PolynomialCircuit.eval ![v,N,1] originalNumerator66 := by
    simp only [recipeNumerator0_2,originalNumerator66,Recon.PolynomialCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two] <;> ring
  have eD : (Recon.PolynomialCircuit.eval ![v,N,Z] recipeDenominator0_2) = Recon.PolynomialCircuit.eval ![v,N,1] originalDenominator66 := by
    simp only [recipeDenominator0_2,originalDenominator66,Recon.PolynomialCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two] <;> ring
  simp only [Recon.PolynomialCircuit.eval,Int.cast_neg,Int.cast_one,neg_one_mul]
  rw [neg_div,mul_div_mul_comm,constant_binding v N Z,eN,eD,eR]
  ring
#print axioms term_binding0_2
theorem term_binding0_3 (v N Z : K) (h : UpperRegular v N Z) (hv : v ≠ 0) : (Recon.PolynomialCircuit.eval ![v,N,Z] numerator0_3)/(Recon.PolynomialCircuit.eval ![v,N,Z] denominator0_3) = -(Recon.RationalCircuit.eval ![v,N,Z] (originalInput 162)) := by
  change (Recon.PolynomialCircuit.eval ![v,N,Z] numerator0_3)/(Recon.PolynomialCircuit.eval ![v,N,Z] denominator0_3) = -(Recon.RationalCircuit.eval ![v,N,Z] K811PhysicalOffset1Literals.fraction28)
  have hN : (Recon.PolynomialCircuit.eval ![v,N,Z] numerator0_3) = -(Recon.RationalCircuit.eval ![v,N,Z] K811PhysicalOffset1Literals.numerator28) := by
    simp only [numerator0_3,K811PhysicalOffset1Literals.numerator28,Recon.RationalCircuit.eval,Recon.PolynomialCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two] <;> ring
  have hD : (Recon.PolynomialCircuit.eval ![v,N,Z] denominator0_3) = Recon.RationalCircuit.eval ![v,N,Z] K811PhysicalOffset1Literals.denominator28 := by
    simp only [denominator0_3,K811PhysicalOffset1Literals.denominator28,Recon.RationalCircuit.eval,Recon.PolynomialCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two] <;> ring
  rw [hN,hD]
  simp only [K811PhysicalOffset1Literals.fraction28,Recon.RationalCircuit.eval,div_eq_mul_inv,neg_mul]
#print axioms term_binding0_3
theorem upper_literal0 (v N Z : K) (h : UpperRegular v N Z) (hv : v ≠ 0) : upperModel v N Z 0 = Recon.RationalCircuit.eval ![v,N,Z] (originalInput 162) := by
  have hh := fraction_sum_zero0 v N Z h
  rw [term_binding0_0 v N Z h hv,term_binding0_1 v N Z h hv,term_binding0_2 v N Z h hv,term_binding0_3 v N Z h hv] at hh
  apply sub_eq_zero.mp
  change (Holonomic.PhysicalSecondPrimitiveTopCoefficients811.Data.targetValue0 v N Z + Holonomic.PhysicalSecondCreatedRational811.rationalFaceCoefficient v N Z*(mixedCoefficient v N-constantCoefficient v N*originalValue v N 1 66)) - (Recon.RationalCircuit.eval ![v,N,Z] (originalInput 162)) = 0
  convert hh using 1 <;> ring
#print axioms upper_literal0
theorem term_binding1_0 (v N Z : K) (h : UpperRegular v N Z) (hv : v ≠ 0) : (Recon.PolynomialCircuit.eval ![v,N,Z] numerator1_0)/(Recon.PolynomialCircuit.eval ![v,N,Z] denominator1_0) = Holonomic.PhysicalSecondPrimitiveTopCoefficients811.Data.targetValue1 v N Z := by
  simp only [numerator1_0,denominator1_0,Holonomic.PhysicalSecondPrimitiveTopCoefficients811.Data.targetValue1,Holonomic.PhysicalSecondPrimitiveTopCoefficients811.Data.poly50part0,Holonomic.PhysicalSecondPrimitiveTopCoefficients811.Data.poly50part1,Holonomic.PhysicalSecondPrimitiveTopCoefficients811.Data.poly50,Holonomic.PhysicalSecondPrimitiveTopCoefficients811.Data.poly51part0,Holonomic.PhysicalSecondPrimitiveTopCoefficients811.Data.poly51,Recon.PolynomialCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,div_eq_mul_inv]
  apply congrArg₂ (fun x y : K => x*y)
  · ring
  · apply congrArg (fun x : K => x⁻¹)
    ring
#print axioms term_binding1_0
theorem leafN1_1 (v N Z : K) : (Recon.PolynomialCircuit.eval ![v,N,Z] numerator1_1) = (Recon.PolynomialCircuit.eval ![v,N,Z] faceN)*(Recon.PolynomialCircuit.eval ![v,N,Z] mixedN) := by
  simp only [numerator1_1,faceN,constantN,mixedN,childN,Recon.PolynomialCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two] <;> ring
theorem leafD1_1 (v N Z : K) : (Recon.PolynomialCircuit.eval ![v,N,Z] denominator1_1) = (Recon.PolynomialCircuit.eval ![v,N,Z] faceD)*(Recon.PolynomialCircuit.eval ![v,N,Z] mixedD) := by
  simp only [denominator1_1,faceD,constantD,mixedD,childD,Recon.PolynomialCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two] <;> ring
theorem term_binding1_1 (v N Z : K) (h : UpperRegular v N Z) (hv : v ≠ 0) : (Recon.PolynomialCircuit.eval ![v,N,Z] numerator1_1)/(Recon.PolynomialCircuit.eval ![v,N,Z] denominator1_1) = Holonomic.PhysicalSecondCreatedRational811.rationalFaceCoefficient v N Z*(mixedCoefficient v N) := by
  rw [leafN1_1,leafD1_1,mul_div_mul_comm,face_binding v N Z hv]
  congr 1
  exact mixed_binding v N Z
#print axioms term_binding1_1
def recipeNumerator1_2 : Recon.PolynomialCircuit.Expr 3 := (.add (.add (.int 0) (.int (1))) (.mul (.int (-1)) (.pow (.var 0) 2)))
def recipeDenominator1_2 : Recon.PolynomialCircuit.Expr 3 := (.add (.add (.add (.int 0) (.mul (.mul (.int (1)) (.pow (.var 0) 4)) (.pow (.var 1) 2))) (.mul (.mul (.int (-1)) (.pow (.var 0) 6)) (.pow (.var 1) 2))) (.mul (.mul (.int (1)) (.pow (.var 0) 8)) (.pow (.var 1) 4)))
theorem leafN1_2 (v N Z : K) : (Recon.PolynomialCircuit.eval ![v,N,Z] numerator1_2) = (Recon.PolynomialCircuit.eval ![v,N,Z] faceN)*(Recon.PolynomialCircuit.eval ![v,N,Z] (.mul (.int (-1)) (.mul constantN recipeNumerator1_2))) := by
  simp only [numerator1_2,faceN,constantN,mixedN,childN,recipeNumerator1_2,Recon.PolynomialCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two] <;> ring
theorem leafD1_2 (v N Z : K) : (Recon.PolynomialCircuit.eval ![v,N,Z] denominator1_2) = (Recon.PolynomialCircuit.eval ![v,N,Z] faceD)*(Recon.PolynomialCircuit.eval ![v,N,Z] (.mul constantD recipeDenominator1_2)) := by
  simp only [denominator1_2,faceD,constantD,mixedD,childD,recipeDenominator1_2,Recon.PolynomialCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two] <;> ring
theorem term_binding1_2 (v N Z : K) (h : UpperRegular v N Z) (hv : v ≠ 0) : (Recon.PolynomialCircuit.eval ![v,N,Z] numerator1_2)/(Recon.PolynomialCircuit.eval ![v,N,Z] denominator1_2) = Holonomic.PhysicalSecondCreatedRational811.rationalFaceCoefficient v N Z*(-(constantCoefficient v N)*originalValue v N 1 66) := by
  rw [leafN1_2,leafD1_2,mul_div_mul_comm,face_binding v N Z hv]
  congr 1
  have eR : originalValue v N 1 66 = Recon.PolynomialCircuit.eval ![v,N,1] originalNumerator66 / Recon.PolynomialCircuit.eval ![v,N,1] originalDenominator66 := by rfl
  have eN : (Recon.PolynomialCircuit.eval ![v,N,Z] recipeNumerator1_2) = Recon.PolynomialCircuit.eval ![v,N,1] originalNumerator66 := by
    simp only [recipeNumerator1_2,originalNumerator66,Recon.PolynomialCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two] <;> ring
  have eD : (Recon.PolynomialCircuit.eval ![v,N,Z] recipeDenominator1_2) = Recon.PolynomialCircuit.eval ![v,N,1] originalDenominator66 := by
    simp only [recipeDenominator1_2,originalDenominator66,Recon.PolynomialCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two] <;> ring
  simp only [Recon.PolynomialCircuit.eval,Int.cast_neg,Int.cast_one,neg_one_mul]
  rw [neg_div,mul_div_mul_comm,constant_binding v N Z,eN,eD,eR]
  ring
#print axioms term_binding1_2
theorem term_binding1_3 (v N Z : K) (h : UpperRegular v N Z) (hv : v ≠ 0) : (Recon.PolynomialCircuit.eval ![v,N,Z] numerator1_3)/(Recon.PolynomialCircuit.eval ![v,N,Z] denominator1_3) = -(Recon.RationalCircuit.eval ![v,N,Z] (originalInput 163)) := by
  change (Recon.PolynomialCircuit.eval ![v,N,Z] numerator1_3)/(Recon.PolynomialCircuit.eval ![v,N,Z] denominator1_3) = -(Recon.RationalCircuit.eval ![v,N,Z] K811PhysicalOffset1Literals.fraction28)
  have hN : (Recon.PolynomialCircuit.eval ![v,N,Z] numerator1_3) = -(Recon.RationalCircuit.eval ![v,N,Z] K811PhysicalOffset1Literals.numerator28) := by
    simp only [numerator1_3,K811PhysicalOffset1Literals.numerator28,Recon.RationalCircuit.eval,Recon.PolynomialCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two] <;> ring
  have hD : (Recon.PolynomialCircuit.eval ![v,N,Z] denominator1_3) = Recon.RationalCircuit.eval ![v,N,Z] K811PhysicalOffset1Literals.denominator28 := by
    simp only [denominator1_3,K811PhysicalOffset1Literals.denominator28,Recon.RationalCircuit.eval,Recon.PolynomialCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two] <;> ring
  rw [hN,hD]
  simp only [K811PhysicalOffset1Literals.fraction28,Recon.RationalCircuit.eval,div_eq_mul_inv,neg_mul]
#print axioms term_binding1_3
theorem upper_literal1 (v N Z : K) (h : UpperRegular v N Z) (hv : v ≠ 0) : upperModel v N Z 1 = Recon.RationalCircuit.eval ![v,N,Z] (originalInput 163) := by
  have hh := fraction_sum_zero1 v N Z h
  rw [term_binding1_0 v N Z h hv,term_binding1_1 v N Z h hv,term_binding1_2 v N Z h hv,term_binding1_3 v N Z h hv] at hh
  apply sub_eq_zero.mp
  change (Holonomic.PhysicalSecondPrimitiveTopCoefficients811.Data.targetValue1 v N Z + Holonomic.PhysicalSecondCreatedRational811.rationalFaceCoefficient v N Z*(mixedCoefficient v N-constantCoefficient v N*originalValue v N 1 66)) - (Recon.RationalCircuit.eval ![v,N,Z] (originalInput 163)) = 0
  convert hh using 1 <;> ring
#print axioms upper_literal1
theorem term_binding2_0 (v N Z : K) (h : UpperRegular v N Z) (hv : v ≠ 0) : (Recon.PolynomialCircuit.eval ![v,N,Z] numerator2_0)/(Recon.PolynomialCircuit.eval ![v,N,Z] denominator2_0) = Holonomic.PhysicalSecondPrimitiveTopCoefficients811.Data.targetValue2 v N Z := by
  simp only [numerator2_0,denominator2_0,Holonomic.PhysicalSecondPrimitiveTopCoefficients811.Data.targetValue2,Holonomic.PhysicalSecondPrimitiveTopCoefficients811.Data.poly52part0,Holonomic.PhysicalSecondPrimitiveTopCoefficients811.Data.poly52,Holonomic.PhysicalSecondPrimitiveTopCoefficients811.Data.poly106,Recon.PolynomialCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,div_eq_mul_inv]
  apply congrArg₂ (fun x y : K => x*y)
  · ring
  · apply congrArg (fun x : K => x⁻¹)
    ring
#print axioms term_binding2_0
theorem upper_literal2 (v N Z : K) (h : UpperRegular v N Z) (hv : v ≠ 0) : upperModel v N Z 2 = Recon.RationalCircuit.eval ![v,N,Z] (originalInput 164) := by
  have hh := fraction_sum_zero2 v N Z h
  rw [term_binding2_0 v N Z h hv] at hh
  have hi : originalInput 164 = .int 0 := rfl
  rw [hi]
  simp only [Recon.RationalCircuit.eval,Int.cast_zero]
  apply sub_eq_zero.mp
  change (Holonomic.PhysicalSecondPrimitiveTopCoefficients811.Data.targetValue2 v N Z + Holonomic.PhysicalSecondCreatedRational811.rationalFaceCoefficient v N Z*(0)) - (0) = 0
  convert hh using 1 <;> ring
#print axioms upper_literal2
theorem term_binding3_0 (v N Z : K) (h : UpperRegular v N Z) (hv : v ≠ 0) : (Recon.PolynomialCircuit.eval ![v,N,Z] numerator3_0)/(Recon.PolynomialCircuit.eval ![v,N,Z] denominator3_0) = Holonomic.PhysicalSecondPrimitiveTopCoefficients811.Data.targetValue3 v N Z := by
  simp only [numerator3_0,denominator3_0,Holonomic.PhysicalSecondPrimitiveTopCoefficients811.Data.targetValue3,Holonomic.PhysicalSecondPrimitiveTopCoefficients811.Data.poly52part0,Holonomic.PhysicalSecondPrimitiveTopCoefficients811.Data.poly52,Holonomic.PhysicalSecondPrimitiveTopCoefficients811.Data.poly106,Recon.PolynomialCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,div_eq_mul_inv]
  apply congrArg₂ (fun x y : K => x*y)
  · ring
  · apply congrArg (fun x : K => x⁻¹)
    ring
#print axioms term_binding3_0
theorem upper_literal3 (v N Z : K) (h : UpperRegular v N Z) (hv : v ≠ 0) : upperModel v N Z 3 = Recon.RationalCircuit.eval ![v,N,Z] (originalInput 165) := by
  have hh := fraction_sum_zero3 v N Z h
  rw [term_binding3_0 v N Z h hv] at hh
  have hi : originalInput 165 = .int 0 := rfl
  rw [hi]
  simp only [Recon.RationalCircuit.eval,Int.cast_zero]
  apply sub_eq_zero.mp
  change (Holonomic.PhysicalSecondPrimitiveTopCoefficients811.Data.targetValue3 v N Z + Holonomic.PhysicalSecondCreatedRational811.rationalFaceCoefficient v N Z*(0)) - (0) = 0
  convert hh using 1 <;> ring
#print axioms upper_literal3
theorem term_binding4_0 (v N Z : K) (h : UpperRegular v N Z) (hv : v ≠ 0) : (Recon.PolynomialCircuit.eval ![v,N,Z] numerator4_0)/(Recon.PolynomialCircuit.eval ![v,N,Z] denominator4_0) = Holonomic.PhysicalSecondPrimitiveTopCoefficients811.Data.targetValue4 v N Z := by
  simp only [numerator4_0,denominator4_0,Holonomic.PhysicalSecondPrimitiveTopCoefficients811.Data.targetValue4,Holonomic.PhysicalSecondPrimitiveTopCoefficients811.Data.poly50part0,Holonomic.PhysicalSecondPrimitiveTopCoefficients811.Data.poly50part1,Holonomic.PhysicalSecondPrimitiveTopCoefficients811.Data.poly50,Holonomic.PhysicalSecondPrimitiveTopCoefficients811.Data.poly51part0,Holonomic.PhysicalSecondPrimitiveTopCoefficients811.Data.poly51,Recon.PolynomialCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,div_eq_mul_inv]
  apply congrArg₂ (fun x y : K => x*y)
  · ring
  · apply congrArg (fun x : K => x⁻¹)
    ring
#print axioms term_binding4_0
theorem leafN4_1 (v N Z : K) : (Recon.PolynomialCircuit.eval ![v,N,Z] numerator4_1) = (Recon.PolynomialCircuit.eval ![v,N,Z] faceN)*(Recon.PolynomialCircuit.eval ![v,N,Z] mixedN) := by
  simp only [numerator4_1,faceN,constantN,mixedN,childN,Recon.PolynomialCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two] <;> ring
theorem leafD4_1 (v N Z : K) : (Recon.PolynomialCircuit.eval ![v,N,Z] denominator4_1) = (Recon.PolynomialCircuit.eval ![v,N,Z] faceD)*(Recon.PolynomialCircuit.eval ![v,N,Z] mixedD) := by
  simp only [denominator4_1,faceD,constantD,mixedD,childD,Recon.PolynomialCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two] <;> ring
theorem term_binding4_1 (v N Z : K) (h : UpperRegular v N Z) (hv : v ≠ 0) : (Recon.PolynomialCircuit.eval ![v,N,Z] numerator4_1)/(Recon.PolynomialCircuit.eval ![v,N,Z] denominator4_1) = Holonomic.PhysicalSecondCreatedRational811.rationalFaceCoefficient v N Z*(mixedCoefficient v N) := by
  rw [leafN4_1,leafD4_1,mul_div_mul_comm,face_binding v N Z hv]
  congr 1
  exact mixed_binding v N Z
#print axioms term_binding4_1
def recipeNumerator4_2 : Recon.PolynomialCircuit.Expr 3 := (.add (.add (.int 0) (.int (1))) (.mul (.int (-1)) (.pow (.var 0) 2)))
def recipeDenominator4_2 : Recon.PolynomialCircuit.Expr 3 := (.add (.add (.add (.int 0) (.mul (.mul (.int (1)) (.pow (.var 0) 4)) (.pow (.var 1) 2))) (.mul (.mul (.int (-1)) (.pow (.var 0) 6)) (.pow (.var 1) 2))) (.mul (.mul (.int (1)) (.pow (.var 0) 8)) (.pow (.var 1) 4)))
theorem leafN4_2 (v N Z : K) : (Recon.PolynomialCircuit.eval ![v,N,Z] numerator4_2) = (Recon.PolynomialCircuit.eval ![v,N,Z] faceN)*(Recon.PolynomialCircuit.eval ![v,N,Z] (.mul (.int (-1)) (.mul constantN recipeNumerator4_2))) := by
  simp only [numerator4_2,faceN,constantN,mixedN,childN,recipeNumerator4_2,Recon.PolynomialCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two] <;> ring
theorem leafD4_2 (v N Z : K) : (Recon.PolynomialCircuit.eval ![v,N,Z] denominator4_2) = (Recon.PolynomialCircuit.eval ![v,N,Z] faceD)*(Recon.PolynomialCircuit.eval ![v,N,Z] (.mul constantD recipeDenominator4_2)) := by
  simp only [denominator4_2,faceD,constantD,mixedD,childD,recipeDenominator4_2,Recon.PolynomialCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two] <;> ring
theorem term_binding4_2 (v N Z : K) (h : UpperRegular v N Z) (hv : v ≠ 0) : (Recon.PolynomialCircuit.eval ![v,N,Z] numerator4_2)/(Recon.PolynomialCircuit.eval ![v,N,Z] denominator4_2) = Holonomic.PhysicalSecondCreatedRational811.rationalFaceCoefficient v N Z*(-(constantCoefficient v N)*originalValue v N 1 66) := by
  rw [leafN4_2,leafD4_2,mul_div_mul_comm,face_binding v N Z hv]
  congr 1
  have eR : originalValue v N 1 66 = Recon.PolynomialCircuit.eval ![v,N,1] originalNumerator66 / Recon.PolynomialCircuit.eval ![v,N,1] originalDenominator66 := by rfl
  have eN : (Recon.PolynomialCircuit.eval ![v,N,Z] recipeNumerator4_2) = Recon.PolynomialCircuit.eval ![v,N,1] originalNumerator66 := by
    simp only [recipeNumerator4_2,originalNumerator66,Recon.PolynomialCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two] <;> ring
  have eD : (Recon.PolynomialCircuit.eval ![v,N,Z] recipeDenominator4_2) = Recon.PolynomialCircuit.eval ![v,N,1] originalDenominator66 := by
    simp only [recipeDenominator4_2,originalDenominator66,Recon.PolynomialCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two] <;> ring
  simp only [Recon.PolynomialCircuit.eval,Int.cast_neg,Int.cast_one,neg_one_mul]
  rw [neg_div,mul_div_mul_comm,constant_binding v N Z,eN,eD,eR]
  ring
#print axioms term_binding4_2
theorem term_binding4_3 (v N Z : K) (h : UpperRegular v N Z) (hv : v ≠ 0) : (Recon.PolynomialCircuit.eval ![v,N,Z] numerator4_3)/(Recon.PolynomialCircuit.eval ![v,N,Z] denominator4_3) = -(Recon.RationalCircuit.eval ![v,N,Z] (originalInput 166)) := by
  change (Recon.PolynomialCircuit.eval ![v,N,Z] numerator4_3)/(Recon.PolynomialCircuit.eval ![v,N,Z] denominator4_3) = -(Recon.RationalCircuit.eval ![v,N,Z] K811PhysicalOffset1Literals.fraction28)
  have hN : (Recon.PolynomialCircuit.eval ![v,N,Z] numerator4_3) = -(Recon.RationalCircuit.eval ![v,N,Z] K811PhysicalOffset1Literals.numerator28) := by
    simp only [numerator4_3,K811PhysicalOffset1Literals.numerator28,Recon.RationalCircuit.eval,Recon.PolynomialCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two] <;> ring
  have hD : (Recon.PolynomialCircuit.eval ![v,N,Z] denominator4_3) = Recon.RationalCircuit.eval ![v,N,Z] K811PhysicalOffset1Literals.denominator28 := by
    simp only [denominator4_3,K811PhysicalOffset1Literals.denominator28,Recon.RationalCircuit.eval,Recon.PolynomialCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two] <;> ring
  rw [hN,hD]
  simp only [K811PhysicalOffset1Literals.fraction28,Recon.RationalCircuit.eval,div_eq_mul_inv,neg_mul]
#print axioms term_binding4_3
theorem upper_literal4 (v N Z : K) (h : UpperRegular v N Z) (hv : v ≠ 0) : upperModel v N Z 4 = Recon.RationalCircuit.eval ![v,N,Z] (originalInput 166) := by
  have hh := fraction_sum_zero4 v N Z h
  rw [term_binding4_0 v N Z h hv,term_binding4_1 v N Z h hv,term_binding4_2 v N Z h hv,term_binding4_3 v N Z h hv] at hh
  apply sub_eq_zero.mp
  change (Holonomic.PhysicalSecondPrimitiveTopCoefficients811.Data.targetValue4 v N Z + Holonomic.PhysicalSecondCreatedRational811.rationalFaceCoefficient v N Z*(mixedCoefficient v N-constantCoefficient v N*originalValue v N 1 66)) - (Recon.RationalCircuit.eval ![v,N,Z] (originalInput 166)) = 0
  convert hh using 1 <;> ring
#print axioms upper_literal4
theorem term_binding5_0 (v N Z : K) (h : UpperRegular v N Z) (hv : v ≠ 0) : (Recon.PolynomialCircuit.eval ![v,N,Z] numerator5_0)/(Recon.PolynomialCircuit.eval ![v,N,Z] denominator5_0) = Holonomic.PhysicalSecondPrimitiveTopCoefficients811.Data.targetValue5 v N Z := by
  simp only [numerator5_0,denominator5_0,Holonomic.PhysicalSecondPrimitiveTopCoefficients811.Data.targetValue5,Holonomic.PhysicalSecondPrimitiveTopCoefficients811.Data.poly71part0,Holonomic.PhysicalSecondPrimitiveTopCoefficients811.Data.poly71part1,Holonomic.PhysicalSecondPrimitiveTopCoefficients811.Data.poly71,Holonomic.PhysicalSecondPrimitiveTopCoefficients811.Data.poly72part0,Holonomic.PhysicalSecondPrimitiveTopCoefficients811.Data.poly72,Recon.PolynomialCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,div_eq_mul_inv]
  apply congrArg₂ (fun x y : K => x*y)
  · ring
  · apply congrArg (fun x : K => x⁻¹)
    ring
#print axioms term_binding5_0
theorem leafN5_1 (v N Z : K) : (Recon.PolynomialCircuit.eval ![v,N,Z] numerator5_1) = (Recon.PolynomialCircuit.eval ![v,N,Z] faceN)*(Recon.PolynomialCircuit.eval ![v,N,Z] mixedN) := by
  simp only [numerator5_1,faceN,constantN,mixedN,childN,Recon.PolynomialCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two] <;> ring
theorem leafD5_1 (v N Z : K) : (Recon.PolynomialCircuit.eval ![v,N,Z] denominator5_1) = (Recon.PolynomialCircuit.eval ![v,N,Z] faceD)*(Recon.PolynomialCircuit.eval ![v,N,Z] mixedD) := by
  simp only [denominator5_1,faceD,constantD,mixedD,childD,Recon.PolynomialCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two] <;> ring
theorem term_binding5_1 (v N Z : K) (h : UpperRegular v N Z) (hv : v ≠ 0) : (Recon.PolynomialCircuit.eval ![v,N,Z] numerator5_1)/(Recon.PolynomialCircuit.eval ![v,N,Z] denominator5_1) = Holonomic.PhysicalSecondCreatedRational811.rationalFaceCoefficient v N Z*(mixedCoefficient v N) := by
  rw [leafN5_1,leafD5_1,mul_div_mul_comm,face_binding v N Z hv]
  congr 1
  exact mixed_binding v N Z
#print axioms term_binding5_1
def recipeNumerator5_2 : Recon.PolynomialCircuit.Expr 3 := (.add (.add (.int 0) (.int (1))) (.mul (.int (-1)) (.pow (.var 0) 2)))
def recipeDenominator5_2 : Recon.PolynomialCircuit.Expr 3 := (.add (.add (.add (.int 0) (.mul (.mul (.int (1)) (.pow (.var 0) 4)) (.pow (.var 1) 2))) (.mul (.mul (.int (-1)) (.pow (.var 0) 6)) (.pow (.var 1) 2))) (.mul (.mul (.int (1)) (.pow (.var 0) 8)) (.pow (.var 1) 4)))
theorem leafN5_2 (v N Z : K) : (Recon.PolynomialCircuit.eval ![v,N,Z] numerator5_2) = (Recon.PolynomialCircuit.eval ![v,N,Z] faceN)*(Recon.PolynomialCircuit.eval ![v,N,Z] (.mul (.int (-1)) (.mul constantN recipeNumerator5_2))) := by
  simp only [numerator5_2,faceN,constantN,mixedN,childN,recipeNumerator5_2,Recon.PolynomialCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two] <;> ring
theorem leafD5_2 (v N Z : K) : (Recon.PolynomialCircuit.eval ![v,N,Z] denominator5_2) = (Recon.PolynomialCircuit.eval ![v,N,Z] faceD)*(Recon.PolynomialCircuit.eval ![v,N,Z] (.mul constantD recipeDenominator5_2)) := by
  simp only [denominator5_2,faceD,constantD,mixedD,childD,recipeDenominator5_2,Recon.PolynomialCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two] <;> ring
theorem term_binding5_2 (v N Z : K) (h : UpperRegular v N Z) (hv : v ≠ 0) : (Recon.PolynomialCircuit.eval ![v,N,Z] numerator5_2)/(Recon.PolynomialCircuit.eval ![v,N,Z] denominator5_2) = Holonomic.PhysicalSecondCreatedRational811.rationalFaceCoefficient v N Z*(-(constantCoefficient v N)*originalValue v N 1 66) := by
  rw [leafN5_2,leafD5_2,mul_div_mul_comm,face_binding v N Z hv]
  congr 1
  have eR : originalValue v N 1 66 = Recon.PolynomialCircuit.eval ![v,N,1] originalNumerator66 / Recon.PolynomialCircuit.eval ![v,N,1] originalDenominator66 := by rfl
  have eN : (Recon.PolynomialCircuit.eval ![v,N,Z] recipeNumerator5_2) = Recon.PolynomialCircuit.eval ![v,N,1] originalNumerator66 := by
    simp only [recipeNumerator5_2,originalNumerator66,Recon.PolynomialCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two] <;> ring
  have eD : (Recon.PolynomialCircuit.eval ![v,N,Z] recipeDenominator5_2) = Recon.PolynomialCircuit.eval ![v,N,1] originalDenominator66 := by
    simp only [recipeDenominator5_2,originalDenominator66,Recon.PolynomialCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two] <;> ring
  simp only [Recon.PolynomialCircuit.eval,Int.cast_neg,Int.cast_one,neg_one_mul]
  rw [neg_div,mul_div_mul_comm,constant_binding v N Z,eN,eD,eR]
  ring
#print axioms term_binding5_2
theorem term_binding5_3 (v N Z : K) (h : UpperRegular v N Z) (hv : v ≠ 0) : (Recon.PolynomialCircuit.eval ![v,N,Z] numerator5_3)/(Recon.PolynomialCircuit.eval ![v,N,Z] denominator5_3) = -(Recon.RationalCircuit.eval ![v,N,Z] (originalInput 167)) := by
  change (Recon.PolynomialCircuit.eval ![v,N,Z] numerator5_3)/(Recon.PolynomialCircuit.eval ![v,N,Z] denominator5_3) = -(Recon.RationalCircuit.eval ![v,N,Z] K811PhysicalOffset1Literals.fraction28)
  have hN : (Recon.PolynomialCircuit.eval ![v,N,Z] numerator5_3) = -(Recon.RationalCircuit.eval ![v,N,Z] K811PhysicalOffset1Literals.numerator28) := by
    simp only [numerator5_3,K811PhysicalOffset1Literals.numerator28,Recon.RationalCircuit.eval,Recon.PolynomialCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two] <;> ring
  have hD : (Recon.PolynomialCircuit.eval ![v,N,Z] denominator5_3) = Recon.RationalCircuit.eval ![v,N,Z] K811PhysicalOffset1Literals.denominator28 := by
    simp only [denominator5_3,K811PhysicalOffset1Literals.denominator28,Recon.RationalCircuit.eval,Recon.PolynomialCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two] <;> ring
  rw [hN,hD]
  simp only [K811PhysicalOffset1Literals.fraction28,Recon.RationalCircuit.eval,div_eq_mul_inv,neg_mul]
#print axioms term_binding5_3
theorem upper_literal5 (v N Z : K) (h : UpperRegular v N Z) (hv : v ≠ 0) : upperModel v N Z 5 = Recon.RationalCircuit.eval ![v,N,Z] (originalInput 167) := by
  have hh := fraction_sum_zero5 v N Z h
  rw [term_binding5_0 v N Z h hv,term_binding5_1 v N Z h hv,term_binding5_2 v N Z h hv,term_binding5_3 v N Z h hv] at hh
  apply sub_eq_zero.mp
  change (Holonomic.PhysicalSecondPrimitiveTopCoefficients811.Data.targetValue5 v N Z + Holonomic.PhysicalSecondCreatedRational811.rationalFaceCoefficient v N Z*(mixedCoefficient v N-constantCoefficient v N*originalValue v N 1 66)) - (Recon.RationalCircuit.eval ![v,N,Z] (originalInput 167)) = 0
  convert hh using 1 <;> ring
#print axioms upper_literal5
theorem term_binding6_0 (v N Z : K) (h : UpperRegular v N Z) (hv : v ≠ 0) : (Recon.PolynomialCircuit.eval ![v,N,Z] numerator6_0)/(Recon.PolynomialCircuit.eval ![v,N,Z] denominator6_0) = Holonomic.PhysicalSecondPrimitiveTopCoefficients811.Data.targetValue6 v N Z := by
  simp only [numerator6_0,denominator6_0,Holonomic.PhysicalSecondPrimitiveTopCoefficients811.Data.targetValue6,Holonomic.PhysicalSecondPrimitiveTopCoefficients811.Data.poly445part0,Holonomic.PhysicalSecondPrimitiveTopCoefficients811.Data.poly445,Holonomic.PhysicalSecondPrimitiveTopCoefficients811.Data.poly446part0,Holonomic.PhysicalSecondPrimitiveTopCoefficients811.Data.poly446part1,Holonomic.PhysicalSecondPrimitiveTopCoefficients811.Data.poly446,Recon.PolynomialCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,div_eq_mul_inv]
  apply congrArg₂ (fun x y : K => x*y)
  · ring
  · apply congrArg (fun x : K => x⁻¹)
    ring
#print axioms term_binding6_0
def recipeNumerator6_1 : Recon.PolynomialCircuit.Expr 3 := (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.int 0) (.int (-1))) (.mul (.int (1)) (.pow (.var 1) 2))) (.mul (.int (1)) (.pow (.var 0) 2))) (.mul (.mul (.int (-1)) (.pow (.var 0) 2)) (.pow (.var 1) 2))) (.mul (.mul (.int (-1)) (.pow (.var 0) 6)) (.pow (.var 1) 2))) (.mul (.mul (.int (2)) (.pow (.var 0) 6)) (.pow (.var 1) 4))) (.mul (.mul (.int (-1)) (.pow (.var 0) 6)) (.pow (.var 1) 6))) (.mul (.mul (.int (1)) (.pow (.var 0) 8)) (.pow (.var 1) 4))) (.mul (.mul (.int (-1)) (.pow (.var 0) 8)) (.pow (.var 1) 6))) (.mul (.mul (.int (-1)) (.pow (.var 0) 10)) (.pow (.var 1) 6))) (.mul (.mul (.int (1)) (.pow (.var 0) 10)) (.pow (.var 1) 8)))
def recipeDenominator6_1 : Recon.PolynomialCircuit.Expr 3 := (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.int 0) (.mul (.int (1)) (.pow (.var 0) 2))) (.mul (.mul (.int (-1)) (.pow (.var 0) 2)) (.pow (.var 1) 2))) (.mul (.int (-1)) (.pow (.var 0) 4))) (.mul (.mul (.int (2)) (.pow (.var 0) 6)) (.pow (.var 1) 2))) (.mul (.mul (.int (-3)) (.pow (.var 0) 8)) (.pow (.var 1) 4))) (.mul (.mul (.int (1)) (.pow (.var 0) 8)) (.pow (.var 1) 6))) (.mul (.mul (.int (1)) (.pow (.var 0) 10)) (.pow (.var 1) 4))) (.mul (.mul (.int (1)) (.pow (.var 0) 10)) (.pow (.var 1) 6))) (.mul (.mul (.int (-2)) (.pow (.var 0) 12)) (.pow (.var 1) 6))) (.mul (.mul (.int (2)) (.pow (.var 0) 14)) (.pow (.var 1) 8))) (.mul (.mul (.int (-1)) (.pow (.var 0) 16)) (.pow (.var 1) 10)))
theorem leafN6_1 (v N Z : K) : (Recon.PolynomialCircuit.eval ![v,N,Z] numerator6_1) = (Recon.PolynomialCircuit.eval ![v,N,Z] faceN)*(Recon.PolynomialCircuit.eval ![v,N,Z] (.mul (.int (-1)) (.mul constantN recipeNumerator6_1))) := by
  simp only [numerator6_1,faceN,constantN,mixedN,childN,recipeNumerator6_1,Recon.PolynomialCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two] <;> ring
theorem leafD6_1 (v N Z : K) : (Recon.PolynomialCircuit.eval ![v,N,Z] denominator6_1) = (Recon.PolynomialCircuit.eval ![v,N,Z] faceD)*(Recon.PolynomialCircuit.eval ![v,N,Z] (.mul constantD recipeDenominator6_1)) := by
  simp only [denominator6_1,faceD,constantD,mixedD,childD,recipeDenominator6_1,Recon.PolynomialCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two] <;> ring
theorem term_binding6_1 (v N Z : K) (h : UpperRegular v N Z) (hv : v ≠ 0) : (Recon.PolynomialCircuit.eval ![v,N,Z] numerator6_1)/(Recon.PolynomialCircuit.eval ![v,N,Z] denominator6_1) = Holonomic.PhysicalSecondCreatedRational811.rationalFaceCoefficient v N Z*(-(constantCoefficient v N)*originalValue v N 1 67) := by
  rw [leafN6_1,leafD6_1,mul_div_mul_comm,face_binding v N Z hv]
  congr 1
  have eR : originalValue v N 1 67 = Recon.PolynomialCircuit.eval ![v,N,1] originalNumerator67 / Recon.PolynomialCircuit.eval ![v,N,1] originalDenominator67 := by rfl
  have eN : (Recon.PolynomialCircuit.eval ![v,N,Z] recipeNumerator6_1) = Recon.PolynomialCircuit.eval ![v,N,1] originalNumerator67 := by
    simp only [recipeNumerator6_1,originalNumerator67,Recon.PolynomialCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two] <;> ring
  have eD : (Recon.PolynomialCircuit.eval ![v,N,Z] recipeDenominator6_1) = Recon.PolynomialCircuit.eval ![v,N,1] originalDenominator67 := by
    simp only [recipeDenominator6_1,originalDenominator67,Recon.PolynomialCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two] <;> ring
  simp only [Recon.PolynomialCircuit.eval,Int.cast_neg,Int.cast_one,neg_one_mul]
  rw [neg_div,mul_div_mul_comm,constant_binding v N Z,eN,eD,eR]
  ring
#print axioms term_binding6_1
def recipeNumerator6_2 : Recon.PolynomialCircuit.Expr 3 := (.add (.add (.add (.add (.int 0) (.int (-1))) (.mul (.int (1)) (.pow (.var 1) 2))) (.mul (.mul (.int (1)) (.pow (.var 0) 4)) (.pow (.var 1) 2))) (.mul (.mul (.int (-1)) (.pow (.var 0) 4)) (.pow (.var 1) 4)))
def recipeDenominator6_2 : Recon.PolynomialCircuit.Expr 3 := (.add (.add (.add (.add (.int 0) (.mul (.int (-1)) (.pow (.var 0) 2))) (.mul (.mul (.int (1)) (.pow (.var 0) 2)) (.pow (.var 1) 2))) (.mul (.mul (.int (1)) (.pow (.var 0) 4)) (.pow (.var 1) 2))) (.mul (.mul (.int (-1)) (.pow (.var 0) 6)) (.pow (.var 1) 4)))
theorem leafN6_2 (v N Z : K) : (Recon.PolynomialCircuit.eval ![v,N,Z] numerator6_2) = (Recon.PolynomialCircuit.eval ![v,N,Z] faceN)*(Recon.PolynomialCircuit.eval ![v,N,Z] (.mul (.int (-1)) (.mul constantN recipeNumerator6_2))) := by
  simp only [numerator6_2,faceN,constantN,mixedN,childN,recipeNumerator6_2,Recon.PolynomialCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two] <;> ring
theorem leafD6_2 (v N Z : K) : (Recon.PolynomialCircuit.eval ![v,N,Z] denominator6_2) = (Recon.PolynomialCircuit.eval ![v,N,Z] faceD)*(Recon.PolynomialCircuit.eval ![v,N,Z] (.mul constantD recipeDenominator6_2)) := by
  simp only [denominator6_2,faceD,constantD,mixedD,childD,recipeDenominator6_2,Recon.PolynomialCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two] <;> ring
theorem term_binding6_2 (v N Z : K) (h : UpperRegular v N Z) (hv : v ≠ 0) : (Recon.PolynomialCircuit.eval ![v,N,Z] numerator6_2)/(Recon.PolynomialCircuit.eval ![v,N,Z] denominator6_2) = Holonomic.PhysicalSecondCreatedRational811.rationalFaceCoefficient v N Z*(-(constantCoefficient v N)*originalValue v N 1 69) := by
  rw [leafN6_2,leafD6_2,mul_div_mul_comm,face_binding v N Z hv]
  congr 1
  have eR : originalValue v N 1 69 = Recon.PolynomialCircuit.eval ![v,N,1] originalNumerator69 / Recon.PolynomialCircuit.eval ![v,N,1] originalDenominator69 := by rfl
  have eN : (Recon.PolynomialCircuit.eval ![v,N,Z] recipeNumerator6_2) = Recon.PolynomialCircuit.eval ![v,N,1] originalNumerator69 := by
    simp only [recipeNumerator6_2,originalNumerator69,Recon.PolynomialCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two] <;> ring
  have eD : (Recon.PolynomialCircuit.eval ![v,N,Z] recipeDenominator6_2) = Recon.PolynomialCircuit.eval ![v,N,1] originalDenominator69 := by
    simp only [recipeDenominator6_2,originalDenominator69,Recon.PolynomialCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two] <;> ring
  simp only [Recon.PolynomialCircuit.eval,Int.cast_neg,Int.cast_one,neg_one_mul]
  rw [neg_div,mul_div_mul_comm,constant_binding v N Z,eN,eD,eR]
  ring
#print axioms term_binding6_2
theorem term_binding6_3 (v N Z : K) (h : UpperRegular v N Z) (hv : v ≠ 0) : (Recon.PolynomialCircuit.eval ![v,N,Z] numerator6_3)/(Recon.PolynomialCircuit.eval ![v,N,Z] denominator6_3) = -(Recon.RationalCircuit.eval ![v,N,Z] (originalInput 168)) := by
  change (Recon.PolynomialCircuit.eval ![v,N,Z] numerator6_3)/(Recon.PolynomialCircuit.eval ![v,N,Z] denominator6_3) = -(Recon.RationalCircuit.eval ![v,N,Z] K811PhysicalOffset1Literals.fraction29)
  have hN : (Recon.PolynomialCircuit.eval ![v,N,Z] numerator6_3) = -(Recon.RationalCircuit.eval ![v,N,Z] K811PhysicalOffset1Literals.numerator29) := by
    simp only [numerator6_3,K811PhysicalOffset1Literals.numerator29,Recon.RationalCircuit.eval,Recon.PolynomialCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two] <;> ring
  have hD : (Recon.PolynomialCircuit.eval ![v,N,Z] denominator6_3) = Recon.RationalCircuit.eval ![v,N,Z] K811PhysicalOffset1Literals.denominator29 := by
    simp only [denominator6_3,K811PhysicalOffset1Literals.denominator29,Recon.RationalCircuit.eval,Recon.PolynomialCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two] <;> ring
  rw [hN,hD]
  simp only [K811PhysicalOffset1Literals.fraction29,Recon.RationalCircuit.eval,div_eq_mul_inv,neg_mul]
#print axioms term_binding6_3
theorem upper_literal6 (v N Z : K) (h : UpperRegular v N Z) (hv : v ≠ 0) : upperModel v N Z 6 = Recon.RationalCircuit.eval ![v,N,Z] (originalInput 168) := by
  have hh := fraction_sum_zero6 v N Z h
  rw [term_binding6_0 v N Z h hv,term_binding6_1 v N Z h hv,term_binding6_2 v N Z h hv,term_binding6_3 v N Z h hv] at hh
  apply sub_eq_zero.mp
  change (Holonomic.PhysicalSecondPrimitiveTopCoefficients811.Data.targetValue6 v N Z + Holonomic.PhysicalSecondCreatedRational811.rationalFaceCoefficient v N Z*(-(constantCoefficient v N)*(originalValue v N 1 67+originalValue v N 1 69))) - (Recon.RationalCircuit.eval ![v,N,Z] (originalInput 168)) = 0
  convert hh using 1 <;> ring
#print axioms upper_literal6
theorem term_binding7_0 (v N Z : K) (h : UpperRegular v N Z) (hv : v ≠ 0) : (Recon.PolynomialCircuit.eval ![v,N,Z] numerator7_0)/(Recon.PolynomialCircuit.eval ![v,N,Z] denominator7_0) = Holonomic.PhysicalSecondPrimitiveTopCoefficients811.Data.targetValue7 v N Z := by
  simp only [numerator7_0,denominator7_0,Holonomic.PhysicalSecondPrimitiveTopCoefficients811.Data.targetValue7,Holonomic.PhysicalSecondPrimitiveTopCoefficients811.Data.poly257part0,Holonomic.PhysicalSecondPrimitiveTopCoefficients811.Data.poly257,Holonomic.PhysicalSecondPrimitiveTopCoefficients811.Data.poly258part0,Holonomic.PhysicalSecondPrimitiveTopCoefficients811.Data.poly258part1,Holonomic.PhysicalSecondPrimitiveTopCoefficients811.Data.poly258,Recon.PolynomialCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,div_eq_mul_inv]
  apply congrArg₂ (fun x y : K => x*y)
  · ring
  · apply congrArg (fun x : K => x⁻¹)
    ring
#print axioms term_binding7_0
def recipeNumerator7_1 : Recon.PolynomialCircuit.Expr 3 := (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.int 0) (.int (-1))) (.mul (.int (1)) (.pow (.var 1) 2))) (.mul (.int (1)) (.pow (.var 0) 2))) (.mul (.mul (.int (-1)) (.pow (.var 0) 2)) (.pow (.var 1) 2))) (.mul (.mul (.int (-1)) (.pow (.var 0) 6)) (.pow (.var 1) 2))) (.mul (.mul (.int (2)) (.pow (.var 0) 6)) (.pow (.var 1) 4))) (.mul (.mul (.int (-1)) (.pow (.var 0) 6)) (.pow (.var 1) 6))) (.mul (.mul (.int (1)) (.pow (.var 0) 8)) (.pow (.var 1) 4))) (.mul (.mul (.int (-1)) (.pow (.var 0) 8)) (.pow (.var 1) 6))) (.mul (.mul (.int (-1)) (.pow (.var 0) 10)) (.pow (.var 1) 6))) (.mul (.mul (.int (1)) (.pow (.var 0) 10)) (.pow (.var 1) 8)))
def recipeDenominator7_1 : Recon.PolynomialCircuit.Expr 3 := (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.int 0) (.mul (.int (1)) (.pow (.var 0) 2))) (.mul (.mul (.int (-1)) (.pow (.var 0) 2)) (.pow (.var 1) 2))) (.mul (.int (-1)) (.pow (.var 0) 4))) (.mul (.mul (.int (2)) (.pow (.var 0) 6)) (.pow (.var 1) 2))) (.mul (.mul (.int (-3)) (.pow (.var 0) 8)) (.pow (.var 1) 4))) (.mul (.mul (.int (1)) (.pow (.var 0) 8)) (.pow (.var 1) 6))) (.mul (.mul (.int (1)) (.pow (.var 0) 10)) (.pow (.var 1) 4))) (.mul (.mul (.int (1)) (.pow (.var 0) 10)) (.pow (.var 1) 6))) (.mul (.mul (.int (-2)) (.pow (.var 0) 12)) (.pow (.var 1) 6))) (.mul (.mul (.int (2)) (.pow (.var 0) 14)) (.pow (.var 1) 8))) (.mul (.mul (.int (-1)) (.pow (.var 0) 16)) (.pow (.var 1) 10)))
theorem leafN7_1 (v N Z : K) : (Recon.PolynomialCircuit.eval ![v,N,Z] numerator7_1) = (Recon.PolynomialCircuit.eval ![v,N,Z] faceN)*(Recon.PolynomialCircuit.eval ![v,N,Z] (.mul (.int (-1)) (.mul constantN recipeNumerator7_1))) := by
  simp only [numerator7_1,faceN,constantN,mixedN,childN,recipeNumerator7_1,Recon.PolynomialCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two] <;> ring
theorem leafD7_1 (v N Z : K) : (Recon.PolynomialCircuit.eval ![v,N,Z] denominator7_1) = (Recon.PolynomialCircuit.eval ![v,N,Z] faceD)*(Recon.PolynomialCircuit.eval ![v,N,Z] (.mul constantD recipeDenominator7_1)) := by
  simp only [denominator7_1,faceD,constantD,mixedD,childD,recipeDenominator7_1,Recon.PolynomialCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two] <;> ring
theorem term_binding7_1 (v N Z : K) (h : UpperRegular v N Z) (hv : v ≠ 0) : (Recon.PolynomialCircuit.eval ![v,N,Z] numerator7_1)/(Recon.PolynomialCircuit.eval ![v,N,Z] denominator7_1) = Holonomic.PhysicalSecondCreatedRational811.rationalFaceCoefficient v N Z*(-(constantCoefficient v N)*originalValue v N 1 67) := by
  rw [leafN7_1,leafD7_1,mul_div_mul_comm,face_binding v N Z hv]
  congr 1
  have eR : originalValue v N 1 67 = Recon.PolynomialCircuit.eval ![v,N,1] originalNumerator67 / Recon.PolynomialCircuit.eval ![v,N,1] originalDenominator67 := by rfl
  have eN : (Recon.PolynomialCircuit.eval ![v,N,Z] recipeNumerator7_1) = Recon.PolynomialCircuit.eval ![v,N,1] originalNumerator67 := by
    simp only [recipeNumerator7_1,originalNumerator67,Recon.PolynomialCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two] <;> ring
  have eD : (Recon.PolynomialCircuit.eval ![v,N,Z] recipeDenominator7_1) = Recon.PolynomialCircuit.eval ![v,N,1] originalDenominator67 := by
    simp only [recipeDenominator7_1,originalDenominator67,Recon.PolynomialCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two] <;> ring
  simp only [Recon.PolynomialCircuit.eval,Int.cast_neg,Int.cast_one,neg_one_mul]
  rw [neg_div,mul_div_mul_comm,constant_binding v N Z,eN,eD,eR]
  ring
#print axioms term_binding7_1
def recipeNumerator7_2 : Recon.PolynomialCircuit.Expr 3 := (.add (.add (.add (.add (.int 0) (.int (-1))) (.mul (.int (1)) (.pow (.var 1) 2))) (.mul (.mul (.int (1)) (.pow (.var 0) 4)) (.pow (.var 1) 2))) (.mul (.mul (.int (-1)) (.pow (.var 0) 4)) (.pow (.var 1) 4)))
def recipeDenominator7_2 : Recon.PolynomialCircuit.Expr 3 := (.add (.add (.add (.add (.int 0) (.mul (.int (-1)) (.pow (.var 0) 2))) (.mul (.mul (.int (1)) (.pow (.var 0) 2)) (.pow (.var 1) 2))) (.mul (.mul (.int (1)) (.pow (.var 0) 4)) (.pow (.var 1) 2))) (.mul (.mul (.int (-1)) (.pow (.var 0) 6)) (.pow (.var 1) 4)))
theorem leafN7_2 (v N Z : K) : (Recon.PolynomialCircuit.eval ![v,N,Z] numerator7_2) = (Recon.PolynomialCircuit.eval ![v,N,Z] faceN)*(Recon.PolynomialCircuit.eval ![v,N,Z] (.mul (.int (-1)) (.mul constantN recipeNumerator7_2))) := by
  simp only [numerator7_2,faceN,constantN,mixedN,childN,recipeNumerator7_2,Recon.PolynomialCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two] <;> ring
theorem leafD7_2 (v N Z : K) : (Recon.PolynomialCircuit.eval ![v,N,Z] denominator7_2) = (Recon.PolynomialCircuit.eval ![v,N,Z] faceD)*(Recon.PolynomialCircuit.eval ![v,N,Z] (.mul constantD recipeDenominator7_2)) := by
  simp only [denominator7_2,faceD,constantD,mixedD,childD,recipeDenominator7_2,Recon.PolynomialCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two] <;> ring
theorem term_binding7_2 (v N Z : K) (h : UpperRegular v N Z) (hv : v ≠ 0) : (Recon.PolynomialCircuit.eval ![v,N,Z] numerator7_2)/(Recon.PolynomialCircuit.eval ![v,N,Z] denominator7_2) = Holonomic.PhysicalSecondCreatedRational811.rationalFaceCoefficient v N Z*(-(constantCoefficient v N)*originalValue v N 1 69) := by
  rw [leafN7_2,leafD7_2,mul_div_mul_comm,face_binding v N Z hv]
  congr 1
  have eR : originalValue v N 1 69 = Recon.PolynomialCircuit.eval ![v,N,1] originalNumerator69 / Recon.PolynomialCircuit.eval ![v,N,1] originalDenominator69 := by rfl
  have eN : (Recon.PolynomialCircuit.eval ![v,N,Z] recipeNumerator7_2) = Recon.PolynomialCircuit.eval ![v,N,1] originalNumerator69 := by
    simp only [recipeNumerator7_2,originalNumerator69,Recon.PolynomialCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two] <;> ring
  have eD : (Recon.PolynomialCircuit.eval ![v,N,Z] recipeDenominator7_2) = Recon.PolynomialCircuit.eval ![v,N,1] originalDenominator69 := by
    simp only [recipeDenominator7_2,originalDenominator69,Recon.PolynomialCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two] <;> ring
  simp only [Recon.PolynomialCircuit.eval,Int.cast_neg,Int.cast_one,neg_one_mul]
  rw [neg_div,mul_div_mul_comm,constant_binding v N Z,eN,eD,eR]
  ring
#print axioms term_binding7_2
theorem term_binding7_3 (v N Z : K) (h : UpperRegular v N Z) (hv : v ≠ 0) : (Recon.PolynomialCircuit.eval ![v,N,Z] numerator7_3)/(Recon.PolynomialCircuit.eval ![v,N,Z] denominator7_3) = -(Recon.RationalCircuit.eval ![v,N,Z] (originalInput 169)) := by
  change (Recon.PolynomialCircuit.eval ![v,N,Z] numerator7_3)/(Recon.PolynomialCircuit.eval ![v,N,Z] denominator7_3) = -(Recon.RationalCircuit.eval ![v,N,Z] K811PhysicalOffset1Literals.fraction29)
  have hN : (Recon.PolynomialCircuit.eval ![v,N,Z] numerator7_3) = -(Recon.RationalCircuit.eval ![v,N,Z] K811PhysicalOffset1Literals.numerator29) := by
    simp only [numerator7_3,K811PhysicalOffset1Literals.numerator29,Recon.RationalCircuit.eval,Recon.PolynomialCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two] <;> ring
  have hD : (Recon.PolynomialCircuit.eval ![v,N,Z] denominator7_3) = Recon.RationalCircuit.eval ![v,N,Z] K811PhysicalOffset1Literals.denominator29 := by
    simp only [denominator7_3,K811PhysicalOffset1Literals.denominator29,Recon.RationalCircuit.eval,Recon.PolynomialCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two] <;> ring
  rw [hN,hD]
  simp only [K811PhysicalOffset1Literals.fraction29,Recon.RationalCircuit.eval,div_eq_mul_inv,neg_mul]
#print axioms term_binding7_3
theorem upper_literal7 (v N Z : K) (h : UpperRegular v N Z) (hv : v ≠ 0) : upperModel v N Z 7 = Recon.RationalCircuit.eval ![v,N,Z] (originalInput 169) := by
  have hh := fraction_sum_zero7 v N Z h
  rw [term_binding7_0 v N Z h hv,term_binding7_1 v N Z h hv,term_binding7_2 v N Z h hv,term_binding7_3 v N Z h hv] at hh
  apply sub_eq_zero.mp
  change (Holonomic.PhysicalSecondPrimitiveTopCoefficients811.Data.targetValue7 v N Z + Holonomic.PhysicalSecondCreatedRational811.rationalFaceCoefficient v N Z*(-(constantCoefficient v N)*(originalValue v N 1 67+originalValue v N 1 69))) - (Recon.RationalCircuit.eval ![v,N,Z] (originalInput 169)) = 0
  convert hh using 1 <;> ring
#print axioms upper_literal7
theorem term_binding8_0 (v N Z : K) (h : UpperRegular v N Z) (hv : v ≠ 0) : (Recon.PolynomialCircuit.eval ![v,N,Z] numerator8_0)/(Recon.PolynomialCircuit.eval ![v,N,Z] denominator8_0) = Holonomic.PhysicalSecondPrimitiveTopCoefficients811.Data.targetValue8 v N Z := by
  simp only [numerator8_0,denominator8_0,Holonomic.PhysicalSecondPrimitiveTopCoefficients811.Data.targetValue8,Holonomic.PhysicalSecondPrimitiveTopCoefficients811.Data.poly52part0,Holonomic.PhysicalSecondPrimitiveTopCoefficients811.Data.poly52,Holonomic.PhysicalSecondPrimitiveTopCoefficients811.Data.poly106,Recon.PolynomialCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,div_eq_mul_inv]
  apply congrArg₂ (fun x y : K => x*y)
  · ring
  · apply congrArg (fun x : K => x⁻¹)
    ring
#print axioms term_binding8_0
theorem upper_literal8 (v N Z : K) (h : UpperRegular v N Z) (hv : v ≠ 0) : upperModel v N Z 8 = Recon.RationalCircuit.eval ![v,N,Z] (originalInput 170) := by
  have hh := fraction_sum_zero8 v N Z h
  rw [term_binding8_0 v N Z h hv] at hh
  have hi : originalInput 170 = .int 0 := rfl
  rw [hi]
  simp only [Recon.RationalCircuit.eval,Int.cast_zero]
  apply sub_eq_zero.mp
  change (Holonomic.PhysicalSecondPrimitiveTopCoefficients811.Data.targetValue8 v N Z + Holonomic.PhysicalSecondCreatedRational811.rationalFaceCoefficient v N Z*(0)) - (0) = 0
  convert hh using 1 <;> ring
#print axioms upper_literal8
theorem term_binding9_0 (v N Z : K) (h : UpperRegular v N Z) (hv : v ≠ 0) : (Recon.PolynomialCircuit.eval ![v,N,Z] numerator9_0)/(Recon.PolynomialCircuit.eval ![v,N,Z] denominator9_0) = Holonomic.PhysicalSecondPrimitiveTopCoefficients811.Data.targetValue9 v N Z := by
  simp only [numerator9_0,denominator9_0,Holonomic.PhysicalSecondPrimitiveTopCoefficients811.Data.targetValue9,Holonomic.PhysicalSecondPrimitiveTopCoefficients811.Data.poly52part0,Holonomic.PhysicalSecondPrimitiveTopCoefficients811.Data.poly52,Holonomic.PhysicalSecondPrimitiveTopCoefficients811.Data.poly106,Recon.PolynomialCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,div_eq_mul_inv]
  apply congrArg₂ (fun x y : K => x*y)
  · ring
  · apply congrArg (fun x : K => x⁻¹)
    ring
#print axioms term_binding9_0
theorem upper_literal9 (v N Z : K) (h : UpperRegular v N Z) (hv : v ≠ 0) : upperModel v N Z 9 = Recon.RationalCircuit.eval ![v,N,Z] (originalInput 171) := by
  have hh := fraction_sum_zero9 v N Z h
  rw [term_binding9_0 v N Z h hv] at hh
  have hi : originalInput 171 = .int 0 := rfl
  rw [hi]
  simp only [Recon.RationalCircuit.eval,Int.cast_zero]
  apply sub_eq_zero.mp
  change (Holonomic.PhysicalSecondPrimitiveTopCoefficients811.Data.targetValue9 v N Z + Holonomic.PhysicalSecondCreatedRational811.rationalFaceCoefficient v N Z*(0)) - (0) = 0
  convert hh using 1 <;> ring
#print axioms upper_literal9
theorem term_binding10_0 (v N Z : K) (h : UpperRegular v N Z) (hv : v ≠ 0) : (Recon.PolynomialCircuit.eval ![v,N,Z] numerator10_0)/(Recon.PolynomialCircuit.eval ![v,N,Z] denominator10_0) = Holonomic.PhysicalSecondPrimitiveTopCoefficients811.Data.targetValue10 v N Z := by
  simp only [numerator10_0,denominator10_0,Holonomic.PhysicalSecondPrimitiveTopCoefficients811.Data.targetValue10,Holonomic.PhysicalSecondPrimitiveTopCoefficients811.Data.poly434part0,Holonomic.PhysicalSecondPrimitiveTopCoefficients811.Data.poly434part1,Holonomic.PhysicalSecondPrimitiveTopCoefficients811.Data.poly434,Holonomic.PhysicalSecondPrimitiveTopCoefficients811.Data.poly448part0,Holonomic.PhysicalSecondPrimitiveTopCoefficients811.Data.poly448part1,Holonomic.PhysicalSecondPrimitiveTopCoefficients811.Data.poly448,Recon.PolynomialCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,div_eq_mul_inv]
  apply congrArg₂ (fun x y : K => x*y)
  · ring
  · apply congrArg (fun x : K => x⁻¹)
    ring
#print axioms term_binding10_0
theorem leafN10_1 (v N Z : K) : (Recon.PolynomialCircuit.eval ![v,N,Z] numerator10_1) = (Recon.PolynomialCircuit.eval ![v,N,Z] faceN)*(Recon.PolynomialCircuit.eval ![v,N,Z] childN) := by
  simp only [numerator10_1,faceN,constantN,mixedN,childN,Recon.PolynomialCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two] <;> ring
theorem leafD10_1 (v N Z : K) : (Recon.PolynomialCircuit.eval ![v,N,Z] denominator10_1) = (Recon.PolynomialCircuit.eval ![v,N,Z] faceD)*(Recon.PolynomialCircuit.eval ![v,N,Z] childD) := by
  simp only [denominator10_1,faceD,constantD,mixedD,childD,Recon.PolynomialCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two] <;> ring
theorem term_binding10_1 (v N Z : K) (h : UpperRegular v N Z) (hv : v ≠ 0) : (Recon.PolynomialCircuit.eval ![v,N,Z] numerator10_1)/(Recon.PolynomialCircuit.eval ![v,N,Z] denominator10_1) = Holonomic.PhysicalSecondCreatedRational811.rationalFaceCoefficient v N Z*(childRational v N) := by
  rw [leafN10_1,leafD10_1,mul_div_mul_comm,face_binding v N Z hv]
  congr 1
  exact child_binding v N Z h
#print axioms term_binding10_1
def recipeNumerator10_2 : Recon.PolynomialCircuit.Expr 3 := (.add (.add (.add (.add (.add (.add (.int 0) (.mul (.mul (.int (-1)) (.pow (.var 0) 7)) (.pow (.var 1) 8))) (.mul (.mul (.int (2)) (.pow (.var 0) 9)) (.pow (.var 1) 8))) (.mul (.mul (.int (1)) (.pow (.var 0) 9)) (.pow (.var 1) 10))) (.mul (.mul (.int (-1)) (.pow (.var 0) 11)) (.pow (.var 1) 8))) (.mul (.mul (.int (-2)) (.pow (.var 0) 11)) (.pow (.var 1) 10))) (.mul (.mul (.int (1)) (.pow (.var 0) 13)) (.pow (.var 1) 10)))
def recipeDenominator10_2 : Recon.PolynomialCircuit.Expr 3 := (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.int 0) (.int (1))) (.mul (.int (-1)) (.pow (.var 1) 2))) (.mul (.int (-1)) (.pow (.var 0) 2))) (.mul (.mul (.int (1)) (.pow (.var 0) 2)) (.pow (.var 1) 2))) (.mul (.mul (.int (-1)) (.pow (.var 0) 2)) (.pow (.var 1) 4))) (.mul (.mul (.int (1)) (.pow (.var 0) 4)) (.pow (.var 1) 2))) (.mul (.mul (.int (-2)) (.pow (.var 0) 6)) (.pow (.var 1) 4))) (.mul (.mul (.int (2)) (.pow (.var 0) 6)) (.pow (.var 1) 6))) (.mul (.mul (.int (2)) (.pow (.var 0) 8)) (.pow (.var 1) 4))) (.mul (.mul (.int (-3)) (.pow (.var 0) 8)) (.pow (.var 1) 6))) (.mul (.mul (.int (2)) (.pow (.var 0) 8)) (.pow (.var 1) 8))) (.mul (.mul (.int (-2)) (.pow (.var 0) 10)) (.pow (.var 1) 6))) (.mul (.mul (.int (1)) (.pow (.var 0) 10)) (.pow (.var 1) 8))) (.mul (.mul (.int (1)) (.pow (.var 0) 12)) (.pow (.var 1) 8))) (.mul (.mul (.int (-1)) (.pow (.var 0) 12)) (.pow (.var 1) 10))) (.mul (.mul (.int (-1)) (.pow (.var 0) 14)) (.pow (.var 1) 8))) (.mul (.mul (.int (3)) (.pow (.var 0) 14)) (.pow (.var 1) 10))) (.mul (.mul (.int (-1)) (.pow (.var 0) 14)) (.pow (.var 1) 12))) (.mul (.mul (.int (1)) (.pow (.var 0) 16)) (.pow (.var 1) 10))) (.mul (.mul (.int (-2)) (.pow (.var 0) 16)) (.pow (.var 1) 12))) (.mul (.mul (.int (-1)) (.pow (.var 0) 20)) (.pow (.var 1) 14))) (.mul (.mul (.int (1)) (.pow (.var 0) 22)) (.pow (.var 1) 16)))
theorem leafN10_2 (v N Z : K) : (Recon.PolynomialCircuit.eval ![v,N,Z] numerator10_2) = (Recon.PolynomialCircuit.eval ![v,N,Z] faceN)*(Recon.PolynomialCircuit.eval ![v,N,Z] (.mul (.int (-1)) (.mul constantN recipeNumerator10_2))) := by
  simp only [numerator10_2,faceN,constantN,mixedN,childN,recipeNumerator10_2,Recon.PolynomialCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two] <;> ring
theorem leafD10_2 (v N Z : K) : (Recon.PolynomialCircuit.eval ![v,N,Z] denominator10_2) = (Recon.PolynomialCircuit.eval ![v,N,Z] faceD)*(Recon.PolynomialCircuit.eval ![v,N,Z] (.mul constantD recipeDenominator10_2)) := by
  simp only [denominator10_2,faceD,constantD,mixedD,childD,recipeDenominator10_2,Recon.PolynomialCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two] <;> ring
theorem term_binding10_2 (v N Z : K) (h : UpperRegular v N Z) (hv : v ≠ 0) : (Recon.PolynomialCircuit.eval ![v,N,Z] numerator10_2)/(Recon.PolynomialCircuit.eval ![v,N,Z] denominator10_2) = Holonomic.PhysicalSecondCreatedRational811.rationalFaceCoefficient v N Z*(-(constantCoefficient v N)*originalValue v N 1 68) := by
  rw [leafN10_2,leafD10_2,mul_div_mul_comm,face_binding v N Z hv]
  congr 1
  have eR : originalValue v N 1 68 = Recon.PolynomialCircuit.eval ![v,N,1] originalNumerator68 / Recon.PolynomialCircuit.eval ![v,N,1] originalDenominator68 := by rfl
  have eN : (Recon.PolynomialCircuit.eval ![v,N,Z] recipeNumerator10_2) = Recon.PolynomialCircuit.eval ![v,N,1] originalNumerator68 := by
    simp only [recipeNumerator10_2,originalNumerator68,Recon.PolynomialCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two] <;> ring
  have eD : (Recon.PolynomialCircuit.eval ![v,N,Z] recipeDenominator10_2) = Recon.PolynomialCircuit.eval ![v,N,1] originalDenominator68 := by
    simp only [recipeDenominator10_2,originalDenominator68,Recon.PolynomialCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two] <;> ring
  simp only [Recon.PolynomialCircuit.eval,Int.cast_neg,Int.cast_one,neg_one_mul]
  rw [neg_div,mul_div_mul_comm,constant_binding v N Z,eN,eD,eR]
  ring
#print axioms term_binding10_2
def recipeNumerator10_3 : Recon.PolynomialCircuit.Expr 3 := (.add (.add (.add (.int 0) (.mul (.mul (.int (-1)) (.pow (.var 0) 7)) (.pow (.var 1) 8))) (.mul (.mul (.int (2)) (.pow (.var 0) 9)) (.pow (.var 1) 8))) (.mul (.mul (.int (-1)) (.pow (.var 0) 11)) (.pow (.var 1) 8)))
def recipeDenominator10_3 : Recon.PolynomialCircuit.Expr 3 := (.add (.add (.add (.add (.add (.add (.add (.int 0) (.int (-1))) (.mul (.int (1)) (.pow (.var 1) 2))) (.mul (.mul (.int (1)) (.pow (.var 0) 2)) (.pow (.var 1) 4))) (.mul (.mul (.int (1)) (.pow (.var 0) 6)) (.pow (.var 1) 4))) (.mul (.mul (.int (-2)) (.pow (.var 0) 6)) (.pow (.var 1) 6))) (.mul (.mul (.int (-1)) (.pow (.var 0) 8)) (.pow (.var 1) 8))) (.mul (.mul (.int (1)) (.pow (.var 0) 12)) (.pow (.var 1) 10)))
theorem leafN10_3 (v N Z : K) : (Recon.PolynomialCircuit.eval ![v,N,Z] numerator10_3) = (Recon.PolynomialCircuit.eval ![v,N,Z] faceN)*(Recon.PolynomialCircuit.eval ![v,N,Z] (.mul (.int (-1)) (.mul constantN recipeNumerator10_3))) := by
  simp only [numerator10_3,faceN,constantN,mixedN,childN,recipeNumerator10_3,Recon.PolynomialCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two] <;> ring
theorem leafD10_3 (v N Z : K) : (Recon.PolynomialCircuit.eval ![v,N,Z] denominator10_3) = (Recon.PolynomialCircuit.eval ![v,N,Z] faceD)*(Recon.PolynomialCircuit.eval ![v,N,Z] (.mul constantD recipeDenominator10_3)) := by
  simp only [denominator10_3,faceD,constantD,mixedD,childD,recipeDenominator10_3,Recon.PolynomialCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two] <;> ring
theorem term_binding10_3 (v N Z : K) (h : UpperRegular v N Z) (hv : v ≠ 0) : (Recon.PolynomialCircuit.eval ![v,N,Z] numerator10_3)/(Recon.PolynomialCircuit.eval ![v,N,Z] denominator10_3) = Holonomic.PhysicalSecondCreatedRational811.rationalFaceCoefficient v N Z*(-(constantCoefficient v N)*originalValue v N 1 70) := by
  rw [leafN10_3,leafD10_3,mul_div_mul_comm,face_binding v N Z hv]
  congr 1
  have eR : originalValue v N 1 70 = Recon.PolynomialCircuit.eval ![v,N,1] originalNumerator70 / Recon.PolynomialCircuit.eval ![v,N,1] originalDenominator70 := by rfl
  have eN : (Recon.PolynomialCircuit.eval ![v,N,Z] recipeNumerator10_3) = Recon.PolynomialCircuit.eval ![v,N,1] originalNumerator70 := by
    simp only [recipeNumerator10_3,originalNumerator70,Recon.PolynomialCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two] <;> ring
  have eD : (Recon.PolynomialCircuit.eval ![v,N,Z] recipeDenominator10_3) = Recon.PolynomialCircuit.eval ![v,N,1] originalDenominator70 := by
    simp only [recipeDenominator10_3,originalDenominator70,Recon.PolynomialCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two] <;> ring
  simp only [Recon.PolynomialCircuit.eval,Int.cast_neg,Int.cast_one,neg_one_mul]
  rw [neg_div,mul_div_mul_comm,constant_binding v N Z,eN,eD,eR]
  ring
#print axioms term_binding10_3
theorem term_binding10_4 (v N Z : K) (h : UpperRegular v N Z) (hv : v ≠ 0) : (Recon.PolynomialCircuit.eval ![v,N,Z] numerator10_4)/(Recon.PolynomialCircuit.eval ![v,N,Z] denominator10_4) = -(Recon.RationalCircuit.eval ![v,N,Z] (originalInput 172)) := by
  change (Recon.PolynomialCircuit.eval ![v,N,Z] numerator10_4)/(Recon.PolynomialCircuit.eval ![v,N,Z] denominator10_4) = -(Recon.RationalCircuit.eval ![v,N,Z] K811PhysicalOffset1Literals.fraction30)
  have hN : (Recon.PolynomialCircuit.eval ![v,N,Z] numerator10_4) = -(Recon.RationalCircuit.eval ![v,N,Z] K811PhysicalOffset1Literals.numerator30) := by
    simp only [numerator10_4,K811PhysicalOffset1Literals.numerator30,Recon.RationalCircuit.eval,Recon.PolynomialCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two] <;> ring
  have hD : (Recon.PolynomialCircuit.eval ![v,N,Z] denominator10_4) = Recon.RationalCircuit.eval ![v,N,Z] K811PhysicalOffset1Literals.denominator30 := by
    simp only [denominator10_4,K811PhysicalOffset1Literals.denominator30,Recon.RationalCircuit.eval,Recon.PolynomialCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two] <;> ring
  rw [hN,hD]
  simp only [K811PhysicalOffset1Literals.fraction30,Recon.RationalCircuit.eval,div_eq_mul_inv,neg_mul]
#print axioms term_binding10_4
theorem upper_literal10 (v N Z : K) (h : UpperRegular v N Z) (hv : v ≠ 0) : upperModel v N Z 10 = Recon.RationalCircuit.eval ![v,N,Z] (originalInput 172) := by
  have hh := fraction_sum_zero10 v N Z h
  rw [term_binding10_0 v N Z h hv,term_binding10_1 v N Z h hv,term_binding10_2 v N Z h hv,term_binding10_3 v N Z h hv,term_binding10_4 v N Z h hv] at hh
  apply sub_eq_zero.mp
  change (Holonomic.PhysicalSecondPrimitiveTopCoefficients811.Data.targetValue10 v N Z + Holonomic.PhysicalSecondCreatedRational811.rationalFaceCoefficient v N Z*(childRational v N-constantCoefficient v N*(originalValue v N 1 68+originalValue v N 1 70))) - (Recon.RationalCircuit.eval ![v,N,Z] (originalInput 172)) = 0
  convert hh using 1 <;> ring
#print axioms upper_literal10
theorem term_binding11_0 (v N Z : K) (h : UpperRegular v N Z) (hv : v ≠ 0) : (Recon.PolynomialCircuit.eval ![v,N,Z] numerator11_0)/(Recon.PolynomialCircuit.eval ![v,N,Z] denominator11_0) = Holonomic.PhysicalSecondPrimitiveTopCoefficients811.Data.targetValue11 v N Z := by
  simp only [numerator11_0,denominator11_0,Holonomic.PhysicalSecondPrimitiveTopCoefficients811.Data.targetValue11,Holonomic.PhysicalSecondPrimitiveTopCoefficients811.Data.poly434part0,Holonomic.PhysicalSecondPrimitiveTopCoefficients811.Data.poly434part1,Holonomic.PhysicalSecondPrimitiveTopCoefficients811.Data.poly434,Holonomic.PhysicalSecondPrimitiveTopCoefficients811.Data.poly448part0,Holonomic.PhysicalSecondPrimitiveTopCoefficients811.Data.poly448part1,Holonomic.PhysicalSecondPrimitiveTopCoefficients811.Data.poly448,Recon.PolynomialCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,div_eq_mul_inv]
  apply congrArg₂ (fun x y : K => x*y)
  · ring
  · apply congrArg (fun x : K => x⁻¹)
    ring
#print axioms term_binding11_0
theorem leafN11_1 (v N Z : K) : (Recon.PolynomialCircuit.eval ![v,N,Z] numerator11_1) = (Recon.PolynomialCircuit.eval ![v,N,Z] faceN)*(Recon.PolynomialCircuit.eval ![v,N,Z] childN) := by
  simp only [numerator11_1,faceN,constantN,mixedN,childN,Recon.PolynomialCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two] <;> ring
theorem leafD11_1 (v N Z : K) : (Recon.PolynomialCircuit.eval ![v,N,Z] denominator11_1) = (Recon.PolynomialCircuit.eval ![v,N,Z] faceD)*(Recon.PolynomialCircuit.eval ![v,N,Z] childD) := by
  simp only [denominator11_1,faceD,constantD,mixedD,childD,Recon.PolynomialCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two] <;> ring
theorem term_binding11_1 (v N Z : K) (h : UpperRegular v N Z) (hv : v ≠ 0) : (Recon.PolynomialCircuit.eval ![v,N,Z] numerator11_1)/(Recon.PolynomialCircuit.eval ![v,N,Z] denominator11_1) = Holonomic.PhysicalSecondCreatedRational811.rationalFaceCoefficient v N Z*(childRational v N) := by
  rw [leafN11_1,leafD11_1,mul_div_mul_comm,face_binding v N Z hv]
  congr 1
  exact child_binding v N Z h
#print axioms term_binding11_1
def recipeNumerator11_2 : Recon.PolynomialCircuit.Expr 3 := (.add (.add (.add (.add (.add (.add (.int 0) (.mul (.mul (.int (-1)) (.pow (.var 0) 7)) (.pow (.var 1) 8))) (.mul (.mul (.int (2)) (.pow (.var 0) 9)) (.pow (.var 1) 8))) (.mul (.mul (.int (1)) (.pow (.var 0) 9)) (.pow (.var 1) 10))) (.mul (.mul (.int (-1)) (.pow (.var 0) 11)) (.pow (.var 1) 8))) (.mul (.mul (.int (-2)) (.pow (.var 0) 11)) (.pow (.var 1) 10))) (.mul (.mul (.int (1)) (.pow (.var 0) 13)) (.pow (.var 1) 10)))
def recipeDenominator11_2 : Recon.PolynomialCircuit.Expr 3 := (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.int 0) (.int (1))) (.mul (.int (-1)) (.pow (.var 1) 2))) (.mul (.int (-1)) (.pow (.var 0) 2))) (.mul (.mul (.int (1)) (.pow (.var 0) 2)) (.pow (.var 1) 2))) (.mul (.mul (.int (-1)) (.pow (.var 0) 2)) (.pow (.var 1) 4))) (.mul (.mul (.int (1)) (.pow (.var 0) 4)) (.pow (.var 1) 2))) (.mul (.mul (.int (-2)) (.pow (.var 0) 6)) (.pow (.var 1) 4))) (.mul (.mul (.int (2)) (.pow (.var 0) 6)) (.pow (.var 1) 6))) (.mul (.mul (.int (2)) (.pow (.var 0) 8)) (.pow (.var 1) 4))) (.mul (.mul (.int (-3)) (.pow (.var 0) 8)) (.pow (.var 1) 6))) (.mul (.mul (.int (2)) (.pow (.var 0) 8)) (.pow (.var 1) 8))) (.mul (.mul (.int (-2)) (.pow (.var 0) 10)) (.pow (.var 1) 6))) (.mul (.mul (.int (1)) (.pow (.var 0) 10)) (.pow (.var 1) 8))) (.mul (.mul (.int (1)) (.pow (.var 0) 12)) (.pow (.var 1) 8))) (.mul (.mul (.int (-1)) (.pow (.var 0) 12)) (.pow (.var 1) 10))) (.mul (.mul (.int (-1)) (.pow (.var 0) 14)) (.pow (.var 1) 8))) (.mul (.mul (.int (3)) (.pow (.var 0) 14)) (.pow (.var 1) 10))) (.mul (.mul (.int (-1)) (.pow (.var 0) 14)) (.pow (.var 1) 12))) (.mul (.mul (.int (1)) (.pow (.var 0) 16)) (.pow (.var 1) 10))) (.mul (.mul (.int (-2)) (.pow (.var 0) 16)) (.pow (.var 1) 12))) (.mul (.mul (.int (-1)) (.pow (.var 0) 20)) (.pow (.var 1) 14))) (.mul (.mul (.int (1)) (.pow (.var 0) 22)) (.pow (.var 1) 16)))
theorem leafN11_2 (v N Z : K) : (Recon.PolynomialCircuit.eval ![v,N,Z] numerator11_2) = (Recon.PolynomialCircuit.eval ![v,N,Z] faceN)*(Recon.PolynomialCircuit.eval ![v,N,Z] (.mul (.int (-1)) (.mul constantN recipeNumerator11_2))) := by
  simp only [numerator11_2,faceN,constantN,mixedN,childN,recipeNumerator11_2,Recon.PolynomialCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two] <;> ring
theorem leafD11_2 (v N Z : K) : (Recon.PolynomialCircuit.eval ![v,N,Z] denominator11_2) = (Recon.PolynomialCircuit.eval ![v,N,Z] faceD)*(Recon.PolynomialCircuit.eval ![v,N,Z] (.mul constantD recipeDenominator11_2)) := by
  simp only [denominator11_2,faceD,constantD,mixedD,childD,recipeDenominator11_2,Recon.PolynomialCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two] <;> ring
theorem term_binding11_2 (v N Z : K) (h : UpperRegular v N Z) (hv : v ≠ 0) : (Recon.PolynomialCircuit.eval ![v,N,Z] numerator11_2)/(Recon.PolynomialCircuit.eval ![v,N,Z] denominator11_2) = Holonomic.PhysicalSecondCreatedRational811.rationalFaceCoefficient v N Z*(-(constantCoefficient v N)*originalValue v N 1 68) := by
  rw [leafN11_2,leafD11_2,mul_div_mul_comm,face_binding v N Z hv]
  congr 1
  have eR : originalValue v N 1 68 = Recon.PolynomialCircuit.eval ![v,N,1] originalNumerator68 / Recon.PolynomialCircuit.eval ![v,N,1] originalDenominator68 := by rfl
  have eN : (Recon.PolynomialCircuit.eval ![v,N,Z] recipeNumerator11_2) = Recon.PolynomialCircuit.eval ![v,N,1] originalNumerator68 := by
    simp only [recipeNumerator11_2,originalNumerator68,Recon.PolynomialCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two] <;> ring
  have eD : (Recon.PolynomialCircuit.eval ![v,N,Z] recipeDenominator11_2) = Recon.PolynomialCircuit.eval ![v,N,1] originalDenominator68 := by
    simp only [recipeDenominator11_2,originalDenominator68,Recon.PolynomialCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two] <;> ring
  simp only [Recon.PolynomialCircuit.eval,Int.cast_neg,Int.cast_one,neg_one_mul]
  rw [neg_div,mul_div_mul_comm,constant_binding v N Z,eN,eD,eR]
  ring
#print axioms term_binding11_2
def recipeNumerator11_3 : Recon.PolynomialCircuit.Expr 3 := (.add (.add (.add (.int 0) (.mul (.mul (.int (-1)) (.pow (.var 0) 7)) (.pow (.var 1) 8))) (.mul (.mul (.int (2)) (.pow (.var 0) 9)) (.pow (.var 1) 8))) (.mul (.mul (.int (-1)) (.pow (.var 0) 11)) (.pow (.var 1) 8)))
def recipeDenominator11_3 : Recon.PolynomialCircuit.Expr 3 := (.add (.add (.add (.add (.add (.add (.add (.int 0) (.int (-1))) (.mul (.int (1)) (.pow (.var 1) 2))) (.mul (.mul (.int (1)) (.pow (.var 0) 2)) (.pow (.var 1) 4))) (.mul (.mul (.int (1)) (.pow (.var 0) 6)) (.pow (.var 1) 4))) (.mul (.mul (.int (-2)) (.pow (.var 0) 6)) (.pow (.var 1) 6))) (.mul (.mul (.int (-1)) (.pow (.var 0) 8)) (.pow (.var 1) 8))) (.mul (.mul (.int (1)) (.pow (.var 0) 12)) (.pow (.var 1) 10)))
theorem leafN11_3 (v N Z : K) : (Recon.PolynomialCircuit.eval ![v,N,Z] numerator11_3) = (Recon.PolynomialCircuit.eval ![v,N,Z] faceN)*(Recon.PolynomialCircuit.eval ![v,N,Z] (.mul (.int (-1)) (.mul constantN recipeNumerator11_3))) := by
  simp only [numerator11_3,faceN,constantN,mixedN,childN,recipeNumerator11_3,Recon.PolynomialCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two] <;> ring
theorem leafD11_3 (v N Z : K) : (Recon.PolynomialCircuit.eval ![v,N,Z] denominator11_3) = (Recon.PolynomialCircuit.eval ![v,N,Z] faceD)*(Recon.PolynomialCircuit.eval ![v,N,Z] (.mul constantD recipeDenominator11_3)) := by
  simp only [denominator11_3,faceD,constantD,mixedD,childD,recipeDenominator11_3,Recon.PolynomialCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two] <;> ring
theorem term_binding11_3 (v N Z : K) (h : UpperRegular v N Z) (hv : v ≠ 0) : (Recon.PolynomialCircuit.eval ![v,N,Z] numerator11_3)/(Recon.PolynomialCircuit.eval ![v,N,Z] denominator11_3) = Holonomic.PhysicalSecondCreatedRational811.rationalFaceCoefficient v N Z*(-(constantCoefficient v N)*originalValue v N 1 70) := by
  rw [leafN11_3,leafD11_3,mul_div_mul_comm,face_binding v N Z hv]
  congr 1
  have eR : originalValue v N 1 70 = Recon.PolynomialCircuit.eval ![v,N,1] originalNumerator70 / Recon.PolynomialCircuit.eval ![v,N,1] originalDenominator70 := by rfl
  have eN : (Recon.PolynomialCircuit.eval ![v,N,Z] recipeNumerator11_3) = Recon.PolynomialCircuit.eval ![v,N,1] originalNumerator70 := by
    simp only [recipeNumerator11_3,originalNumerator70,Recon.PolynomialCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two] <;> ring
  have eD : (Recon.PolynomialCircuit.eval ![v,N,Z] recipeDenominator11_3) = Recon.PolynomialCircuit.eval ![v,N,1] originalDenominator70 := by
    simp only [recipeDenominator11_3,originalDenominator70,Recon.PolynomialCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two] <;> ring
  simp only [Recon.PolynomialCircuit.eval,Int.cast_neg,Int.cast_one,neg_one_mul]
  rw [neg_div,mul_div_mul_comm,constant_binding v N Z,eN,eD,eR]
  ring
#print axioms term_binding11_3
theorem term_binding11_4 (v N Z : K) (h : UpperRegular v N Z) (hv : v ≠ 0) : (Recon.PolynomialCircuit.eval ![v,N,Z] numerator11_4)/(Recon.PolynomialCircuit.eval ![v,N,Z] denominator11_4) = -(Recon.RationalCircuit.eval ![v,N,Z] (originalInput 173)) := by
  change (Recon.PolynomialCircuit.eval ![v,N,Z] numerator11_4)/(Recon.PolynomialCircuit.eval ![v,N,Z] denominator11_4) = -(Recon.RationalCircuit.eval ![v,N,Z] K811PhysicalOffset1Literals.fraction30)
  have hN : (Recon.PolynomialCircuit.eval ![v,N,Z] numerator11_4) = -(Recon.RationalCircuit.eval ![v,N,Z] K811PhysicalOffset1Literals.numerator30) := by
    simp only [numerator11_4,K811PhysicalOffset1Literals.numerator30,Recon.RationalCircuit.eval,Recon.PolynomialCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two] <;> ring
  have hD : (Recon.PolynomialCircuit.eval ![v,N,Z] denominator11_4) = Recon.RationalCircuit.eval ![v,N,Z] K811PhysicalOffset1Literals.denominator30 := by
    simp only [denominator11_4,K811PhysicalOffset1Literals.denominator30,Recon.RationalCircuit.eval,Recon.PolynomialCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two] <;> ring
  rw [hN,hD]
  simp only [K811PhysicalOffset1Literals.fraction30,Recon.RationalCircuit.eval,div_eq_mul_inv,neg_mul]
#print axioms term_binding11_4
theorem upper_literal11 (v N Z : K) (h : UpperRegular v N Z) (hv : v ≠ 0) : upperModel v N Z 11 = Recon.RationalCircuit.eval ![v,N,Z] (originalInput 173) := by
  have hh := fraction_sum_zero11 v N Z h
  rw [term_binding11_0 v N Z h hv,term_binding11_1 v N Z h hv,term_binding11_2 v N Z h hv,term_binding11_3 v N Z h hv,term_binding11_4 v N Z h hv] at hh
  apply sub_eq_zero.mp
  change (Holonomic.PhysicalSecondPrimitiveTopCoefficients811.Data.targetValue11 v N Z + Holonomic.PhysicalSecondCreatedRational811.rationalFaceCoefficient v N Z*(childRational v N-constantCoefficient v N*(originalValue v N 1 68+originalValue v N 1 70))) - (Recon.RationalCircuit.eval ![v,N,Z] (originalInput 173)) = 0
  convert hh using 1 <;> ring
#print axioms upper_literal11
end
end JonesRec.Skein.K811PhysicalColorUpperActualLiterals

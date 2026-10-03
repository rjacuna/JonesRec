import JonesRec.Holonomic.TerminalOriginalScalar811.Denominators
import JonesRec.Holonomic.TerminalOriginalScalar811.CommonData
import JonesRec.Holonomic.FirstFluxCommonDenominator

namespace JonesRec.Holonomic.TerminalOriginalScalar811.F15
open Recon.PolynomialCircuit TerminalFirstRecipes811
open scoped Matrix BigOperators
noncomputable section
variable {K : Type*} [Field K]
set_option maxHeartbeats 3000000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false
open Data Denominators CommonData
theorem regular54 (v N : K) (h : Regular v N 1) :
    eval ![v,N,1] poly54≠0 := by
  have hb : eval ![v,N,1] poly54=CommonData.denominatorProduct54 v N := by
    simp [poly54,CommonData.denominatorProduct54,TerminalFirstGuards811.factor_binding,eval] <;> ring
  rw [hb]
  unfold CommonData.denominatorProduct54
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1 : K) ≠ 0)) (pow_ne_zero 4 (h.nonzero 15 (by decide)))) (pow_ne_zero 2 (h.nonzero 16 (by decide)))) (pow_ne_zero 1 (h.nonzero 7 (by decide)))) (pow_ne_zero 1 (h.nonzero 17 (by decide)))) (pow_ne_zero 1 (h.nonzero 18 (by decide)))) (pow_ne_zero 1 (h.nonzero 12 (by decide)))) (pow_ne_zero 1 (h.nonzero 13 (by decide)))
theorem regular57 (v N : K) (h : Regular v N 1) :
    eval ![v,N,1] poly57≠0 := by
  have hb : eval ![v,N,1] poly57=CommonData.denominatorProduct57 v N := by
    simp [poly57,CommonData.denominatorProduct57,TerminalFirstGuards811.factor_binding,eval] <;> ring
  rw [hb]
  unfold CommonData.denominatorProduct57
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1 : K) ≠ 0)) (pow_ne_zero 2 (h.nonzero 15 (by decide)))) (pow_ne_zero 2 (h.nonzero 16 (by decide)))) (pow_ne_zero 1 (h.nonzero 7 (by decide)))) (pow_ne_zero 1 (h.nonzero 17 (by decide)))) (pow_ne_zero 1 (h.nonzero 18 (by decide)))) (pow_ne_zero 1 (h.nonzero 12 (by decide)))) (pow_ne_zero 1 (h.nonzero 13 (by decide)))
theorem regular61 (v N : K) (h : Regular v N 1) :
    eval ![v,N,1] poly61≠0 := by
  have hb : eval ![v,N,1] poly61=CommonData.denominatorProduct61 v N := by
    simp [poly61,CommonData.denominatorProduct61,TerminalFirstGuards811.factor_binding,eval] <;> ring
  rw [hb]
  unfold CommonData.denominatorProduct61
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1 : K) ≠ 0)) (pow_ne_zero 4 (h.nonzero 15 (by decide)))) (pow_ne_zero 2 (h.nonzero 16 (by decide)))) (pow_ne_zero 1 (h.nonzero 17 (by decide)))) (pow_ne_zero 1 (h.nonzero 18 (by decide)))) (pow_ne_zero 1 (h.nonzero 12 (by decide)))) (pow_ne_zero 1 (h.nonzero 13 (by decide)))
theorem product0 (v N : K) :
    pointValue7 v N*(-TerminalFirstRecipes811.originalValue v N 1 69)=eval ![v,N,1] poly56/eval ![v,N,1] poly57 := by
  change (eval ![v,N,1] pointNumerator7/eval ![v,N,1] pointDenominator7)*(-(eval ![v,N,1] TerminalFirstRecipes811.originalNumerator69/eval ![v,N,1] TerminalFirstRecipes811.originalDenominator69))= _
  rw [← neg_div]
  rw [div_mul_div_comm]
  congr 1 <;>
    simp only [pointNumerator7,pointDenominator7,TerminalFirstRecipes811.originalNumerator69,
      TerminalFirstRecipes811.originalDenominator69,poly56,poly57,eval,
      Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_succ,Int.cast_ofNat,Int.cast_neg,Int.cast_one] <;> ring
theorem denominator0 (v N : K) :
    eval ![v,N,1] poly57*eval ![v,N,1] poly58=eval ![v,N,1] poly54 := by
  simp only [poly57,poly58,poly54,eval,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_succ,Int.cast_ofNat,Int.cast_neg,Int.cast_one] <;> ring
theorem numerator0 (v N : K) :
    eval ![v,N,1] poly56*eval ![v,N,1] poly58=eval ![v,N,1] poly59 := by
  simp only [poly56,poly58,poly59,eval,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_succ,Int.cast_ofNat,Int.cast_neg,Int.cast_one] <;> ring
theorem product1 (v N : K) :
    pointValue8 v N*TerminalFirstRecipes811.originalValue v N 1 64=eval ![v,N,1] poly60/eval ![v,N,1] poly61 := by
  change (eval ![v,N,1] pointNumerator8/eval ![v,N,1] pointDenominator8)*((eval ![v,N,1] TerminalFirstRecipes811.originalNumerator64/eval ![v,N,1] TerminalFirstRecipes811.originalDenominator64))= _
  rw [div_mul_div_comm]
  congr 1 <;>
    simp only [pointNumerator8,pointDenominator8,TerminalFirstRecipes811.originalNumerator64,
      TerminalFirstRecipes811.originalDenominator64,poly60,poly61,eval,
      Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_succ,Int.cast_ofNat,Int.cast_neg,Int.cast_one] <;> ring
theorem denominator1 (v N : K) :
    eval ![v,N,1] poly61*eval ![v,N,1] poly62=eval ![v,N,1] poly54 := by
  simp only [poly61,poly62,poly54,eval,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_succ,Int.cast_ofNat,Int.cast_neg,Int.cast_one] <;> ring
theorem numerator1 (v N : K) :
    eval ![v,N,1] poly60*eval ![v,N,1] poly62=eval ![v,N,1] poly63 := by
  simp only [poly60,poly62,poly63,eval,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_succ,Int.cast_ofNat,Int.cast_neg,Int.cast_one] <;> ring
theorem target_denominator (v N : K) :
    eval ![v,N,1] targetDenominator15*eval ![v,N,1] poly1=eval ![v,N,1] poly54 := by
  simp only [targetDenominator15,poly1,poly54,eval,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_succ,Int.cast_ofNat,Int.cast_neg,Int.cast_one] <;> ring
theorem target_numerator (v N : K) :
    eval ![v,N,1] targetNumerator15*eval ![v,N,1] poly1=eval ![v,N,1] poly64 := by
  simp only [targetNumerator15,poly1,poly64,eval,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_succ,Int.cast_ofNat,Int.cast_neg,Int.cast_one] <;> ring
theorem cleared_sum (v N : K) :
    eval ![v,N,1] poly59 + eval ![v,N,1] poly63=eval ![v,N,1] poly64 := by
  simp only [poly59,poly63,poly64,eval,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_succ,Int.cast_ofNat,Int.cast_neg,Int.cast_one] <;> ring
theorem fraction_binding (v N : K) (h : Regular v N 1) :
    pointValue7 v N*(-TerminalFirstRecipes811.originalValue v N 1 69) + pointValue8 v N*TerminalFirstRecipes811.originalValue v N 1 64=targetValue15 v N := by
  have hD := regular54 v N h
  rw [product0,product1]
  have hf0 : eval ![v,N,1] poly56/eval ![v,N,1] poly57=
      eval ![v,N,1] poly59/eval ![v,N,1] poly54 := by
    rw [FirstFluxCommonDenominator.fraction _ _ _ _ (regular57 v N h) hD (denominator0 v N),numerator0]
  have hf1 : eval ![v,N,1] poly60/eval ![v,N,1] poly61=
      eval ![v,N,1] poly63/eval ![v,N,1] poly54 := by
    rw [FirstFluxCommonDenominator.fraction _ _ _ _ (regular61 v N h) hD (denominator1 v N),numerator1]
  have ht : targetValue15 v N=eval ![v,N,1] poly64/eval ![v,N,1] poly54 := by
    unfold targetValue15
    rw [FirstFluxCommonDenominator.fraction _ _ _ _ (target_regular15 v N h) hD (target_denominator v N),target_numerator]
  rw [hf0,hf1,ht]
  all_goals simp only [← add_div]
  all_goals rw [cleared_sum]
#print axioms fraction_binding
end
end JonesRec.Holonomic.TerminalOriginalScalar811.F15

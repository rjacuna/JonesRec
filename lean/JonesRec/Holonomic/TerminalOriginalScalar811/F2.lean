import JonesRec.Holonomic.TerminalOriginalScalar811.Denominators
import JonesRec.Holonomic.TerminalOriginalScalar811.CommonData
import JonesRec.Holonomic.FirstFluxCommonDenominator

namespace JonesRec.Holonomic.TerminalOriginalScalar811.F2
open Recon.PolynomialCircuit TerminalFirstRecipes811
open scoped Matrix BigOperators
noncomputable section
variable {K : Type*} [Field K]
set_option maxHeartbeats 3000000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false
open Data Denominators CommonData
theorem regular9 (v N : K) (h : Regular v N 1) :
    eval ![v,N,1] poly9≠0 := by
  have hb : eval ![v,N,1] poly9=CommonData.denominatorProduct9 v N := by
    simp [poly9,CommonData.denominatorProduct9,TerminalFirstGuards811.factor_binding,eval] <;> ring
  rw [hb]
  unfold CommonData.denominatorProduct9
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1 : K) ≠ 0)) (pow_ne_zero 1 (h.nonzero 3 (by decide)))) (pow_ne_zero 2 (h.nonzero 5 (by decide)))) (pow_ne_zero 2 (h.nonzero 6 (by decide)))) (pow_ne_zero 1 (h.nonzero 7 (by decide)))) (pow_ne_zero 1 (h.nonzero 2 (by decide)))
theorem product0 (v N : K) :
    pointValue0 v N*(-TerminalFirstRecipes811.originalValue v N 1 68)=eval ![v,N,1] poly11/eval ![v,N,1] poly9 := by
  change (eval ![v,N,1] pointNumerator0/eval ![v,N,1] pointDenominator0)*(-(eval ![v,N,1] TerminalFirstRecipes811.originalNumerator68/eval ![v,N,1] TerminalFirstRecipes811.originalDenominator68))= _
  rw [← neg_div]
  rw [div_mul_div_comm]
  congr 1 <;>
    simp only [pointNumerator0,pointDenominator0,TerminalFirstRecipes811.originalNumerator68,
      TerminalFirstRecipes811.originalDenominator68,poly11,poly9,eval,
      Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_succ,Int.cast_ofNat,Int.cast_neg,Int.cast_one] <;> ring
theorem denominator0 (v N : K) :
    eval ![v,N,1] poly9*eval ![v,N,1] poly1=eval ![v,N,1] poly9 := by
  simp only [poly9,poly1,poly9,eval,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_succ,Int.cast_ofNat,Int.cast_neg,Int.cast_one] <;> ring
theorem numerator0 (v N : K) :
    eval ![v,N,1] poly11*eval ![v,N,1] poly1=eval ![v,N,1] poly11 := by
  simp only [poly11,poly1,poly11,eval,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_succ,Int.cast_ofNat,Int.cast_neg,Int.cast_one] <;> ring
theorem target_denominator (v N : K) :
    eval ![v,N,1] targetDenominator2*eval ![v,N,1] poly1=eval ![v,N,1] poly9 := by
  simp only [targetDenominator2,poly1,poly9,eval,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_succ,Int.cast_ofNat,Int.cast_neg,Int.cast_one] <;> ring
theorem target_numerator (v N : K) :
    eval ![v,N,1] targetNumerator2*eval ![v,N,1] poly1=eval ![v,N,1] poly11 := by
  simp only [targetNumerator2,poly1,poly11,eval,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_succ,Int.cast_ofNat,Int.cast_neg,Int.cast_one] <;> ring
theorem cleared_sum (v N : K) :
    eval ![v,N,1] poly11=eval ![v,N,1] poly11 := by
  simp only [poly11,eval,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_succ,Int.cast_ofNat,Int.cast_neg,Int.cast_one] <;> ring
theorem fraction_binding (v N : K) (h : Regular v N 1) :
    pointValue0 v N*(-TerminalFirstRecipes811.originalValue v N 1 68)=targetValue2 v N := by
  have hD := regular9 v N h
  rw [product0]
  have hf0 : eval ![v,N,1] poly11/eval ![v,N,1] poly9=
      eval ![v,N,1] poly11/eval ![v,N,1] poly9 := by
    rw [FirstFluxCommonDenominator.fraction _ _ _ _ (regular9 v N h) hD (denominator0 v N),numerator0]
  have ht : targetValue2 v N=eval ![v,N,1] poly11/eval ![v,N,1] poly9 := by
    unfold targetValue2
    rw [FirstFluxCommonDenominator.fraction _ _ _ _ (target_regular2 v N h) hD (target_denominator v N),target_numerator]
  rw [hf0,ht]
  all_goals simp only [← add_div]
  all_goals rw [cleared_sum]
#print axioms fraction_binding
end
end JonesRec.Holonomic.TerminalOriginalScalar811.F2

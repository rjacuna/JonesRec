import JonesRec.Holonomic.TerminalOriginalScalar811.Denominators
import JonesRec.Holonomic.TerminalOriginalScalar811.CommonData
import JonesRec.Holonomic.FirstFluxCommonDenominator

namespace JonesRec.Holonomic.TerminalOriginalScalar811.F4
open Recon.PolynomialCircuit TerminalFirstRecipes811
open scoped Matrix BigOperators
noncomputable section
variable {K : Type*} [Field K]
set_option maxHeartbeats 3000000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false
open Data Denominators CommonData
theorem regular12 (v N : K) (h : Regular v N 1) :
    eval ![v,N,1] poly12≠0 := by
  have hb : eval ![v,N,1] poly12=CommonData.denominatorProduct12 v N := by
    simp [poly12,CommonData.denominatorProduct12,TerminalFirstGuards811.factor_binding,eval] <;> ring
  rw [hb]
  unfold CommonData.denominatorProduct12
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1 : K) ≠ 0)) (pow_ne_zero 2 (h.nonzero 15 (by decide)))) (pow_ne_zero 4 (h.nonzero 16 (by decide)))) (pow_ne_zero 1 (h.nonzero 3 (by decide)))) (pow_ne_zero 1 (h.nonzero 17 (by decide)))) (pow_ne_zero 1 (h.nonzero 18 (by decide)))
theorem regular15 (v N : K) (h : Regular v N 1) :
    eval ![v,N,1] poly15≠0 := by
  have hb : eval ![v,N,1] poly15=CommonData.denominatorProduct15 v N := by
    simp [poly15,CommonData.denominatorProduct15,TerminalFirstGuards811.factor_binding,eval] <;> ring
  rw [hb]
  unfold CommonData.denominatorProduct15
  exact mul_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) (pow_ne_zero 2 (h.nonzero 15 (by decide)))) (pow_ne_zero 2 (h.nonzero 16 (by decide)))
theorem product0 (v N : K) :
    pointValue1 v N*(-TerminalFirstRecipes811.originalValue v N 1 66)=eval ![v,N,1] poly14/eval ![v,N,1] poly12 := by
  change (eval ![v,N,1] pointNumerator1/eval ![v,N,1] pointDenominator1)*(-(eval ![v,N,1] TerminalFirstRecipes811.originalNumerator66/eval ![v,N,1] TerminalFirstRecipes811.originalDenominator66))= _
  rw [← neg_div]
  rw [div_mul_div_comm]
  congr 1 <;>
    simp only [pointNumerator1,pointDenominator1,TerminalFirstRecipes811.originalNumerator66,
      TerminalFirstRecipes811.originalDenominator66,poly14,poly12,eval,
      Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_succ,Int.cast_ofNat,Int.cast_neg,Int.cast_one] <;> ring
theorem denominator0 (v N : K) :
    eval ![v,N,1] poly12*eval ![v,N,1] poly1=eval ![v,N,1] poly12 := by
  simp only [poly12,poly1,poly12,eval,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_succ,Int.cast_ofNat,Int.cast_neg,Int.cast_one] <;> ring
theorem numerator0 (v N : K) :
    eval ![v,N,1] poly14*eval ![v,N,1] poly1=eval ![v,N,1] poly14 := by
  simp only [poly14,poly1,poly14,eval,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_succ,Int.cast_ofNat,Int.cast_neg,Int.cast_one] <;> ring
theorem product1 (v N : K) :
    pointValue2 v N*TerminalFirstRecipes811.originalValue v N 1 64=eval ![v,N,1] poly8/eval ![v,N,1] poly15 := by
  change (eval ![v,N,1] pointNumerator2/eval ![v,N,1] pointDenominator2)*((eval ![v,N,1] TerminalFirstRecipes811.originalNumerator64/eval ![v,N,1] TerminalFirstRecipes811.originalDenominator64))= _
  rw [div_mul_div_comm]
  congr 1 <;>
    simp only [pointNumerator2,pointDenominator2,TerminalFirstRecipes811.originalNumerator64,
      TerminalFirstRecipes811.originalDenominator64,poly8,poly15,eval,
      Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_succ,Int.cast_ofNat,Int.cast_neg,Int.cast_one] <;> ring
theorem denominator1 (v N : K) :
    eval ![v,N,1] poly15*eval ![v,N,1] poly16=eval ![v,N,1] poly12 := by
  simp only [poly15,poly16,poly12,eval,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_succ,Int.cast_ofNat,Int.cast_neg,Int.cast_one] <;> ring
theorem numerator1 (v N : K) :
    eval ![v,N,1] poly8*eval ![v,N,1] poly16=eval ![v,N,1] poly17 := by
  simp only [poly8,poly16,poly17,eval,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_succ,Int.cast_ofNat,Int.cast_neg,Int.cast_one] <;> ring
theorem target_denominator (v N : K) :
    eval ![v,N,1] targetDenominator4*eval ![v,N,1] poly20=eval ![v,N,1] poly12 := by
  simp only [targetDenominator4,poly20,poly12,eval,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_succ,Int.cast_ofNat,Int.cast_neg,Int.cast_one] <;> ring
theorem target_numerator (v N : K) :
    eval ![v,N,1] targetNumerator4*eval ![v,N,1] poly20=eval ![v,N,1] poly21 := by
  simp only [targetNumerator4,poly20,poly21,eval,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_succ,Int.cast_ofNat,Int.cast_neg,Int.cast_one] <;> ring
theorem cleared_sum (v N : K) :
    eval ![v,N,1] poly14 + eval ![v,N,1] poly17=eval ![v,N,1] poly21 := by
  simp only [poly14,poly17,poly21,eval,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_succ,Int.cast_ofNat,Int.cast_neg,Int.cast_one] <;> ring
theorem fraction_binding (v N : K) (h : Regular v N 1) :
    pointValue1 v N*(-TerminalFirstRecipes811.originalValue v N 1 66) + pointValue2 v N*TerminalFirstRecipes811.originalValue v N 1 64=targetValue4 v N := by
  have hD := regular12 v N h
  rw [product0,product1]
  have hf0 : eval ![v,N,1] poly14/eval ![v,N,1] poly12=
      eval ![v,N,1] poly14/eval ![v,N,1] poly12 := by
    rw [FirstFluxCommonDenominator.fraction _ _ _ _ (regular12 v N h) hD (denominator0 v N),numerator0]
  have hf1 : eval ![v,N,1] poly8/eval ![v,N,1] poly15=
      eval ![v,N,1] poly17/eval ![v,N,1] poly12 := by
    rw [FirstFluxCommonDenominator.fraction _ _ _ _ (regular15 v N h) hD (denominator1 v N),numerator1]
  have ht : targetValue4 v N=eval ![v,N,1] poly21/eval ![v,N,1] poly12 := by
    unfold targetValue4
    rw [FirstFluxCommonDenominator.fraction _ _ _ _ (target_regular4 v N h) hD (target_denominator v N),target_numerator]
  rw [hf0,hf1,ht]
  all_goals simp only [← add_div]
  all_goals rw [cleared_sum]
#print axioms fraction_binding
end
end JonesRec.Holonomic.TerminalOriginalScalar811.F4

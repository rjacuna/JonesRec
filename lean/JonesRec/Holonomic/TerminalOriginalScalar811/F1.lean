import JonesRec.Holonomic.TerminalOriginalScalar811.Denominators
import JonesRec.Holonomic.TerminalOriginalScalar811.CommonData
import JonesRec.Holonomic.FirstFluxCommonDenominator

namespace JonesRec.Holonomic.TerminalOriginalScalar811.F1
open Recon.PolynomialCircuit TerminalFirstRecipes811
open scoped Matrix BigOperators
noncomputable section
variable {K : Type*} [Field K]
set_option maxHeartbeats 3000000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false
open Data Denominators CommonData
theorem regular4 (v N : K) (h : Regular v N 1) :
    eval ![v,N,1] poly4≠0 := by
  have hb : eval ![v,N,1] poly4=CommonData.denominatorProduct4 v N := by
    simp [poly4,CommonData.denominatorProduct4,TerminalFirstGuards811.factor_binding,eval] <;> ring
  rw [hb]
  unfold CommonData.denominatorProduct4
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1 : K) ≠ 0)) (pow_ne_zero 2 (h.nonzero 16 (by decide)))) (pow_ne_zero 1 (h.nonzero 3 (by decide)))) (pow_ne_zero 1 (h.nonzero 5 (by decide)))) (pow_ne_zero 1 (h.nonzero 6 (by decide)))) (pow_ne_zero 1 (h.nonzero 7 (by decide)))
theorem regular6 (v N : K) (h : Regular v N 1) :
    eval ![v,N,1] poly6≠0 := by
  have hb : eval ![v,N,1] poly6=CommonData.denominatorProduct6 v N := by
    simp [poly6,CommonData.denominatorProduct6,TerminalFirstGuards811.factor_binding,eval] <;> ring
  rw [hb]
  unfold CommonData.denominatorProduct6
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) (pow_ne_zero 2 (h.nonzero 16 (by decide)))) (pow_ne_zero 1 (h.nonzero 3 (by decide)))) (pow_ne_zero 1 (h.nonzero 5 (by decide)))) (pow_ne_zero 1 (h.nonzero 6 (by decide)))) (pow_ne_zero 1 (h.nonzero 7 (by decide)))
theorem product0 (v N : K) :
    pointValue0 v N*(-TerminalFirstRecipes811.originalValue v N 1 67)=eval ![v,N,1] poly7/eval ![v,N,1] poly6 := by
  change (eval ![v,N,1] pointNumerator0/eval ![v,N,1] pointDenominator0)*(-(eval ![v,N,1] TerminalFirstRecipes811.originalNumerator67/eval ![v,N,1] TerminalFirstRecipes811.originalDenominator67))= _
  rw [← neg_div]
  rw [div_mul_div_comm]
  congr 1 <;>
    simp only [pointNumerator0,pointDenominator0,TerminalFirstRecipes811.originalNumerator67,
      TerminalFirstRecipes811.originalDenominator67,poly7,poly6,eval,
      Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_succ,Int.cast_ofNat,Int.cast_neg,Int.cast_one] <;> ring
theorem denominator0 (v N : K) :
    eval ![v,N,1] poly6*eval ![v,N,1] poly8=eval ![v,N,1] poly4 := by
  simp only [poly6,poly8,poly4,eval,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_succ,Int.cast_ofNat,Int.cast_neg,Int.cast_one] <;> ring
theorem numerator0 (v N : K) :
    eval ![v,N,1] poly7*eval ![v,N,1] poly8=eval ![v,N,1] poly5 := by
  simp only [poly7,poly8,poly5,eval,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_succ,Int.cast_ofNat,Int.cast_neg,Int.cast_one] <;> ring
theorem target_denominator (v N : K) :
    eval ![v,N,1] targetDenominator1*eval ![v,N,1] poly8=eval ![v,N,1] poly4 := by
  simp only [targetDenominator1,poly8,poly4,eval,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_succ,Int.cast_ofNat,Int.cast_neg,Int.cast_one] <;> ring
theorem target_numerator (v N : K) :
    eval ![v,N,1] targetNumerator1*eval ![v,N,1] poly8=eval ![v,N,1] poly5 := by
  simp only [targetNumerator1,poly8,poly5,eval,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_succ,Int.cast_ofNat,Int.cast_neg,Int.cast_one] <;> ring
theorem cleared_sum (v N : K) :
    eval ![v,N,1] poly5=eval ![v,N,1] poly5 := by
  simp only [poly5,eval,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_succ,Int.cast_ofNat,Int.cast_neg,Int.cast_one] <;> ring
theorem fraction_binding (v N : K) (h : Regular v N 1) :
    pointValue0 v N*(-TerminalFirstRecipes811.originalValue v N 1 67)=targetValue1 v N := by
  have hD := regular4 v N h
  rw [product0]
  have hf0 : eval ![v,N,1] poly7/eval ![v,N,1] poly6=
      eval ![v,N,1] poly5/eval ![v,N,1] poly4 := by
    rw [FirstFluxCommonDenominator.fraction _ _ _ _ (regular6 v N h) hD (denominator0 v N),numerator0]
  have ht : targetValue1 v N=eval ![v,N,1] poly5/eval ![v,N,1] poly4 := by
    unfold targetValue1
    rw [FirstFluxCommonDenominator.fraction _ _ _ _ (target_regular1 v N h) hD (target_denominator v N),target_numerator]
  rw [hf0,ht]
  all_goals simp only [← add_div]
  all_goals rw [cleared_sum]
#print axioms fraction_binding
end
end JonesRec.Holonomic.TerminalOriginalScalar811.F1

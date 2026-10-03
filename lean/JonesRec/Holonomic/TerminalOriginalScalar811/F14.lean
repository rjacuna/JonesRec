import JonesRec.Holonomic.TerminalOriginalScalar811.Denominators
import JonesRec.Holonomic.TerminalOriginalScalar811.CommonData
import JonesRec.Holonomic.FirstFluxCommonDenominator

namespace JonesRec.Holonomic.TerminalOriginalScalar811.F14
open Recon.PolynomialCircuit TerminalFirstRecipes811
open scoped Matrix BigOperators
noncomputable section
variable {K : Type*} [Field K]
set_option maxHeartbeats 3000000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false
open Data Denominators CommonData
theorem regular48 (v N : K) (h : Regular v N 1) :
    eval ![v,N,1] poly48≠0 := by
  have hb : eval ![v,N,1] poly48=CommonData.denominatorProduct48 v N := by
    simp [poly48,CommonData.denominatorProduct48,TerminalFirstGuards811.factor_binding,eval] <;> ring
  rw [hb]
  unfold CommonData.denominatorProduct48
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1 : K) ≠ 0)) (pow_ne_zero 1 (h.nonzero 5 (by decide)))) (pow_ne_zero 1 (h.nonzero 6 (by decide)))) (pow_ne_zero 1 (h.nonzero 7 (by decide)))) (pow_ne_zero 1 (h.nonzero 2 (by decide)))) (pow_ne_zero 1 (h.nonzero 17 (by decide)))) (pow_ne_zero 1 (h.nonzero 18 (by decide)))
theorem regular50 (v N : K) (h : Regular v N 1) :
    eval ![v,N,1] poly50≠0 := by
  have hb : eval ![v,N,1] poly50=CommonData.denominatorProduct50 v N := by
    simp [poly50,CommonData.denominatorProduct50,TerminalFirstGuards811.factor_binding,eval] <;> ring
  rw [hb]
  unfold CommonData.denominatorProduct50
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) (pow_ne_zero 1 (h.nonzero 5 (by decide)))) (pow_ne_zero 1 (h.nonzero 6 (by decide)))) (pow_ne_zero 1 (h.nonzero 7 (by decide)))) (pow_ne_zero 1 (h.nonzero 2 (by decide)))) (pow_ne_zero 1 (h.nonzero 17 (by decide)))) (pow_ne_zero 1 (h.nonzero 18 (by decide)))
theorem product0 (v N : K) :
    pointValue4 v N*(-TerminalFirstRecipes811.originalValue v N 1 70)=eval ![v,N,1] poly49/eval ![v,N,1] poly50 := by
  change (eval ![v,N,1] pointNumerator4/eval ![v,N,1] pointDenominator4)*(-(eval ![v,N,1] TerminalFirstRecipes811.originalNumerator70/eval ![v,N,1] TerminalFirstRecipes811.originalDenominator70))= _
  rw [← neg_div]
  rw [div_mul_div_comm]
  congr 1 <;>
    simp only [pointNumerator4,pointDenominator4,TerminalFirstRecipes811.originalNumerator70,
      TerminalFirstRecipes811.originalDenominator70,poly49,poly50,eval,
      Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_succ,Int.cast_ofNat,Int.cast_neg,Int.cast_one] <;> ring
theorem denominator0 (v N : K) :
    eval ![v,N,1] poly50*eval ![v,N,1] poly8=eval ![v,N,1] poly48 := by
  simp only [poly50,poly8,poly48,eval,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_succ,Int.cast_ofNat,Int.cast_neg,Int.cast_one] <;> ring
theorem numerator0 (v N : K) :
    eval ![v,N,1] poly49*eval ![v,N,1] poly8=eval ![v,N,1] poly51 := by
  simp only [poly49,poly8,poly51,eval,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_succ,Int.cast_ofNat,Int.cast_neg,Int.cast_one] <;> ring
theorem target_denominator (v N : K) :
    eval ![v,N,1] targetDenominator14*eval ![v,N,1] poly2=eval ![v,N,1] poly48 := by
  simp only [targetDenominator14,poly2,poly48,eval,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_succ,Int.cast_ofNat,Int.cast_neg,Int.cast_one] <;> ring
theorem target_numerator (v N : K) :
    eval ![v,N,1] targetNumerator14*eval ![v,N,1] poly2=eval ![v,N,1] poly51 := by
  simp only [targetNumerator14,poly2,poly51,eval,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_succ,Int.cast_ofNat,Int.cast_neg,Int.cast_one] <;> ring
theorem cleared_sum (v N : K) :
    eval ![v,N,1] poly51=eval ![v,N,1] poly51 := by
  simp only [poly51,eval,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_succ,Int.cast_ofNat,Int.cast_neg,Int.cast_one] <;> ring
theorem fraction_binding (v N : K) (h : Regular v N 1) :
    pointValue4 v N*(-TerminalFirstRecipes811.originalValue v N 1 70)=targetValue14 v N := by
  have hD := regular48 v N h
  rw [product0]
  have hf0 : eval ![v,N,1] poly49/eval ![v,N,1] poly50=
      eval ![v,N,1] poly51/eval ![v,N,1] poly48 := by
    rw [FirstFluxCommonDenominator.fraction _ _ _ _ (regular50 v N h) hD (denominator0 v N),numerator0]
  have ht : targetValue14 v N=eval ![v,N,1] poly51/eval ![v,N,1] poly48 := by
    unfold targetValue14
    rw [FirstFluxCommonDenominator.fraction _ _ _ _ (target_regular14 v N h) hD (target_denominator v N),target_numerator]
  rw [hf0,ht]
  all_goals simp only [← add_div]
  all_goals rw [cleared_sum]
#print axioms fraction_binding
end
end JonesRec.Holonomic.TerminalOriginalScalar811.F14

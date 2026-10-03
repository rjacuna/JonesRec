import JonesRec.Holonomic.TerminalOriginalScalar811.Denominators
import JonesRec.Holonomic.TerminalOriginalScalar811.CommonData
import JonesRec.Holonomic.FirstFluxCommonDenominator

namespace JonesRec.Holonomic.TerminalOriginalScalar811.F7
open Recon.PolynomialCircuit TerminalFirstRecipes811
open scoped Matrix BigOperators
noncomputable section
variable {K : Type*} [Field K]
set_option maxHeartbeats 3000000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false
open Data Denominators CommonData
theorem regular28 (v N : K) (h : Regular v N 1) :
    eval ![v,N,1] poly28≠0 := by
  have hb : eval ![v,N,1] poly28=CommonData.denominatorProduct28 v N := by
    simp [poly28,CommonData.denominatorProduct28,TerminalFirstGuards811.factor_binding,eval] <;> ring
  rw [hb]
  unfold CommonData.denominatorProduct28
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1 : K) ≠ 0)) (pow_ne_zero 2 (h.nonzero 16 (by decide)))) (pow_ne_zero 1 (h.nonzero 3 (by decide)))) (pow_ne_zero 1 (h.nonzero 5 (by decide)))) (pow_ne_zero 1 (h.nonzero 6 (by decide)))) (pow_ne_zero 1 (h.nonzero 7 (by decide)))) (pow_ne_zero 1 (h.nonzero 17 (by decide)))) (pow_ne_zero 1 (h.nonzero 18 (by decide)))
theorem regular30 (v N : K) (h : Regular v N 1) :
    eval ![v,N,1] poly30≠0 := by
  have hb : eval ![v,N,1] poly30=CommonData.denominatorProduct30 v N := by
    simp [poly30,CommonData.denominatorProduct30,TerminalFirstGuards811.factor_binding,eval] <;> ring
  rw [hb]
  unfold CommonData.denominatorProduct30
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) (pow_ne_zero 2 (h.nonzero 16 (by decide)))) (pow_ne_zero 1 (h.nonzero 3 (by decide)))) (pow_ne_zero 1 (h.nonzero 5 (by decide)))) (pow_ne_zero 1 (h.nonzero 6 (by decide)))) (pow_ne_zero 1 (h.nonzero 7 (by decide)))) (pow_ne_zero 1 (h.nonzero 17 (by decide)))) (pow_ne_zero 1 (h.nonzero 18 (by decide)))
theorem product0 (v N : K) :
    pointValue1 v N*(-TerminalFirstRecipes811.originalValue v N 1 67)=eval ![v,N,1] poly29/eval ![v,N,1] poly30 := by
  change (eval ![v,N,1] pointNumerator1/eval ![v,N,1] pointDenominator1)*(-(eval ![v,N,1] TerminalFirstRecipes811.originalNumerator67/eval ![v,N,1] TerminalFirstRecipes811.originalDenominator67))= _
  rw [← neg_div]
  rw [div_mul_div_comm]
  congr 1 <;>
    simp only [pointNumerator1,pointDenominator1,TerminalFirstRecipes811.originalNumerator67,
      TerminalFirstRecipes811.originalDenominator67,poly29,poly30,eval,
      Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_succ,Int.cast_ofNat,Int.cast_neg,Int.cast_one] <;> ring
theorem denominator0 (v N : K) :
    eval ![v,N,1] poly30*eval ![v,N,1] poly8=eval ![v,N,1] poly28 := by
  simp only [poly30,poly8,poly28,eval,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_succ,Int.cast_ofNat,Int.cast_neg,Int.cast_one] <;> ring
theorem numerator0 (v N : K) :
    eval ![v,N,1] poly29*eval ![v,N,1] poly8=eval ![v,N,1] poly31 := by
  simp only [poly29,poly8,poly31,eval,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_succ,Int.cast_ofNat,Int.cast_neg,Int.cast_one] <;> ring
theorem target_denominator (v N : K) :
    eval ![v,N,1] targetDenominator7*eval ![v,N,1] poly13=eval ![v,N,1] poly28 := by
  simp only [targetDenominator7,poly13,poly28,eval,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_succ,Int.cast_ofNat,Int.cast_neg,Int.cast_one] <;> ring
theorem target_numerator (v N : K) :
    eval ![v,N,1] targetNumerator7*eval ![v,N,1] poly13=eval ![v,N,1] poly31 := by
  simp only [targetNumerator7,poly13,poly31,eval,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_succ,Int.cast_ofNat,Int.cast_neg,Int.cast_one] <;> ring
theorem cleared_sum (v N : K) :
    eval ![v,N,1] poly31=eval ![v,N,1] poly31 := by
  simp only [poly31,eval,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_succ,Int.cast_ofNat,Int.cast_neg,Int.cast_one] <;> ring
theorem fraction_binding (v N : K) (h : Regular v N 1) :
    pointValue1 v N*(-TerminalFirstRecipes811.originalValue v N 1 67)=targetValue7 v N := by
  have hD := regular28 v N h
  rw [product0]
  have hf0 : eval ![v,N,1] poly29/eval ![v,N,1] poly30=
      eval ![v,N,1] poly31/eval ![v,N,1] poly28 := by
    rw [FirstFluxCommonDenominator.fraction _ _ _ _ (regular30 v N h) hD (denominator0 v N),numerator0]
  have ht : targetValue7 v N=eval ![v,N,1] poly31/eval ![v,N,1] poly28 := by
    unfold targetValue7
    rw [FirstFluxCommonDenominator.fraction _ _ _ _ (target_regular7 v N h) hD (target_denominator v N),target_numerator]
  rw [hf0,ht]
  all_goals simp only [← add_div]
  all_goals rw [cleared_sum]
#print axioms fraction_binding
end
end JonesRec.Holonomic.TerminalOriginalScalar811.F7

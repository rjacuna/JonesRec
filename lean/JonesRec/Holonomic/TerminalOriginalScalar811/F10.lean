import JonesRec.Holonomic.TerminalOriginalScalar811.Denominators
import JonesRec.Holonomic.TerminalOriginalScalar811.CommonData
import JonesRec.Holonomic.FirstFluxCommonDenominator

namespace JonesRec.Holonomic.TerminalOriginalScalar811.F10
open Recon.PolynomialCircuit TerminalFirstRecipes811
open scoped Matrix BigOperators
noncomputable section
variable {K : Type*} [Field K]
set_option maxHeartbeats 3000000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false
open Data Denominators CommonData
theorem regular40 (v N : K) (h : Regular v N 1) :
    eval ![v,N,1] poly40≠0 := by
  have hb : eval ![v,N,1] poly40=CommonData.denominatorProduct40 v N := by
    simp [poly40,CommonData.denominatorProduct40,TerminalFirstGuards811.factor_binding,eval] <;> ring
  rw [hb]
  unfold CommonData.denominatorProduct40
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1 : K) ≠ 0)) (pow_ne_zero 1 (h.nonzero 5 (by decide)))) (pow_ne_zero 1 (h.nonzero 6 (by decide)))) (pow_ne_zero 1 (h.nonzero 7 (by decide)))) (pow_ne_zero 1 (h.nonzero 2 (by decide)))
theorem product0 (v N : K) :
    pointValue0 v N*(-TerminalFirstRecipes811.originalValue v N 1 70)=eval ![v,N,1] poly42/eval ![v,N,1] poly40 := by
  change (eval ![v,N,1] pointNumerator0/eval ![v,N,1] pointDenominator0)*(-(eval ![v,N,1] TerminalFirstRecipes811.originalNumerator70/eval ![v,N,1] TerminalFirstRecipes811.originalDenominator70))= _
  rw [← neg_div]
  rw [div_mul_div_comm]
  congr 1 <;>
    simp only [pointNumerator0,pointDenominator0,TerminalFirstRecipes811.originalNumerator70,
      TerminalFirstRecipes811.originalDenominator70,poly42,poly40,eval,
      Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_succ,Int.cast_ofNat,Int.cast_neg,Int.cast_one] <;> ring
theorem denominator0 (v N : K) :
    eval ![v,N,1] poly40*eval ![v,N,1] poly1=eval ![v,N,1] poly40 := by
  simp only [poly40,poly1,poly40,eval,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_succ,Int.cast_ofNat,Int.cast_neg,Int.cast_one] <;> ring
theorem numerator0 (v N : K) :
    eval ![v,N,1] poly42*eval ![v,N,1] poly1=eval ![v,N,1] poly42 := by
  simp only [poly42,poly1,poly42,eval,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_succ,Int.cast_ofNat,Int.cast_neg,Int.cast_one] <;> ring
theorem target_denominator (v N : K) :
    eval ![v,N,1] targetDenominator10*eval ![v,N,1] poly1=eval ![v,N,1] poly40 := by
  simp only [targetDenominator10,poly1,poly40,eval,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_succ,Int.cast_ofNat,Int.cast_neg,Int.cast_one] <;> ring
theorem target_numerator (v N : K) :
    eval ![v,N,1] targetNumerator10*eval ![v,N,1] poly1=eval ![v,N,1] poly42 := by
  simp only [targetNumerator10,poly1,poly42,eval,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_succ,Int.cast_ofNat,Int.cast_neg,Int.cast_one] <;> ring
theorem cleared_sum (v N : K) :
    eval ![v,N,1] poly42=eval ![v,N,1] poly42 := by
  simp only [poly42,eval,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_succ,Int.cast_ofNat,Int.cast_neg,Int.cast_one] <;> ring
theorem fraction_binding (v N : K) (h : Regular v N 1) :
    pointValue0 v N*(-TerminalFirstRecipes811.originalValue v N 1 70)=targetValue10 v N := by
  have hD := regular40 v N h
  rw [product0]
  have hf0 : eval ![v,N,1] poly42/eval ![v,N,1] poly40=
      eval ![v,N,1] poly42/eval ![v,N,1] poly40 := by
    rw [FirstFluxCommonDenominator.fraction _ _ _ _ (regular40 v N h) hD (denominator0 v N),numerator0]
  have ht : targetValue10 v N=eval ![v,N,1] poly42/eval ![v,N,1] poly40 := by
    unfold targetValue10
    rw [FirstFluxCommonDenominator.fraction _ _ _ _ (target_regular10 v N h) hD (target_denominator v N),target_numerator]
  rw [hf0,ht]
  all_goals simp only [← add_div]
  all_goals rw [cleared_sum]
#print axioms fraction_binding
end
end JonesRec.Holonomic.TerminalOriginalScalar811.F10

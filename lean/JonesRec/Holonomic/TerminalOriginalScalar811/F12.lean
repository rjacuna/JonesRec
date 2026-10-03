import JonesRec.Holonomic.TerminalOriginalScalar811.Denominators
import JonesRec.Holonomic.TerminalOriginalScalar811.CommonData
import JonesRec.Holonomic.FirstFluxCommonDenominator

namespace JonesRec.Holonomic.TerminalOriginalScalar811.F12
open Recon.PolynomialCircuit TerminalFirstRecipes811
open scoped Matrix BigOperators
noncomputable section
variable {K : Type*} [Field K]
set_option maxHeartbeats 3000000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false
open Data Denominators CommonData
theorem regular44 (v N : K) (h : Regular v N 1) :
    eval ![v,N,1] poly44≠0 := by
  have hb : eval ![v,N,1] poly44=CommonData.denominatorProduct44 v N := by
    simp [poly44,CommonData.denominatorProduct44,TerminalFirstGuards811.factor_binding,eval] <;> ring
  rw [hb]
  unfold CommonData.denominatorProduct44
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1 : K) ≠ 0)) (pow_ne_zero 2 (h.nonzero 16 (by decide)))) (pow_ne_zero 1 (h.nonzero 7 (by decide)))) (pow_ne_zero 1 (h.nonzero 17 (by decide)))) (pow_ne_zero 1 (h.nonzero 18 (by decide)))
theorem product0 (v N : K) :
    pointValue4 v N*(-TerminalFirstRecipes811.originalValue v N 1 69)=eval ![v,N,1] poly46/eval ![v,N,1] poly44 := by
  change (eval ![v,N,1] pointNumerator4/eval ![v,N,1] pointDenominator4)*(-(eval ![v,N,1] TerminalFirstRecipes811.originalNumerator69/eval ![v,N,1] TerminalFirstRecipes811.originalDenominator69))= _
  rw [← neg_div]
  rw [div_mul_div_comm]
  congr 1 <;>
    simp only [pointNumerator4,pointDenominator4,TerminalFirstRecipes811.originalNumerator69,
      TerminalFirstRecipes811.originalDenominator69,poly46,poly44,eval,
      Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_succ,Int.cast_ofNat,Int.cast_neg,Int.cast_one] <;> ring
theorem denominator0 (v N : K) :
    eval ![v,N,1] poly44*eval ![v,N,1] poly1=eval ![v,N,1] poly44 := by
  simp only [poly44,poly1,poly44,eval,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_succ,Int.cast_ofNat,Int.cast_neg,Int.cast_one] <;> ring
theorem numerator0 (v N : K) :
    eval ![v,N,1] poly46*eval ![v,N,1] poly1=eval ![v,N,1] poly46 := by
  simp only [poly46,poly1,poly46,eval,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_succ,Int.cast_ofNat,Int.cast_neg,Int.cast_one] <;> ring
theorem target_denominator (v N : K) :
    eval ![v,N,1] targetDenominator12*eval ![v,N,1] poly45=eval ![v,N,1] poly44 := by
  simp only [targetDenominator12,poly45,poly44,eval,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_succ,Int.cast_ofNat,Int.cast_neg,Int.cast_one] <;> ring
theorem target_numerator (v N : K) :
    eval ![v,N,1] targetNumerator12*eval ![v,N,1] poly45=eval ![v,N,1] poly46 := by
  simp only [targetNumerator12,poly45,poly46,eval,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_succ,Int.cast_ofNat,Int.cast_neg,Int.cast_one] <;> ring
theorem cleared_sum (v N : K) :
    eval ![v,N,1] poly46=eval ![v,N,1] poly46 := by
  simp only [poly46,eval,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_succ,Int.cast_ofNat,Int.cast_neg,Int.cast_one] <;> ring
theorem fraction_binding (v N : K) (h : Regular v N 1) :
    pointValue4 v N*(-TerminalFirstRecipes811.originalValue v N 1 69)=targetValue12 v N := by
  have hD := regular44 v N h
  rw [product0]
  have hf0 : eval ![v,N,1] poly46/eval ![v,N,1] poly44=
      eval ![v,N,1] poly46/eval ![v,N,1] poly44 := by
    rw [FirstFluxCommonDenominator.fraction _ _ _ _ (regular44 v N h) hD (denominator0 v N),numerator0]
  have ht : targetValue12 v N=eval ![v,N,1] poly46/eval ![v,N,1] poly44 := by
    unfold targetValue12
    rw [FirstFluxCommonDenominator.fraction _ _ _ _ (target_regular12 v N h) hD (target_denominator v N),target_numerator]
  rw [hf0,ht]
  all_goals simp only [← add_div]
  all_goals rw [cleared_sum]
#print axioms fraction_binding
end
end JonesRec.Holonomic.TerminalOriginalScalar811.F12

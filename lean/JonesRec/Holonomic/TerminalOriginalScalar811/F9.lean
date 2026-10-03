import JonesRec.Holonomic.TerminalOriginalScalar811.Denominators
import JonesRec.Holonomic.TerminalOriginalScalar811.CommonData
import JonesRec.Holonomic.FirstFluxCommonDenominator

namespace JonesRec.Holonomic.TerminalOriginalScalar811.F9
open Recon.PolynomialCircuit TerminalFirstRecipes811
open scoped Matrix BigOperators
noncomputable section
variable {K : Type*} [Field K]
set_option maxHeartbeats 3000000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false
open Data Denominators CommonData
theorem regular36 (v N : K) (h : Regular v N 1) :
    eval ![v,N,1] poly36≠0 := by
  have hb : eval ![v,N,1] poly36=CommonData.denominatorProduct36 v N := by
    simp [poly36,CommonData.denominatorProduct36,TerminalFirstGuards811.factor_binding,eval] <;> ring
  rw [hb]
  unfold CommonData.denominatorProduct36
  exact mul_ne_zero (mul_ne_zero ((by norm_num : (1 : K) ≠ 0)) (pow_ne_zero 2 (h.nonzero 16 (by decide)))) (pow_ne_zero 1 (h.nonzero 7 (by decide)))
theorem regular38 (v N : K) (h : Regular v N 1) :
    eval ![v,N,1] poly38≠0 := by
  have hb : eval ![v,N,1] poly38=CommonData.denominatorProduct38 v N := by
    simp [poly38,CommonData.denominatorProduct38,TerminalFirstGuards811.factor_binding,eval] <;> ring
  rw [hb]
  unfold CommonData.denominatorProduct38
  exact mul_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) (pow_ne_zero 2 (h.nonzero 16 (by decide)))) (pow_ne_zero 1 (h.nonzero 7 (by decide)))
theorem product0 (v N : K) :
    pointValue0 v N*(-TerminalFirstRecipes811.originalValue v N 1 69)=eval ![v,N,1] poly39/eval ![v,N,1] poly38 := by
  change (eval ![v,N,1] pointNumerator0/eval ![v,N,1] pointDenominator0)*(-(eval ![v,N,1] TerminalFirstRecipes811.originalNumerator69/eval ![v,N,1] TerminalFirstRecipes811.originalDenominator69))= _
  rw [← neg_div]
  rw [div_mul_div_comm]
  congr 1 <;>
    simp only [pointNumerator0,pointDenominator0,TerminalFirstRecipes811.originalNumerator69,
      TerminalFirstRecipes811.originalDenominator69,poly39,poly38,eval,
      Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_succ,Int.cast_ofNat,Int.cast_neg,Int.cast_one] <;> ring
theorem denominator0 (v N : K) :
    eval ![v,N,1] poly38*eval ![v,N,1] poly8=eval ![v,N,1] poly36 := by
  simp only [poly38,poly8,poly36,eval,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_succ,Int.cast_ofNat,Int.cast_neg,Int.cast_one] <;> ring
theorem numerator0 (v N : K) :
    eval ![v,N,1] poly39*eval ![v,N,1] poly8=eval ![v,N,1] poly37 := by
  simp only [poly39,poly8,poly37,eval,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_succ,Int.cast_ofNat,Int.cast_neg,Int.cast_one] <;> ring
theorem target_denominator (v N : K) :
    eval ![v,N,1] targetDenominator9*eval ![v,N,1] poly8=eval ![v,N,1] poly36 := by
  simp only [targetDenominator9,poly8,poly36,eval,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_succ,Int.cast_ofNat,Int.cast_neg,Int.cast_one] <;> ring
theorem target_numerator (v N : K) :
    eval ![v,N,1] targetNumerator9*eval ![v,N,1] poly8=eval ![v,N,1] poly37 := by
  simp only [targetNumerator9,poly8,poly37,eval,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_succ,Int.cast_ofNat,Int.cast_neg,Int.cast_one] <;> ring
theorem cleared_sum (v N : K) :
    eval ![v,N,1] poly37=eval ![v,N,1] poly37 := by
  simp only [poly37,eval,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_succ,Int.cast_ofNat,Int.cast_neg,Int.cast_one] <;> ring
theorem fraction_binding (v N : K) (h : Regular v N 1) :
    pointValue0 v N*(-TerminalFirstRecipes811.originalValue v N 1 69)=targetValue9 v N := by
  have hD := regular36 v N h
  rw [product0]
  have hf0 : eval ![v,N,1] poly39/eval ![v,N,1] poly38=
      eval ![v,N,1] poly37/eval ![v,N,1] poly36 := by
    rw [FirstFluxCommonDenominator.fraction _ _ _ _ (regular38 v N h) hD (denominator0 v N),numerator0]
  have ht : targetValue9 v N=eval ![v,N,1] poly37/eval ![v,N,1] poly36 := by
    unfold targetValue9
    rw [FirstFluxCommonDenominator.fraction _ _ _ _ (target_regular9 v N h) hD (target_denominator v N),target_numerator]
  rw [hf0,ht]
  all_goals simp only [← add_div]
  all_goals rw [cleared_sum]
#print axioms fraction_binding
end
end JonesRec.Holonomic.TerminalOriginalScalar811.F9

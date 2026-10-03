import JonesRec.Holonomic.TerminalOriginalScalar811.Denominators
import JonesRec.Holonomic.TerminalOriginalScalar811.CommonData
import JonesRec.Holonomic.FirstFluxCommonDenominator

namespace JonesRec.Holonomic.TerminalOriginalScalar811.F5
open Recon.PolynomialCircuit TerminalFirstRecipes811
open scoped Matrix BigOperators
noncomputable section
variable {K : Type*} [Field K]
set_option maxHeartbeats 3000000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false
open Data Denominators CommonData
theorem regular22 (v N : K) (h : Regular v N 1) :
    eval ![v,N,1] poly22≠0 := by
  have hb : eval ![v,N,1] poly22=CommonData.denominatorProduct22 v N := by
    simp [poly22,CommonData.denominatorProduct22,TerminalFirstGuards811.factor_binding,eval] <;> ring
  rw [hb]
  unfold CommonData.denominatorProduct22
  exact mul_ne_zero (mul_ne_zero ((by norm_num : (1 : K) ≠ 0)) (pow_ne_zero 1 (h.nonzero 5 (by decide)))) (pow_ne_zero 1 (h.nonzero 6 (by decide)))
theorem regular24 (v N : K) (h : Regular v N 1) :
    eval ![v,N,1] poly24≠0 := by
  have hb : eval ![v,N,1] poly24=CommonData.denominatorProduct24 v N := by
    simp [poly24,CommonData.denominatorProduct24,TerminalFirstGuards811.factor_binding,eval] <;> ring
  rw [hb]
  unfold CommonData.denominatorProduct24
  exact mul_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) (pow_ne_zero 1 (h.nonzero 5 (by decide)))) (pow_ne_zero 1 (h.nonzero 6 (by decide)))
theorem product0 (v N : K) :
    pointValue3 v N*TerminalFirstRecipes811.originalValue v N 1 64=eval ![v,N,1] poly23/eval ![v,N,1] poly24 := by
  change (eval ![v,N,1] pointNumerator3/eval ![v,N,1] pointDenominator3)*((eval ![v,N,1] TerminalFirstRecipes811.originalNumerator64/eval ![v,N,1] TerminalFirstRecipes811.originalDenominator64))= _
  rw [div_mul_div_comm]
  congr 1 <;>
    simp only [pointNumerator3,pointDenominator3,TerminalFirstRecipes811.originalNumerator64,
      TerminalFirstRecipes811.originalDenominator64,poly23,poly24,eval,
      Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_succ,Int.cast_ofNat,Int.cast_neg,Int.cast_one] <;> ring
theorem denominator0 (v N : K) :
    eval ![v,N,1] poly24*eval ![v,N,1] poly8=eval ![v,N,1] poly22 := by
  simp only [poly24,poly8,poly22,eval,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_succ,Int.cast_ofNat,Int.cast_neg,Int.cast_one] <;> ring
theorem numerator0 (v N : K) :
    eval ![v,N,1] poly23*eval ![v,N,1] poly8=eval ![v,N,1] poly25 := by
  simp only [poly23,poly8,poly25,eval,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_succ,Int.cast_ofNat,Int.cast_neg,Int.cast_one] <;> ring
theorem target_denominator (v N : K) :
    eval ![v,N,1] targetDenominator5*eval ![v,N,1] poly8=eval ![v,N,1] poly22 := by
  simp only [targetDenominator5,poly8,poly22,eval,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_succ,Int.cast_ofNat,Int.cast_neg,Int.cast_one] <;> ring
theorem target_numerator (v N : K) :
    eval ![v,N,1] targetNumerator5*eval ![v,N,1] poly8=eval ![v,N,1] poly25 := by
  simp only [targetNumerator5,poly8,poly25,eval,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_succ,Int.cast_ofNat,Int.cast_neg,Int.cast_one] <;> ring
theorem cleared_sum (v N : K) :
    eval ![v,N,1] poly25=eval ![v,N,1] poly25 := by
  simp only [poly25,eval,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_succ,Int.cast_ofNat,Int.cast_neg,Int.cast_one] <;> ring
theorem fraction_binding (v N : K) (h : Regular v N 1) :
    pointValue3 v N*TerminalFirstRecipes811.originalValue v N 1 64=targetValue5 v N := by
  have hD := regular22 v N h
  rw [product0]
  have hf0 : eval ![v,N,1] poly23/eval ![v,N,1] poly24=
      eval ![v,N,1] poly25/eval ![v,N,1] poly22 := by
    rw [FirstFluxCommonDenominator.fraction _ _ _ _ (regular24 v N h) hD (denominator0 v N),numerator0]
  have ht : targetValue5 v N=eval ![v,N,1] poly25/eval ![v,N,1] poly22 := by
    unfold targetValue5
    rw [FirstFluxCommonDenominator.fraction _ _ _ _ (target_regular5 v N h) hD (target_denominator v N),target_numerator]
  rw [hf0,ht]
  all_goals simp only [← add_div]
  all_goals rw [cleared_sum]
#print axioms fraction_binding
end
end JonesRec.Holonomic.TerminalOriginalScalar811.F5

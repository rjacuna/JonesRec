import JonesRec.Holonomic.TerminalOriginalScalar811.Denominators
import JonesRec.Holonomic.TerminalOriginalScalar811.CommonData
import JonesRec.Holonomic.FirstFluxCommonDenominator

namespace JonesRec.Holonomic.TerminalOriginalScalar811.F3
open Recon.PolynomialCircuit TerminalFirstRecipes811
open scoped Matrix BigOperators
noncomputable section
variable {K : Type*} [Field K]
set_option maxHeartbeats 3000000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false
open Data Denominators CommonData
theorem regular1 (v N : K) (h : Regular v N 1) :
    eval ![v,N,1] poly1≠0 := by
  have hb : eval ![v,N,1] poly1=CommonData.denominatorProduct1 v N := by
    simp [poly1,CommonData.denominatorProduct1,TerminalFirstGuards811.factor_binding,eval] <;> ring
  rw [hb]
  unfold CommonData.denominatorProduct1
  exact (by norm_num : (1 : K) ≠ 0)
theorem product0 (v N : K) :
    pointValue0 v N*TerminalFirstRecipes811.originalValue v N 1 64=eval ![v,N,1] poly1/eval ![v,N,1] poly1 := by
  change (eval ![v,N,1] pointNumerator0/eval ![v,N,1] pointDenominator0)*((eval ![v,N,1] TerminalFirstRecipes811.originalNumerator64/eval ![v,N,1] TerminalFirstRecipes811.originalDenominator64))= _
  rw [div_mul_div_comm]
  congr 1 <;>
    simp only [pointNumerator0,pointDenominator0,TerminalFirstRecipes811.originalNumerator64,
      TerminalFirstRecipes811.originalDenominator64,poly1,poly1,eval,
      Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_succ,Int.cast_ofNat,Int.cast_neg,Int.cast_one] <;> ring
theorem denominator0 (v N : K) :
    eval ![v,N,1] poly1*eval ![v,N,1] poly1=eval ![v,N,1] poly1 := by
  simp only [poly1,poly1,poly1,eval,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_succ,Int.cast_ofNat,Int.cast_neg,Int.cast_one] <;> ring
theorem numerator0 (v N : K) :
    eval ![v,N,1] poly1*eval ![v,N,1] poly1=eval ![v,N,1] poly1 := by
  simp only [poly1,poly1,poly1,eval,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_succ,Int.cast_ofNat,Int.cast_neg,Int.cast_one] <;> ring
theorem target_denominator (v N : K) :
    eval ![v,N,1] targetDenominator3*eval ![v,N,1] poly1=eval ![v,N,1] poly1 := by
  simp only [targetDenominator3,poly1,poly1,eval,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_succ,Int.cast_ofNat,Int.cast_neg,Int.cast_one] <;> ring
theorem target_numerator (v N : K) :
    eval ![v,N,1] targetNumerator3*eval ![v,N,1] poly1=eval ![v,N,1] poly1 := by
  simp only [targetNumerator3,poly1,poly1,eval,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_succ,Int.cast_ofNat,Int.cast_neg,Int.cast_one] <;> ring
theorem cleared_sum (v N : K) :
    eval ![v,N,1] poly1=eval ![v,N,1] poly1 := by
  simp only [poly1,eval,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_succ,Int.cast_ofNat,Int.cast_neg,Int.cast_one] <;> ring
theorem fraction_binding (v N : K) (h : Regular v N 1) :
    pointValue0 v N*TerminalFirstRecipes811.originalValue v N 1 64=targetValue3 v N := by
  have hD := regular1 v N h
  rw [product0]
  have hf0 : eval ![v,N,1] poly1/eval ![v,N,1] poly1=
      eval ![v,N,1] poly1/eval ![v,N,1] poly1 := by
    rw [FirstFluxCommonDenominator.fraction _ _ _ _ (regular1 v N h) hD (denominator0 v N),numerator0]
  have ht : targetValue3 v N=eval ![v,N,1] poly1/eval ![v,N,1] poly1 := by
    unfold targetValue3
    rw [FirstFluxCommonDenominator.fraction _ _ _ _ (target_regular3 v N h) hD (target_denominator v N),target_numerator]
  rw [hf0,ht]
  all_goals simp only [← add_div]
  all_goals rw [cleared_sum]
#print axioms fraction_binding
end
end JonesRec.Holonomic.TerminalOriginalScalar811.F3

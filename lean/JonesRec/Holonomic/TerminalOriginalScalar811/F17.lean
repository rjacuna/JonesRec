import JonesRec.Holonomic.TerminalOriginalScalar811.Denominators
import JonesRec.Holonomic.TerminalOriginalScalar811.CommonData
import JonesRec.Holonomic.FirstFluxCommonDenominator

namespace JonesRec.Holonomic.TerminalOriginalScalar811.F17
open Recon.PolynomialCircuit TerminalFirstRecipes811
open scoped Matrix BigOperators
noncomputable section
variable {K : Type*} [Field K]
set_option maxHeartbeats 3000000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false
open Data Denominators CommonData
theorem regular66 (v N : K) (h : Regular v N 1) :
    eval ![v,N,1] poly66≠0 := by
  have hb : eval ![v,N,1] poly66=CommonData.denominatorProduct66 v N := by
    simp [poly66,CommonData.denominatorProduct66,TerminalFirstGuards811.factor_binding,eval] <;> ring
  rw [hb]
  unfold CommonData.denominatorProduct66
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1 : K) ≠ 0)) (pow_ne_zero 2 (h.nonzero 15 (by decide)))) (pow_ne_zero 1 (h.nonzero 5 (by decide)))) (pow_ne_zero 1 (h.nonzero 6 (by decide)))) (pow_ne_zero 1 (h.nonzero 7 (by decide)))) (pow_ne_zero 1 (h.nonzero 2 (by decide)))) (pow_ne_zero 1 (h.nonzero 17 (by decide)))) (pow_ne_zero 1 (h.nonzero 18 (by decide)))) (pow_ne_zero 1 (h.nonzero 12 (by decide)))) (pow_ne_zero 1 (h.nonzero 13 (by decide)))
theorem regular68 (v N : K) (h : Regular v N 1) :
    eval ![v,N,1] poly68≠0 := by
  have hb : eval ![v,N,1] poly68=CommonData.denominatorProduct68 v N := by
    simp [poly68,CommonData.denominatorProduct68,TerminalFirstGuards811.factor_binding,eval] <;> ring
  rw [hb]
  unfold CommonData.denominatorProduct68
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) (pow_ne_zero 2 (h.nonzero 15 (by decide)))) (pow_ne_zero 1 (h.nonzero 5 (by decide)))) (pow_ne_zero 1 (h.nonzero 6 (by decide)))) (pow_ne_zero 1 (h.nonzero 7 (by decide)))) (pow_ne_zero 1 (h.nonzero 2 (by decide)))) (pow_ne_zero 1 (h.nonzero 17 (by decide)))) (pow_ne_zero 1 (h.nonzero 18 (by decide)))) (pow_ne_zero 1 (h.nonzero 12 (by decide)))) (pow_ne_zero 1 (h.nonzero 13 (by decide)))
theorem product0 (v N : K) :
    pointValue7 v N*(-TerminalFirstRecipes811.originalValue v N 1 70)=eval ![v,N,1] poly67/eval ![v,N,1] poly68 := by
  change (eval ![v,N,1] pointNumerator7/eval ![v,N,1] pointDenominator7)*(-(eval ![v,N,1] TerminalFirstRecipes811.originalNumerator70/eval ![v,N,1] TerminalFirstRecipes811.originalDenominator70))= _
  rw [← neg_div]
  rw [div_mul_div_comm]
  congr 1 <;>
    simp only [pointNumerator7,pointDenominator7,TerminalFirstRecipes811.originalNumerator70,
      TerminalFirstRecipes811.originalDenominator70,poly67,poly68,eval,
      Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_succ,Int.cast_ofNat,Int.cast_neg,Int.cast_one] <;> ring
theorem denominator0 (v N : K) :
    eval ![v,N,1] poly68*eval ![v,N,1] poly8=eval ![v,N,1] poly66 := by
  simp only [poly68,poly8,poly66,eval,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_succ,Int.cast_ofNat,Int.cast_neg,Int.cast_one] <;> ring
theorem numerator0 (v N : K) :
    eval ![v,N,1] poly67*eval ![v,N,1] poly8=eval ![v,N,1] poly69 := by
  simp only [poly67,poly8,poly69,eval,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_succ,Int.cast_ofNat,Int.cast_neg,Int.cast_one] <;> ring
theorem target_denominator (v N : K) :
    eval ![v,N,1] targetDenominator17*eval ![v,N,1] poly72=eval ![v,N,1] poly66 := by
  simp only [targetDenominator17,poly72,poly66,eval,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_succ,Int.cast_ofNat,Int.cast_neg,Int.cast_one] <;> ring
theorem target_numerator (v N : K) :
    eval ![v,N,1] targetNumerator17*eval ![v,N,1] poly72=eval ![v,N,1] poly69 := by
  simp only [targetNumerator17,poly72,poly69,eval,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_succ,Int.cast_ofNat,Int.cast_neg,Int.cast_one] <;> ring
theorem cleared_sum (v N : K) :
    eval ![v,N,1] poly69=eval ![v,N,1] poly69 := by
  simp only [poly69,eval,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_succ,Int.cast_ofNat,Int.cast_neg,Int.cast_one] <;> ring
theorem fraction_binding (v N : K) (h : Regular v N 1) :
    pointValue7 v N*(-TerminalFirstRecipes811.originalValue v N 1 70)=targetValue17 v N := by
  have hD := regular66 v N h
  rw [product0]
  have hf0 : eval ![v,N,1] poly67/eval ![v,N,1] poly68=
      eval ![v,N,1] poly69/eval ![v,N,1] poly66 := by
    rw [FirstFluxCommonDenominator.fraction _ _ _ _ (regular68 v N h) hD (denominator0 v N),numerator0]
  have ht : targetValue17 v N=eval ![v,N,1] poly69/eval ![v,N,1] poly66 := by
    unfold targetValue17
    rw [FirstFluxCommonDenominator.fraction _ _ _ _ (target_regular17 v N h) hD (target_denominator v N),target_numerator]
  rw [hf0,ht]
  all_goals simp only [← add_div]
  all_goals rw [cleared_sum]
#print axioms fraction_binding
end
end JonesRec.Holonomic.TerminalOriginalScalar811.F17

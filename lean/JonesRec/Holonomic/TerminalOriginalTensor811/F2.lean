import JonesRec.Holonomic.TerminalOriginalTensor811.Data
import JonesRec.Holonomic.TerminalOriginalScalar811.Denominators
import JonesRec.Holonomic.TerminalOriginalScalar811.Point

namespace JonesRec.Holonomic.TerminalOriginalTensor811.F2
open Recon.PolynomialCircuit
open TerminalFirstRecipes811 (Regular factorValue)
open scoped Matrix BigOperators
noncomputable section
variable {K : Type*} [Field K]
set_option maxHeartbeats 3000000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false
open Data TerminalOriginalScalar811.Data TerminalOriginalScalar811.Denominators
theorem denominator_binding (v N Y Z : K) :
    eval ![v,N,Y,Z] originalDenominator2=originalDenominatorProduct2 v N Z := by
  simp [originalDenominator2,originalDenominatorProduct2,lowerPole,TerminalFirstGuards811.factor_binding,eval] <;> ring
theorem denominator_regular (v N Y Z : K) (h : Regular v N 1)
    (hA : lowerPole v N Z≠0) :
    eval ![v,N,Y,Z] originalDenominator2≠0 := by
  rw [denominator_binding]
  unfold originalDenominatorProduct2
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1 : K) ≠ 0)) (pow_ne_zero 1 (h.nonzero 2 (by decide)))) (pow_ne_zero 2 (h.nonzero 5 (by decide)))) (pow_ne_zero 2 (h.nonzero 6 (by decide)))) (pow_ne_zero 1 (h.nonzero 3 (by decide)))) (pow_ne_zero 1 (h.nonzero 7 (by decide)))
theorem fraction_binding (v N Y Z : K) (h : Regular v N 1)
    (hA : lowerPole v N Z≠0) :
    originalValue2 v N Y Z=targetValue2 v N := by
  unfold originalValue2 targetValue2
  apply (div_eq_div_iff (denominator_regular v N Y Z h hA) (target_regular2 v N h)).mpr
  have hZ : (![v,N,Y,Z] : Fin 4 → K) 3=Z := rfl
  simp only [originalNumerator2,originalDenominator2,targetNumerator2,targetDenominator2,lowerPole,eval,hZ,
    Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_succ,Int.cast_ofNat,Int.cast_neg,Int.cast_one] <;> ring
#print axioms denominator_binding
#print axioms denominator_regular
#print axioms fraction_binding
end
end JonesRec.Holonomic.TerminalOriginalTensor811.F2

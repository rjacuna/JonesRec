import JonesRec.Holonomic.TerminalOriginalTensor811.Data
import JonesRec.Holonomic.TerminalOriginalScalar811.Denominators
import JonesRec.Holonomic.TerminalOriginalScalar811.Point

namespace JonesRec.Holonomic.TerminalOriginalTensor811.F49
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
    eval ![v,N,Y,Z] originalDenominator49=originalDenominatorProduct49 v N Z := by
  simp [originalDenominator49,originalDenominatorProduct49,lowerPole,TerminalFirstGuards811.factor_binding,eval] <;> ring
theorem denominator_regular (v N Y Z : K) (h : Regular v N 1)
    (hA : lowerPole v N Z≠0) :
    eval ![v,N,Y,Z] originalDenominator49≠0 := by
  rw [denominator_binding]
  unfold originalDenominatorProduct49
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1 : K) ≠ 0)) (pow_ne_zero 1 (h.nonzero 17 (by decide)))) (pow_ne_zero 1 (h.nonzero 18 (by decide)))) (pow_ne_zero 1 (h.nonzero 12 (by decide)))) (pow_ne_zero 1 (h.nonzero 13 (by decide)))) (pow_ne_zero 1 hA)
theorem fraction_binding (v N Y Z : K) (h : Regular v N 1)
    (hA : lowerPole v N Z≠0) :
    originalValue49 v N Y Z=targetValue16 v N*SecondSourceTerminalPoint811.positiveRatio v N Z := by
  unfold originalValue49 targetValue16
  unfold SecondSourceTerminalPoint811.positiveRatio
  rw [div_mul_div_comm]
  apply (div_eq_div_iff (denominator_regular v N Y Z h hA)
    (mul_ne_zero (target_regular16 v N h)
      (mul_ne_zero (TerminalOriginalScalar811.Point.S_ne v N h) hA))).mpr
  have hZ : (![v,N,Y,Z] : Fin 4 → K) 3=Z := rfl
  simp only [originalNumerator49,originalDenominator49,targetNumerator16,targetDenominator16,lowerPole,eval,hZ,
    Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_succ,Int.cast_ofNat,Int.cast_neg,Int.cast_one] <;> ring
#print axioms denominator_binding
#print axioms denominator_regular
#print axioms fraction_binding
end
end JonesRec.Holonomic.TerminalOriginalTensor811.F49

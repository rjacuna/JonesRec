import JonesRec.Holonomic.TerminalOriginalTensor811.Data
import JonesRec.Holonomic.TerminalOriginalScalar811.Denominators
import JonesRec.Holonomic.TerminalOriginalScalar811.Point

namespace JonesRec.Holonomic.TerminalOriginalTensor811.F10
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
    eval ![v,N,Y,Z] originalDenominator10=originalDenominatorProduct10 v N Z := by
  simp [originalDenominator10,originalDenominatorProduct10,lowerPole,TerminalFirstGuards811.factor_binding,eval] <;> ring
theorem denominator_regular (v N Y Z : K) (h : Regular v N 1)
    (hA : lowerPole v N Z≠0) :
    eval ![v,N,Y,Z] originalDenominator10≠0 := by
  rw [denominator_binding]
  unfold originalDenominatorProduct10
  exact (by norm_num : (1 : K) ≠ 0)
theorem fraction_binding (v N Y Z : K) (h : Regular v N 1)
    (hA : lowerPole v N Z≠0) :
    originalValue10 v N Y Z=targetValue3 v N := by
  unfold originalValue10 targetValue3
  apply (div_eq_div_iff (denominator_regular v N Y Z h hA) (target_regular3 v N h)).mpr
  have hZ : (![v,N,Y,Z] : Fin 4 → K) 3=Z := rfl
  simp only [originalNumerator10,originalDenominator10,targetNumerator3,targetDenominator3,lowerPole,eval,hZ,
    Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_succ,Int.cast_ofNat,Int.cast_neg,Int.cast_one] <;> ring
#print axioms denominator_binding
#print axioms denominator_regular
#print axioms fraction_binding
end
end JonesRec.Holonomic.TerminalOriginalTensor811.F10

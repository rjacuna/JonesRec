import JonesRec.Holonomic.TerminalOriginalScalar811.Denominators

namespace JonesRec.Holonomic.TerminalOriginalScalar811.Point
open Recon.PolynomialCircuit TerminalFirstRecipes811
open scoped Matrix BigOperators
noncomputable section
variable {K : Type*} [Field K]
set_option maxHeartbeats 3000000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false
open Data Denominators
theorem v_ne (v N : K) (h : Regular v N 1) : v≠0 := by
  simpa [TerminalFirstGuards811.factor_binding] using h.nonzero 16 (by decide)
theorem N_ne (v N : K) (h : Regular v N 1) : N≠0 := by
  simpa [TerminalFirstGuards811.factor_binding] using h.nonzero 15 (by decide)
theorem S_ne (v N : K) (h : Regular v N 1) : v^2-1≠0 := by
  rw [show v^2-1=(v-1)*(v+1) by ring]
  exact mul_ne_zero
    (by simpa [TerminalFirstGuards811.factor_binding] using h.nonzero 17 (by decide))
    (by simpa [TerminalFirstGuards811.factor_binding] using h.nonzero 18 (by decide))
theorem T_ne (v N : K) (h : Regular v N 1) : v^4*N^2-1≠0 := by
  rw [show v^4*N^2-1=(v^2*N-1)*(v^2*N+1) by ring]
  exact mul_ne_zero
    (by simpa [TerminalFirstGuards811.factor_binding] using h.nonzero 12 (by decide))
    (by simpa [TerminalFirstGuards811.factor_binding] using h.nonzero 13 (by decide))
theorem C_ne (v N : K) (h : Regular v N 1) : v^6*N^4-1≠0 := by
  rw [show v^6*N^4-1=(v^3*N^2-1)*(v^3*N^2+1) by ring]
  exact mul_ne_zero
    (by simpa [TerminalFirstGuards811.factor_binding] using h.nonzero 5 (by decide))
    (by simpa [TerminalFirstGuards811.factor_binding] using h.nonzero 6 (by decide))
theorem binding0 (v N : K) (h : Regular v N 1) :
    pointValue0 v N=(1 : K) := by
  simp [pointValue0,pointNumerator0,pointDenominator0,eval]
#print axioms binding0
theorem binding1 (v N : K) (h : Regular v N 1) :
    pointValue1 v N=SecondSourceTerminalSource811.mixedClosedFactor v := by
  unfold pointValue1 SecondSourceTerminalSource811.mixedClosedFactor
  apply (div_eq_div_iff (point_regular1 v N h) (S_ne v N h)).mpr
  simp only [pointNumerator1,pointDenominator1,eval,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_succ,Int.cast_ofNat,Int.cast_neg,Int.cast_one] <;> ring
#print axioms binding1
theorem binding2 (v N : K) (h : Regular v N 1) :
    pointValue2 v N=SecondSourceTerminalSource811.mixedPoleFactor v N := by
  unfold pointValue2 SecondSourceTerminalSource811.mixedPoleFactor
  apply (div_eq_div_iff (point_regular2 v N h) (mul_ne_zero (pow_ne_zero 2 (v_ne v N h)) (pow_ne_zero 2 (N_ne v N h)))).mpr
  simp only [pointNumerator2,pointDenominator2,eval,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_succ,Int.cast_ofNat,Int.cast_neg,Int.cast_one] <;> ring
#print axioms binding2
theorem binding3 (v N : K) (h : Regular v N 1) :
    pointValue3 v N=SecondSourceTerminalSource811.mixedTopFactor v N := by
  unfold pointValue3 SecondSourceTerminalSource811.mixedTopFactor
  apply (div_eq_div_iff (point_regular3 v N h) (C_ne v N h)).mpr
  simp only [pointNumerator3,pointDenominator3,eval,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_succ,Int.cast_ofNat,Int.cast_neg,Int.cast_one] <;> ring
#print axioms binding3
theorem binding4 (v N : K) (h : Regular v N 1) :
    pointValue4 v N=SecondSourceTerminalSource811.mixedClosedFactor v := by
  unfold pointValue4 SecondSourceTerminalSource811.mixedClosedFactor
  apply (div_eq_div_iff (point_regular4 v N h) (S_ne v N h)).mpr
  simp only [pointNumerator4,pointDenominator4,eval,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_succ,Int.cast_ofNat,Int.cast_neg,Int.cast_one] <;> ring
#print axioms binding4
theorem binding5 (v N : K) (h : Regular v N 1) :
    pointValue5 v N=SecondSourceTerminalSource811.mixedPoleFactor v N := by
  unfold pointValue5 SecondSourceTerminalSource811.mixedPoleFactor
  apply (div_eq_div_iff (point_regular5 v N h) (mul_ne_zero (pow_ne_zero 2 (v_ne v N h)) (pow_ne_zero 2 (N_ne v N h)))).mpr
  simp only [pointNumerator5,pointDenominator5,eval,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_succ,Int.cast_ofNat,Int.cast_neg,Int.cast_one] <;> ring
#print axioms binding5
theorem binding6 (v N : K) (h : Regular v N 1) :
    pointValue6 v N=SecondSourceTerminalSource811.mixedTopFactor v N := by
  unfold pointValue6 SecondSourceTerminalSource811.mixedTopFactor
  apply (div_eq_div_iff (point_regular6 v N h) (C_ne v N h)).mpr
  simp only [pointNumerator6,pointDenominator6,eval,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_succ,Int.cast_ofNat,Int.cast_neg,Int.cast_one] <;> ring
#print axioms binding6
theorem binding7 (v N : K) (h : Regular v N 1) :
    pointValue7 v N=SecondSourceTerminalSource811.selfClosedFactor v N := by
  unfold pointValue7 SecondSourceTerminalSource811.selfClosedFactor
  apply (div_eq_div_iff (point_regular7 v N h) (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 (N_ne v N h)) (S_ne v N h)) (T_ne v N h))).mpr
  simp only [pointNumerator7,pointDenominator7,eval,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_succ,Int.cast_ofNat,Int.cast_neg,Int.cast_one] <;> ring
#print axioms binding7
theorem binding8 (v N : K) (h : Regular v N 1) :
    pointValue8 v N=SecondSourceTerminalSource811.selfPoleFactor v N := by
  unfold pointValue8 SecondSourceTerminalSource811.selfPoleFactor
  apply (div_eq_div_iff (point_regular8 v N h) (mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 (v_ne v N h)) (pow_ne_zero 4 (N_ne v N h))) (S_ne v N h)) (T_ne v N h))).mpr
  simp only [pointNumerator8,pointDenominator8,eval,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_succ,Int.cast_ofNat,Int.cast_neg,Int.cast_one] <;> ring
#print axioms binding8
theorem binding9 (v N : K) (h : Regular v N 1) :
    pointValue9 v N=SecondSourceTerminalSource811.selfTopFactor v N := by
  unfold pointValue9 SecondSourceTerminalSource811.selfTopFactor
  apply (div_eq_div_iff (point_regular9 v N h) (T_ne v N h)).mpr
  simp only [pointNumerator9,pointDenominator9,eval,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_succ,Int.cast_ofNat,Int.cast_neg,Int.cast_one] <;> ring
#print axioms binding9
theorem matrix_binding (v N : K) (h : Regular v N 1) :
    pointMatrix v N=SecondSourceTerminalSource811.terminalIncidentMatrix v N := by
  funext r a
  fin_cases r <;> fin_cases a <;>
    simp only [pointMatrix,pointIds,pointIds0,pointIds1,pointIds2,pointIds3,pointIds4,pointIds5,pointIds6,pointIds7,pointIds8,pointIds9,pointIds10,pointOpt,pointValue,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_succ] <;>
    simp [SecondSourceTerminalSource811.terminalIncidentMatrix,binding0 v N h,binding1 v N h,binding2 v N h,binding3 v N h,binding4 v N h,binding5 v N h,binding6 v N h,binding7 v N h,binding8 v N h,binding9 v N h]
#print axioms matrix_binding
end
end JonesRec.Holonomic.TerminalOriginalScalar811.Point

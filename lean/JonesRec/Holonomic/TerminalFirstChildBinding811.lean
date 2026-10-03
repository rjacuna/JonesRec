import JonesRec.Holonomic.TerminalFirstGuards811

/-! Pure original child coefficients for the two terminal primitives. All
raw numerator/denominator circuits are reused from the immutable71 recipe.
No source vanishing or raw weighted endpoint is assumed. -/
namespace JonesRec.Holonomic.TerminalFirstChildBinding811
open TerminalFirstRecipes811 Recon.PolynomialCircuit QSeries
noncomputable section
variable {K : Type*} [Field K]
set_option maxHeartbeats 3000000
set_option maxRecDepth 100000

private theorem denominator_binding11 (v N X : K) :
    eval ![v,N,X] originalDenominator11=denominatorProduct11 v N X := by
  simp [originalDenominator11,denominatorProduct11,TerminalFirstGuards811.factor_binding,eval] <;> ring

private theorem denominator_ne11 (v N : K) (h : Regular v N (N^2)) :
    eval ![v,N,(N^2)] originalDenominator11 ≠ 0 := by
  rw [denominator_binding11]
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) (pow_ne_zero 2 (h.nonzero 1 (by decide)))) (pow_ne_zero 1 (h.nonzero 2 (by decide)))) (pow_ne_zero 1 (h.nonzero 5 (by decide)))) (pow_ne_zero 1 (h.nonzero 6 (by decide)))) (pow_ne_zero 2 (h.nonzero 8 (by decide)))) (pow_ne_zero 1 (h.nonzero 3 (by decide)))) (pow_ne_zero 1 (h.nonzero 4 (by decide)))) (pow_ne_zero 1 (h.nonzero 7 (by decide)))) (pow_ne_zero 1 (h.nonzero 9 (by decide)))

private theorem denominator_binding29 (v N X : K) :
    eval ![v,N,X] originalDenominator29=denominatorProduct29 v N X := by
  simp [originalDenominator29,denominatorProduct29,TerminalFirstGuards811.factor_binding,eval] <;> ring

private theorem denominator_ne29 (v N : K) (h : Regular v N (N^2)) :
    eval ![v,N,(N^2)] originalDenominator29 ≠ 0 := by
  rw [denominator_binding29]
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (-1 : K) ≠ 0)) (pow_ne_zero 2 (h.nonzero 1 (by decide)))) (pow_ne_zero 1 (h.nonzero 2 (by decide)))) (pow_ne_zero 2 (h.nonzero 8 (by decide)))) (pow_ne_zero 1 (h.nonzero 4 (by decide)))) (pow_ne_zero 1 (h.nonzero 7 (by decide)))) (pow_ne_zero 1 (h.nonzero 9 (by decide)))

private theorem denominator_binding68 (v N X : K) :
    eval ![v,N,X] originalDenominator68=denominatorProduct68 v N X := by
  simp [originalDenominator68,denominatorProduct68,TerminalFirstGuards811.factor_binding,eval] <;> ring

private theorem denominator_ne68 (v N : K) (h : Regular v N (N^2)) :
    eval ![v,N,1] originalDenominator68 ≠ 0 := by
  rw [denominator_binding68]
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1 : K) ≠ 0)) (pow_ne_zero 1 (by simpa [TerminalFirstGuards811.factor_binding] using h.nonzero 2 (by decide)))) (pow_ne_zero 2 (by simpa [TerminalFirstGuards811.factor_binding] using h.nonzero 5 (by decide)))) (pow_ne_zero 2 (by simpa [TerminalFirstGuards811.factor_binding] using h.nonzero 6 (by decide)))) (pow_ne_zero 1 (by simpa [TerminalFirstGuards811.factor_binding] using h.nonzero 3 (by decide)))) (pow_ne_zero 1 (by simpa [TerminalFirstGuards811.factor_binding] using h.nonzero 7 (by decide)))

private theorem denominator_binding70 (v N X : K) :
    eval ![v,N,X] originalDenominator70=denominatorProduct70 v N X := by
  simp [originalDenominator70,denominatorProduct70,TerminalFirstGuards811.factor_binding,eval] <;> ring

private theorem denominator_ne70 (v N : K) (h : Regular v N (N^2)) :
    eval ![v,N,1] originalDenominator70 ≠ 0 := by
  rw [denominator_binding70]
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1 : K) ≠ 0)) (pow_ne_zero 1 (by simpa [TerminalFirstGuards811.factor_binding] using h.nonzero 2 (by decide)))) (pow_ne_zero 1 (by simpa [TerminalFirstGuards811.factor_binding] using h.nonzero 5 (by decide)))) (pow_ne_zero 1 (by simpa [TerminalFirstGuards811.factor_binding] using h.nonzero 6 (by decide)))) (pow_ne_zero 1 (by simpa [TerminalFirstGuards811.factor_binding] using h.nonzero 7 (by decide)))

private theorem quantum_factor (v N : K) (hv : v≠0) (hN : N≠0) (hd : v^2-1≠0) :
    Q v (v*N)^2*Q v (v^2*N^2)=
      (v^2*N^2-1)^2*(v^4*N^4-1)/(v*N^4*(v^2-1)^3) := by
  have he : v-v⁻¹=(v^2-1)/v := by field_simp [hv] <;> ring
  have hq : v-v⁻¹≠0 := by rw [he]; exact div_ne_zero hd hv
  simp only [Q]
  field_simp [hv,hN,hd,hq] <;> ring

private theorem child0 (v N : K) (h : Regular v N (N^2)) :
    originalValue v N 1 68=-originalValue v N (N^2) 11*Q v (v*N)^2*Q v (v^2*N^2) := by
  have hN : N ≠ 0 := by simpa [TerminalFirstGuards811.factor_binding] using h.nonzero 15 (by decide)
  have hv : v ≠ 0 := by simpa [TerminalFirstGuards811.factor_binding] using h.nonzero 16 (by decide)
  have hm : v-1 ≠ 0 := by simpa [TerminalFirstGuards811.factor_binding] using h.nonzero 17 (by decide)
  have hp : v+1 ≠ 0 := by simpa [TerminalFirstGuards811.factor_binding] using h.nonzero 18 (by decide)
  have hd : v^2-1≠0 := by convert mul_ne_zero hm hp using 1 <;> ring
  change eval ![v,N,1] originalNumerator68/eval ![v,N,1] originalDenominator68=
    -(eval ![v,N,N^2] originalNumerator11/eval ![v,N,N^2] originalDenominator11)*Q v (v*N)^2*Q v (v^2*N^2)
  rw [mul_assoc _ (Q v (v*N)^2),quantum_factor v N hv hN hd]
  rw [← neg_div,div_mul_div_comm]
  apply (div_eq_div_iff
    (denominator_ne68 v N h)
    (mul_ne_zero (denominator_ne11 v N h)
      (mul_ne_zero (mul_ne_zero hv (pow_ne_zero 4 hN)) (pow_ne_zero 3 hd)))).mpr
  simp [originalNumerator68,originalNumerator11,originalDenominator68,originalDenominator11,eval]
  ring

private theorem child1 (v N : K) (h : Regular v N (N^2)) :
    originalValue v N 1 70=-originalValue v N (N^2) 29*Q v (v*N)^2*Q v (v^2*N^2) := by
  have hN : N ≠ 0 := by simpa [TerminalFirstGuards811.factor_binding] using h.nonzero 15 (by decide)
  have hv : v ≠ 0 := by simpa [TerminalFirstGuards811.factor_binding] using h.nonzero 16 (by decide)
  have hm : v-1 ≠ 0 := by simpa [TerminalFirstGuards811.factor_binding] using h.nonzero 17 (by decide)
  have hp : v+1 ≠ 0 := by simpa [TerminalFirstGuards811.factor_binding] using h.nonzero 18 (by decide)
  have hd : v^2-1≠0 := by convert mul_ne_zero hm hp using 1 <;> ring
  change eval ![v,N,1] originalNumerator70/eval ![v,N,1] originalDenominator70=
    -(eval ![v,N,N^2] originalNumerator29/eval ![v,N,N^2] originalDenominator29)*Q v (v*N)^2*Q v (v^2*N^2)
  rw [mul_assoc _ (Q v (v*N)^2),quantum_factor v N hv hN hd]
  rw [← neg_div,div_mul_div_comm]
  apply (div_eq_div_iff
    (denominator_ne70 v N h)
    (mul_ne_zero (denominator_ne29 v N h)
      (mul_ne_zero (mul_ne_zero hv (pow_ne_zero 4 hN)) (pow_ne_zero 3 hd)))).mpr
  simp [originalNumerator70,originalNumerator29,originalDenominator70,originalDenominator29,eval]
  ring

theorem child_binding (v N : K) (h : Regular v N (N^2)) (r : Fin 2) :
    scalarConstraint2x8 v N r 7=
      -dividedFlux4 v N (N^2) r 3*Q v (v*N)^2*Q v (v^2*N^2) := by
  fin_cases r
  · exact child0 v N h
  · exact child1 v N h

#print axioms child_binding
end
end JonesRec.Holonomic.TerminalFirstChildBinding811

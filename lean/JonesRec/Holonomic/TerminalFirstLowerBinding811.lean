import JonesRec.Holonomic.TerminalFirstGuards811
import JonesRec.Holonomic.TerminalFirstEndpoint811

/-! Three original lower fraction pairs cancel on the actual lower image.
No finite-source vanishing hypothesis or weighted endpoint is used. -/
namespace JonesRec.Holonomic.TerminalFirstLowerBinding811
open TerminalFirstRecipes811 TerminalFirstEndpoint811 Recon.PolynomialCircuit QSeries
open scoped Matrix BigOperators
noncomputable section
variable {K : Type*} [Field K]
set_option maxHeartbeats 3000000
set_option maxRecDepth 100000

def ratio (v N : K) : K := -(v^6*N^4-1)/(v^4*N^4*(v^2-1))

private theorem denominator_binding0 (v N X : K) :
    eval ![v,N,X] originalDenominator0=denominatorProduct0 v N X := by
  simp [originalDenominator0,denominatorProduct0,TerminalFirstGuards811.factor_binding,eval] <;> ring

private theorem denominator_ne0 (v N : K) (h : Regular v N 1) :
    eval ![v,N,1] originalDenominator0≠0 := by
  rw [denominator_binding0]
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1 : K) ≠ 0)) (pow_ne_zero 1 (h.nonzero 0 (by decide)))) (pow_ne_zero 2 (h.nonzero 1 (by decide)))) (pow_ne_zero 1 (h.nonzero 2 (by decide)))) (pow_ne_zero 1 (h.nonzero 3 (by decide)))) (pow_ne_zero 1 (h.nonzero 4 (by decide)))

private theorem denominator_binding1 (v N X : K) :
    eval ![v,N,X] originalDenominator1=denominatorProduct1 v N X := by
  simp [originalDenominator1,denominatorProduct1,TerminalFirstGuards811.factor_binding,eval] <;> ring

private theorem denominator_ne1 (v N : K) (h : Regular v N 1) :
    eval ![v,N,1] originalDenominator1≠0 := by
  rw [denominator_binding1]
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1 : K) ≠ 0)) (pow_ne_zero 1 (h.nonzero 0 (by decide)))) (pow_ne_zero 2 (h.nonzero 1 (by decide)))) (pow_ne_zero 1 (h.nonzero 2 (by decide)))) (pow_ne_zero 1 (h.nonzero 3 (by decide)))) (pow_ne_zero 1 (h.nonzero 4 (by decide)))

private theorem denominator_binding2 (v N X : K) :
    eval ![v,N,X] originalDenominator2=denominatorProduct2 v N X := by
  simp [originalDenominator2,denominatorProduct2,TerminalFirstGuards811.factor_binding,eval] <;> ring

private theorem denominator_ne2 (v N : K) (h : Regular v N 1) :
    eval ![v,N,1] originalDenominator2≠0 := by
  rw [denominator_binding2]
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1 : K) ≠ 0)) (pow_ne_zero 1 (h.nonzero 0 (by decide)))) (pow_ne_zero 2 (h.nonzero 1 (by decide)))) (pow_ne_zero 1 (h.nonzero 2 (by decide)))) (pow_ne_zero 1 (h.nonzero 5 (by decide)))) (pow_ne_zero 1 (h.nonzero 6 (by decide)))) (pow_ne_zero 1 (h.nonzero 3 (by decide)))) (pow_ne_zero 1 (h.nonzero 4 (by decide)))) (pow_ne_zero 1 (h.nonzero 7 (by decide)))

private theorem denominator_binding3 (v N X : K) :
    eval ![v,N,X] originalDenominator3=denominatorProduct3 v N X := by
  simp [originalDenominator3,denominatorProduct3,TerminalFirstGuards811.factor_binding,eval] <;> ring

private theorem denominator_ne3 (v N : K) (h : Regular v N 1) :
    eval ![v,N,1] originalDenominator3≠0 := by
  rw [denominator_binding3]
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1 : K) ≠ 0)) (pow_ne_zero 1 (h.nonzero 0 (by decide)))) (pow_ne_zero 2 (h.nonzero 1 (by decide)))) (pow_ne_zero 1 (h.nonzero 2 (by decide)))) (pow_ne_zero 1 (h.nonzero 5 (by decide)))) (pow_ne_zero 1 (h.nonzero 6 (by decide)))) (pow_ne_zero 1 (h.nonzero 3 (by decide)))) (pow_ne_zero 1 (h.nonzero 4 (by decide)))) (pow_ne_zero 1 (h.nonzero 7 (by decide)))

private theorem denominator_binding24 (v N X : K) :
    eval ![v,N,X] originalDenominator24=denominatorProduct24 v N X := by
  simp [originalDenominator24,denominatorProduct24,TerminalFirstGuards811.factor_binding,eval] <;> ring

private theorem denominator_ne24 (v N : K) (h : Regular v N 1) :
    eval ![v,N,1] originalDenominator24≠0 := by
  rw [denominator_binding24]
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1 : K) ≠ 0)) (pow_ne_zero 1 (h.nonzero 0 (by decide)))) (pow_ne_zero 2 (h.nonzero 1 (by decide)))) (pow_ne_zero 1 (h.nonzero 2 (by decide)))) (pow_ne_zero 1 (h.nonzero 4 (by decide)))) (pow_ne_zero 1 (h.nonzero 7 (by decide)))

private theorem denominator_binding25 (v N X : K) :
    eval ![v,N,X] originalDenominator25=denominatorProduct25 v N X := by
  simp [originalDenominator25,denominatorProduct25,TerminalFirstGuards811.factor_binding,eval] <;> ring

private theorem denominator_ne25 (v N : K) (h : Regular v N 1) :
    eval ![v,N,1] originalDenominator25≠0 := by
  rw [denominator_binding25]
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((by norm_num : (1 : K) ≠ 0)) (pow_ne_zero 1 (h.nonzero 0 (by decide)))) (pow_ne_zero 2 (h.nonzero 1 (by decide)))) (pow_ne_zero 1 (h.nonzero 2 (by decide)))) (pow_ne_zero 1 (h.nonzero 4 (by decide)))) (pow_ne_zero 1 (h.nonzero 7 (by decide)))

private theorem pair0 (v N : K) (h : Regular v N 1) :
    originalValue v N 1 0=-ratio v N*originalValue v N 1 1 := by
  have hN : N ≠ 0 := by simpa [TerminalFirstGuards811.factor_binding] using h.nonzero 15 (by decide)
  have hv : v ≠ 0 := by simpa [TerminalFirstGuards811.factor_binding] using h.nonzero 16 (by decide)
  have hd : v^2-1 ≠ 0 := by simpa [TerminalFirstGuards811.factor_binding] using h.nonzero 1 (by decide)
  change eval ![v,N,1] originalNumerator0/eval ![v,N,1] originalDenominator0=
    -ratio v N*(eval ![v,N,1] originalNumerator1/eval ![v,N,1] originalDenominator1)
  simp only [ratio,neg_div,neg_neg]
  rw [div_mul_div_comm]
  apply (div_eq_div_iff
    (denominator_ne0 v N h)
    (mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero 4 hv) (pow_ne_zero 4 hN)) hd)
      (denominator_ne1 v N h))).mpr
  simp [originalNumerator0,originalNumerator1,originalDenominator0,originalDenominator1,eval]
  ring

private theorem pair2 (v N : K) (h : Regular v N 1) :
    originalValue v N 1 2=-ratio v N*originalValue v N 1 3 := by
  have hN : N ≠ 0 := by simpa [TerminalFirstGuards811.factor_binding] using h.nonzero 15 (by decide)
  have hv : v ≠ 0 := by simpa [TerminalFirstGuards811.factor_binding] using h.nonzero 16 (by decide)
  have hd : v^2-1 ≠ 0 := by simpa [TerminalFirstGuards811.factor_binding] using h.nonzero 1 (by decide)
  change eval ![v,N,1] originalNumerator2/eval ![v,N,1] originalDenominator2=
    -ratio v N*(eval ![v,N,1] originalNumerator3/eval ![v,N,1] originalDenominator3)
  simp only [ratio,neg_div,neg_neg]
  rw [div_mul_div_comm]
  apply (div_eq_div_iff
    (denominator_ne2 v N h)
    (mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero 4 hv) (pow_ne_zero 4 hN)) hd)
      (denominator_ne3 v N h))).mpr
  simp [originalNumerator2,originalNumerator3,originalDenominator2,originalDenominator3,eval]
  ring

private theorem pair24 (v N : K) (h : Regular v N 1) :
    originalValue v N 1 24=-ratio v N*originalValue v N 1 25 := by
  have hN : N ≠ 0 := by simpa [TerminalFirstGuards811.factor_binding] using h.nonzero 15 (by decide)
  have hv : v ≠ 0 := by simpa [TerminalFirstGuards811.factor_binding] using h.nonzero 16 (by decide)
  have hd : v^2-1 ≠ 0 := by simpa [TerminalFirstGuards811.factor_binding] using h.nonzero 1 (by decide)
  change eval ![v,N,1] originalNumerator24/eval ![v,N,1] originalDenominator24=
    -ratio v N*(eval ![v,N,1] originalNumerator25/eval ![v,N,1] originalDenominator25)
  simp only [ratio,neg_div,neg_neg]
  rw [div_mul_div_comm]
  apply (div_eq_div_iff
    (denominator_ne24 v N h)
    (mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero 4 hv) (pow_ne_zero 4 hN)) hd)
      (denominator_ne25 v N h))).mpr
  simp [originalNumerator24,originalNumerator25,originalDenominator24,originalDenominator25,eval]
  ring

private theorem negative_ratio_binding (v N : K) (hv : v≠0) (hN : N≠0) (hd : v^2-1≠0) :
    LowerFaceState811.negativeRatio v N N=ratio v N := by
  have he : v-v⁻¹=(v^2-1)/v := by field_simp [hv] <;> ring
  have hq : v-v⁻¹≠0 := by rw [he]; exact div_ne_zero hd hv
  simp [LowerFaceState811.negativeRatio,Q,zpow_neg,ratio]
  field_simp [hv,hN,hd,hq] <;> ring

private theorem lower_matrix_binding (v N : K) (hv : v≠0) (hN : N≠0) (hd : v^2-1≠0) :
    lowerMatrix4 v N=
      !![-1/(v^2-1),v^2/(v^2-1);
        -ratio v N/(v^2-1),v^2*ratio v N/(v^2-1);
        0,v^2*(v^6*N^4-1)/(v^2-1);
        0,v^2*(v^6*N^4-1)*ratio v N/(v^2-1)] := by
  have hr := negative_ratio_binding v N hv hN hd
  have he : v-v⁻¹=(v^2-1)/v := by field_simp [hv] <;> ring
  have hq : v-v⁻¹≠0 := by rw [he]; exact div_ne_zero hd hv
  ext c a
  fin_cases c <;> fin_cases a <;>
    simp [lowerMatrix4,hr,LowerFaceState811.positiveMatrix,
      RankFourPrimitiveBinding811.basisChange,Matrix.mul_apply,Fin.sum_univ_succ,
      TerminalFirstState811.pairBits,finProdFinEquiv,Fin.divNat,Fin.modNat] <;>
    field_simp [hv,hq,hd] <;> ring

theorem lower_binding (v N : K) (h : Regular v N 1) (r : Fin 2) :
    physicalFlux4 v N 1 r ᵥ* lowerMatrix4 v N=0 := by
  have hN : N ≠ 0 := by simpa [TerminalFirstGuards811.factor_binding] using h.nonzero 15 (by decide)
  have hv : v ≠ 0 := by simpa [TerminalFirstGuards811.factor_binding] using h.nonzero 16 (by decide)
  have hd : v^2-1 ≠ 0 := by simpa [TerminalFirstGuards811.factor_binding] using h.nonzero 1 (by decide)
  rw [lower_matrix_binding v N hv hN hd]
  have h0 := pair0 v N h
  have h2 := pair2 v N h
  have h24 := pair24 v N h
  ext a
  fin_cases r <;> fin_cases a <;>
    simp [physicalFlux4,physicalFlux4Ids,physicalFlux4Ids0,physicalFlux4Ids1,
      valueOpt,Matrix.vecMul,dotProduct,Fin.sum_univ_succ,h0,h2,h24] <;> ring

#print axioms lower_binding
end
end JonesRec.Holonomic.TerminalFirstLowerBinding811

import JonesRec.Skein.K811Color2MovingPoleSecondEndpointZeros811

/-! Three nontrivial endpoint residue cancellations against original coefficients. -/
namespace JonesRec.Skein.K811Color2MovingPoleSecondEndpointCancel811
open Holonomic FirstK2CoefficientRecipes811
open K811Color2MovingPoleBornCanceledCoefficients811
open K811Color2MovingPoleBornCanceledMatrix811 K811Color2MovingPoleBornReducedReadout811
open K811Color2MovingPoleSecondEndpointZeros811
open K811Color2MovingPoleBornPartialFractions811 K811Color2MovingPoleRetainedAffine811
open K811Color2FirstAxisMovingPoleProducts811 K811Color2MovingPoleBornCommon811
open scoped Matrix BigOperators
noncomputable section
variable {K : Type*} [Field K]
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 10000

private theorem slope0 (v N : K) : slope v N 0 = 1 := by
  simp [K811Color2MovingPoleRetainedAffine811.slope,denominator,coefficientDenominator0]
  <;> ring

private theorem slope1 (v N : K) : slope v N 1 = v^2*N^2 := by
  simp [K811Color2MovingPoleRetainedAffine811.slope,denominator,coefficientDenominator1]
  <;> ring

private theorem slope5 (v N : K) : slope v N 5 = v^6*N^4-1 := by
  simp [K811Color2MovingPoleRetainedAffine811.slope,denominator,coefficientDenominator5]
  <;> ring

private theorem slope6 (v N : K) : slope v N 6 = -(v^2*N^2) := by
  simp [K811Color2MovingPoleRetainedAffine811.slope,denominator,coefficientDenominator6]
  <;> ring

private theorem slope7 (v N : K) : slope v N 7 = v^6*N^4-1 := by
  simp [K811Color2MovingPoleRetainedAffine811.slope,denominator,coefficientDenominator7]
  <;> ring

theorem column0_zero (v N : K) (hv : v≠0) (hN : N≠0)
    (ht : v^4*N^2-1≠0) (hc : v^6*N^4-1≠0) :
    (futureRow v N ᵥ* core v N (v^2*N^2)) 0=0 := by
  have he : v^2*(v^2*N^2)-v^4*N^2=0 := by ring
  have ht' : v^2*(v^2*N^2)-1≠0 := by convert ht using 1 <;> ring
  have hc' : v^4*N^2*(v^2*N^2)-1≠0 := by convert hc using 1 <;> ring
  simp [Matrix.vecMul,dotProduct,Fin.sum_univ_succ,core,reduced,
    K811Color2MovingPoleBornCanceledMatrix811.coefficientMatrix,direct,
    SecondSourceDirectVolume811.incidentMatrix,SecondSourceDirectVolume811.mixedCoefficient,
    SecondSourceDirectVolume811.topCoefficient,RankFourPrimitive811.topMultiplier,
    childScalar,coefficient1_zero,coefficient2_zero,coefficient3_zero,
    coefficient5_zero,coefficient7_zero,coefficient8_zero,coefficient9_zero,
    coefficient12_zero,coefficient13_zero,coefficient14_zero,he]
  simp only [futureRow,residueNumerator,retainedIntercept,retainedLinearPart,retain,
    intercept,linearPart]
  simp only [Matrix.cons_val_zero,Matrix.cons_val_succ,Matrix.cons_val]
  simp only [slope0,slope1,slope5,slope6,slope7]
  simp [futurePoint,numerator,coefficientNumerator0,coefficientNumerator1,coefficientNumerator5,
    coefficientNumerator6,coefficientNumerator7,
    canceledCoefficient0,canceledCoefficient4,canceledCoefficient6,
    canceledCoefficient10,canceledCoefficient11,
    canceledDenominator0,canceledDenominator4,canceledDenominator6,
    canceledDenominator10,canceledDenominator11,
    numerator0,numerator4,numerator6,numerator10,numerator11,
    K811Color2MovingPoleBornCanceledMatrix811.indexFactor,
    SecondSourceDirectVolume811.constantCoefficient,SecondSourceDirectVolume811.selfCoefficient]
  field_simp [hv,hN,ht,hc,ht',hc']
  <;> ring

#print axioms column0_zero
theorem column4_zero (v N : K) (hv : v≠0) (hN : N≠0)
    (ht : v^4*N^2-1≠0) (hc : v^6*N^4-1≠0) :
    (futureRow v N ᵥ* core v N (v^2*N^2)) 4=0 := by
  have he : v^2*(v^2*N^2)-v^4*N^2=0 := by ring
  have ht' : v^2*(v^2*N^2)-1≠0 := by convert ht using 1 <;> ring
  have hc' : v^4*N^2*(v^2*N^2)-1≠0 := by convert hc using 1 <;> ring
  simp [Matrix.vecMul,dotProduct,Fin.sum_univ_succ,core,reduced,
    K811Color2MovingPoleBornCanceledMatrix811.coefficientMatrix,direct,
    SecondSourceDirectVolume811.incidentMatrix,SecondSourceDirectVolume811.mixedCoefficient,
    SecondSourceDirectVolume811.topCoefficient,RankFourPrimitive811.topMultiplier,
    childScalar,coefficient1_zero,coefficient2_zero,coefficient3_zero,
    coefficient5_zero,coefficient7_zero,coefficient8_zero,coefficient9_zero,
    coefficient12_zero,coefficient13_zero,coefficient14_zero,he]
  simp only [futureRow,residueNumerator,retainedIntercept,retainedLinearPart,retain,
    intercept,linearPart]
  simp only [Matrix.cons_val_zero,Matrix.cons_val_succ,Matrix.cons_val]
  simp only [slope0,slope1,slope5,slope6,slope7]
  simp [futurePoint,numerator,coefficientNumerator0,coefficientNumerator1,coefficientNumerator5,
    coefficientNumerator6,coefficientNumerator7,
    canceledCoefficient0,canceledCoefficient4,canceledCoefficient6,
    canceledCoefficient10,canceledCoefficient11,
    canceledDenominator0,canceledDenominator4,canceledDenominator6,
    canceledDenominator10,canceledDenominator11,
    numerator0,numerator4,numerator6,numerator10,numerator11,
    K811Color2MovingPoleBornCanceledMatrix811.indexFactor,
    SecondSourceDirectVolume811.constantCoefficient,SecondSourceDirectVolume811.selfCoefficient]
  field_simp [hv,hN,ht,hc,ht',hc']
  <;> ring

#print axioms column4_zero
theorem column6_zero (v N : K) (hv : v≠0) (hN : N≠0)
    (ht : v^4*N^2-1≠0) (hc : v^6*N^4-1≠0) :
    (futureRow v N ᵥ* core v N (v^2*N^2)) 6=0 := by
  have he : v^2*(v^2*N^2)-v^4*N^2=0 := by ring
  have ht' : v^2*(v^2*N^2)-1≠0 := by convert ht using 1 <;> ring
  have hc' : v^4*N^2*(v^2*N^2)-1≠0 := by convert hc using 1 <;> ring
  simp [Matrix.vecMul,dotProduct,Fin.sum_univ_succ,core,reduced,
    K811Color2MovingPoleBornCanceledMatrix811.coefficientMatrix,direct,
    SecondSourceDirectVolume811.incidentMatrix,SecondSourceDirectVolume811.mixedCoefficient,
    SecondSourceDirectVolume811.topCoefficient,RankFourPrimitive811.topMultiplier,
    childScalar,coefficient1_zero,coefficient2_zero,coefficient3_zero,
    coefficient5_zero,coefficient7_zero,coefficient8_zero,coefficient9_zero,
    coefficient12_zero,coefficient13_zero,coefficient14_zero,he]
  simp only [futureRow,residueNumerator,retainedIntercept,retainedLinearPart,retain,
    intercept,linearPart]
  simp only [Matrix.cons_val_zero,Matrix.cons_val_succ,Matrix.cons_val]
  simp only [slope0,slope1,slope5,slope6,slope7]
  simp [futurePoint,numerator,coefficientNumerator0,coefficientNumerator1,coefficientNumerator5,
    coefficientNumerator6,coefficientNumerator7,
    canceledCoefficient0,canceledCoefficient4,canceledCoefficient6,
    canceledCoefficient10,canceledCoefficient11,
    canceledDenominator0,canceledDenominator4,canceledDenominator6,
    canceledDenominator10,canceledDenominator11,
    numerator0,numerator4,numerator6,numerator10,numerator11,
    K811Color2MovingPoleBornCanceledMatrix811.indexFactor,
    SecondSourceDirectVolume811.constantCoefficient,SecondSourceDirectVolume811.selfCoefficient]
  field_simp [hv,hN,ht,hc,ht',hc']
  <;> ring

#print axioms column6_zero
theorem endpoint_zero (v N : K) (hv : v≠0) (hN : N≠0)
    (ht : v^4*N^2-1≠0) (hc : v^6*N^4-1≠0) :
    futureRow v N ᵥ* core v N (v^2*N^2)=0 := by
  funext j
  by_cases h0 : j=0
  · subst j; exact column0_zero v N hv hN ht hc
  by_cases h4 : j=4
  · subst j; exact column4_zero v N hv hN ht hc
  by_cases h6 : j=6
  · subst j; exact column6_zero v N hv hN ht hc
  simp [Matrix.vecMul,dotProduct,core_endpoint_sparse v N _ j h0 h4 h6]

open K811Color2MovingPoleSecondResidue811 K811Color2MovingPoleBornCubicChart811
open K811Color2MovingPoleBornFutureReduction811

theorem actual_residue_zero (v : K) [Ore.QGeneric v] (n : ℕ) (j : Fin 11) :
    residueRow v (v^n) ((v^(n+1))^2) j=0 := by
  have h := RankFourPrimitive811.regular_lattice v n (n+1)
  have hc : v^6*(v^n)^4-1≠0 := by
    rw [← pow_mul,← pow_add]
    exact QSeries.RacahNewton.power_minus_ne v _ (by omega)
  have he : (v^(n+1))^2=v^2*(v^n)^2 := by rw [pow_succ]; ring
  unfold residueRow
  rw [← scaled_core_chart v (v^n) ((v^(n+1))^2) h hc
    (K811Color2MovingPoleBornFutureFlux811.actual_normalization_guard v n) j]
  rw [he,endpoint_zero v (v^n) Ore.QGeneric.ne_zero
    (pow_ne_zero _ Ore.QGeneric.ne_zero) h.color2 hc]
  simp

/-- The scaled head contraction has no positive-pole residue on the actual
lattice. Its quotient lies in the existing five-shape chart. -/
theorem actual_core_division_no_pole (v : K) [Ore.QGeneric v] (n k : ℕ)
    (hk : k≤n) (j : Fin 11) :
    raisedFactor v (v^n) ((v^k)^2)*(futureRow v (v^n) ᵥ* core v (v^n) ((v^k)^2)) j /
      ((v^(n+1))^2-(v^k)^2) =
    dotProduct (quotientWeights v (v^n) ((v^(n+1))^2) (coreWeights v (v^n) j))
      (shapes v (v^n) ((v^k)^2)) := by
  rw [actual_core_division v n k hk j,actual_residue_zero,zero_div,add_zero]

#print axioms endpoint_zero
#print axioms actual_residue_zero
#print axioms actual_core_division_no_pole

open K811Color2MovingPoleSecondHead811 K811Color2MovingPoleSecondTail811
open K811Color2MovingPoleBornFutureFlux811

theorem actual_raised_factor_ne (v : K) [Ore.QGeneric v] (n k : ℕ) :
    raisedFactor v (v^n) ((v^k)^2)≠0 := by
  have h := RankFourPrimitive811.regular_lattice v n k
  exact div_ne_zero (neg_ne_zero.mpr h.mixed)
    (mul_ne_zero (actual_normalization_guard v n)
      (mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero _ h.N_ne) h.X_ne) h.v_ne)
        (pow_ne_zero _ h.quantum)))

/-- Actual physical head row with the positive pole removed and the scaling
restored. Only the already guarded raisedFactor remains in the denominator. -/
theorem actual_head_without_positive_pole (v : K) [Ore.QGeneric v] (n k k3 : ℕ)
    (hk : k≤n) (j : Fin 11) :
    (dividedShift v (v^n) ((v^k)^2) ᵥ* core v (v^n) ((v^k)^2)) j *
      headFactor v (v^n) ((v^k)^2) ((v^k3)^2) =
    (regularFactor v (v^n)*dotProduct (coreWeights v (v^n) j) (shapes v (v^n) ((v^k)^2)) +
      residueFactor v (v^n) ((v^k3)^2)*
        dotProduct (quotientWeights v (v^n) ((v^(n+1))^2) (coreWeights v (v^n) j))
          (shapes v (v^n) ((v^k)^2))) /
      raisedFactor v (v^n) ((v^k)^2) := by
  have hc : v^6*(v^n)^4-1≠0 := by
    rw [← pow_mul,← pow_add]
    exact QSeries.RacahNewton.power_minus_ne v _ (by omega)
  have hs := scaled_core_chart v (v^n) ((v^k)^2)
    (RankFourPrimitive811.regular_lattice v n k) hc (actual_normalization_guard v n) j
  have hp := actual_core_division_no_pole v n k hk j
  have he : (v^(n+1))^2=normalizationPoint v (v^n) := by
    unfold normalizationPoint
    rw [pow_succ]
    ring
  rw [he] at hp
  apply (eq_div_iff (actual_raised_factor_ne v n k)).2
  rw [actual_head_row v n k k3 hk j]
  calc
    _ = regularFactor v (v^n)*(raisedFactor v (v^n) ((v^k)^2)*
          (futureRow v (v^n) ᵥ* core v (v^n) ((v^k)^2)) j) +
        residueFactor v (v^n) ((v^k3)^2)*(raisedFactor v (v^n) ((v^k)^2)*
          (futureRow v (v^n) ᵥ* core v (v^n) ((v^k)^2)) j /
            (normalizationPoint v (v^n)-(v^k)^2)) := by ring
    _ = _ := by rw [hp,hs,he]

#print axioms actual_head_without_positive_pole

end
end JonesRec.Skein.K811Color2MovingPoleSecondEndpointCancel811

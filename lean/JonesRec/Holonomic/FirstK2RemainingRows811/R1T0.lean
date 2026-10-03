import JonesRec.Holonomic.FirstK2RemainingRows811.Definitions

namespace JonesRec.Holonomic.FirstK2RemainingRows811.R1T0
open Recon.PolynomialCircuit
open scoped Matrix BigOperators
noncomputable section
variable {K : Type*} [Field K]
set_option maxHeartbeats 3000000
set_option maxRecDepth 100000
theorem original_binding (v N Y Z : K) (h : ThirdSourceIndex811.Regular v N 1 Y)
    (hZ : Z ≠ 0) (hQ : v^2*N^2-1 ≠ 0) (hT : v^4*N^2-1 ≠ 0) (c : Fin 44) :
    originalRemaining v N Y Z 1 0 c=targetEntry v N Y Z 1 0 c := by
  have hminus := (split_color3 v N Y h).1
  have hplus := (split_color3 v N Y h).2
  have hY : Y-N^2 ≠ 0 := by convert neg_ne_zero.mpr h.interior using 1 <;> ring
  fin_cases c
  · change originalValue v N Y Z 0=FirstK2RankFour811.reducedCoefficients v N Y 1 0*((-v*(v^2*Y*Z-1)/(Z*(v^2-1)^2))*1)
    unfold originalValue
    rw [denominator_binding v N Y Z 0]
    simp [originalNumerator,factorDenominator,eval,originalNumerator0,FirstK2RankFour811.reducedCoefficients,FirstK2CoefficientRecipes811.coefficientMatrix]
  · change originalValue v N Y Z 0=FirstK2RankFour811.reducedCoefficients v N Y 1 0*((-v*(v^2*Y*Z-1)/(Z*(v^2-1)^2))*0)
    unfold originalValue
    rw [denominator_binding v N Y Z 0]
    simp [originalNumerator,factorDenominator,eval,originalNumerator0,FirstK2RankFour811.reducedCoefficients,FirstK2CoefficientRecipes811.coefficientMatrix]
  · change originalValue v N Y Z 0=FirstK2RankFour811.reducedCoefficients v N Y 1 0*(((v^2*N^2-Y)*(v^2*N^2-Z)/(N^2*Y*Z*v*(v^2-1)^2*(v^6*N^4-1)))*1)
    unfold originalValue
    rw [denominator_binding v N Y Z 0]
    simp [originalNumerator,factorDenominator,eval,originalNumerator0,FirstK2RankFour811.reducedCoefficients,FirstK2CoefficientRecipes811.coefficientMatrix]
  · change originalValue v N Y Z 0=FirstK2RankFour811.reducedCoefficients v N Y 1 0*(((v^2*N^2-Y)*(v^2*N^2-Z)/(N^2*Y*Z*v*(v^2-1)^2*(v^6*N^4-1)))*0)
    unfold originalValue
    rw [denominator_binding v N Y Z 0]
    simp [originalNumerator,factorDenominator,eval,originalNumerator0,FirstK2RankFour811.reducedCoefficients,FirstK2CoefficientRecipes811.coefficientMatrix]
  · change originalValue v N Y Z 0=FirstK2RankFour811.reducedCoefficients v N Y 1 1*((-v*(v^2*Y*Z-1)/(Z*(v^2-1)^2))*1)
    unfold originalValue
    rw [denominator_binding v N Y Z 0]
    simp [originalNumerator,factorDenominator,eval,originalNumerator0,FirstK2RankFour811.reducedCoefficients,FirstK2CoefficientRecipes811.coefficientMatrix]
  · change originalValue v N Y Z 0=FirstK2RankFour811.reducedCoefficients v N Y 1 1*((-v*(v^2*Y*Z-1)/(Z*(v^2-1)^2))*0)
    unfold originalValue
    rw [denominator_binding v N Y Z 0]
    simp [originalNumerator,factorDenominator,eval,originalNumerator0,FirstK2RankFour811.reducedCoefficients,FirstK2CoefficientRecipes811.coefficientMatrix]
  · change originalValue v N Y Z 0=FirstK2RankFour811.reducedCoefficients v N Y 1 1*(((v^2*N^2-Y)*(v^2*N^2-Z)/(N^2*Y*Z*v*(v^2-1)^2*(v^6*N^4-1)))*1)
    unfold originalValue
    rw [denominator_binding v N Y Z 0]
    simp [originalNumerator,factorDenominator,eval,originalNumerator0,FirstK2RankFour811.reducedCoefficients,FirstK2CoefficientRecipes811.coefficientMatrix]
  · change originalValue v N Y Z 0=FirstK2RankFour811.reducedCoefficients v N Y 1 1*(((v^2*N^2-Y)*(v^2*N^2-Z)/(N^2*Y*Z*v*(v^2-1)^2*(v^6*N^4-1)))*0)
    unfold originalValue
    rw [denominator_binding v N Y Z 0]
    simp [originalNumerator,factorDenominator,eval,originalNumerator0,FirstK2RankFour811.reducedCoefficients,FirstK2CoefficientRecipes811.coefficientMatrix]
  · change originalValue v N Y Z 0=FirstK2RankFour811.reducedCoefficients v N Y 1 2*((-v*(v^2*Y*Z-1)/(Z*(v^2-1)^2))*1)
    unfold originalValue
    rw [denominator_binding v N Y Z 0]
    simp [originalNumerator,factorDenominator,eval,originalNumerator0,FirstK2RankFour811.reducedCoefficients,FirstK2CoefficientRecipes811.coefficientMatrix]
  · change originalValue v N Y Z 0=FirstK2RankFour811.reducedCoefficients v N Y 1 2*((-v*(v^2*Y*Z-1)/(Z*(v^2-1)^2))*0)
    unfold originalValue
    rw [denominator_binding v N Y Z 0]
    simp [originalNumerator,factorDenominator,eval,originalNumerator0,FirstK2RankFour811.reducedCoefficients,FirstK2CoefficientRecipes811.coefficientMatrix]
  · change originalValue v N Y Z 0=FirstK2RankFour811.reducedCoefficients v N Y 1 2*(((v^2*N^2-Y)*(v^2*N^2-Z)/(N^2*Y*Z*v*(v^2-1)^2*(v^6*N^4-1)))*1)
    unfold originalValue
    rw [denominator_binding v N Y Z 0]
    simp [originalNumerator,factorDenominator,eval,originalNumerator0,FirstK2RankFour811.reducedCoefficients,FirstK2CoefficientRecipes811.coefficientMatrix]
  · change originalValue v N Y Z 0=FirstK2RankFour811.reducedCoefficients v N Y 1 2*(((v^2*N^2-Y)*(v^2*N^2-Z)/(N^2*Y*Z*v*(v^2-1)^2*(v^6*N^4-1)))*0)
    unfold originalValue
    rw [denominator_binding v N Y Z 0]
    simp [originalNumerator,factorDenominator,eval,originalNumerator0,FirstK2RankFour811.reducedCoefficients,FirstK2CoefficientRecipes811.coefficientMatrix]
  · change originalValue v N Y Z 0=FirstK2RankFour811.reducedCoefficients v N Y 1 3*((-v*(v^2*Y*Z-1)/(Z*(v^2-1)^2))*1)
    unfold originalValue
    rw [denominator_binding v N Y Z 0]
    simp [originalNumerator,factorDenominator,eval,originalNumerator0,FirstK2RankFour811.reducedCoefficients,FirstK2CoefficientRecipes811.coefficientMatrix]
  · change originalValue v N Y Z 0=FirstK2RankFour811.reducedCoefficients v N Y 1 3*((-v*(v^2*Y*Z-1)/(Z*(v^2-1)^2))*0)
    unfold originalValue
    rw [denominator_binding v N Y Z 0]
    simp [originalNumerator,factorDenominator,eval,originalNumerator0,FirstK2RankFour811.reducedCoefficients,FirstK2CoefficientRecipes811.coefficientMatrix]
  · change originalValue v N Y Z 0=FirstK2RankFour811.reducedCoefficients v N Y 1 3*(((v^2*N^2-Y)*(v^2*N^2-Z)/(N^2*Y*Z*v*(v^2-1)^2*(v^6*N^4-1)))*1)
    unfold originalValue
    rw [denominator_binding v N Y Z 0]
    simp [originalNumerator,factorDenominator,eval,originalNumerator0,FirstK2RankFour811.reducedCoefficients,FirstK2CoefficientRecipes811.coefficientMatrix]
  · change originalValue v N Y Z 0=FirstK2RankFour811.reducedCoefficients v N Y 1 3*(((v^2*N^2-Y)*(v^2*N^2-Z)/(N^2*Y*Z*v*(v^2-1)^2*(v^6*N^4-1)))*0)
    unfold originalValue
    rw [denominator_binding v N Y Z 0]
    simp [originalNumerator,factorDenominator,eval,originalNumerator0,FirstK2RankFour811.reducedCoefficients,FirstK2CoefficientRecipes811.coefficientMatrix]
  · change originalValue v N Y Z 25=FirstK2RankFour811.reducedCoefficients v N Y 1 4*((-v*(v^2*Y*Z-1)/(Z*(v^2-1)^2))*1)
    unfold originalValue
    rw [denominator_binding v N Y Z 25]
    simp [originalNumerator,factorDenominator,eval,originalNumerator25,FirstK2RankFour811.reducedCoefficients,FirstK2CoefficientRecipes811.coefficientMatrix]
    all_goals simp only [FirstK2CoefficientRecipes811.coefficient10,FirstK2CoefficientRecipes811.numerator10,FirstK2CoefficientRecipes811.denominator_binding10,FirstK2CoefficientRecipes811.factorDenominator10]
    all_goals field_simp (discharger := first
      | field_simp_discharge
      | exact h.v_ne
      | exact h.N_ne
      | exact h.x3_ne
      | exact hZ
      | simpa only [mul_comm,mul_left_comm,mul_assoc] using h.quantum
      | simpa only [mul_comm,mul_left_comm,mul_assoc] using h.color3
      | simpa only [mul_comm,mul_left_comm,mul_assoc] using h.self
      | simpa only [mul_comm,mul_left_comm,mul_assoc] using h.mixed
      | simpa only [mul_comm,mul_left_comm,mul_assoc] using h.interior
      | simpa only [mul_comm,mul_left_comm,mul_assoc] using hY
      | simpa only [mul_comm,mul_left_comm,mul_assoc] using hQ
      | simpa only [mul_comm,mul_left_comm,mul_assoc] using hT
      | simpa only [mul_comm,mul_left_comm,mul_assoc] using hminus
      | simpa only [mul_comm,mul_left_comm,mul_assoc] using hplus)
    all_goals ring
  · change originalValue v N Y Z 0=FirstK2RankFour811.reducedCoefficients v N Y 1 4*((-v*(v^2*Y*Z-1)/(Z*(v^2-1)^2))*0)
    unfold originalValue
    rw [denominator_binding v N Y Z 0]
    simp [originalNumerator,factorDenominator,eval,originalNumerator0,FirstK2RankFour811.reducedCoefficients,FirstK2CoefficientRecipes811.coefficientMatrix]
  · change originalValue v N Y Z 26=FirstK2RankFour811.reducedCoefficients v N Y 1 4*(((v^2*N^2-Y)*(v^2*N^2-Z)/(N^2*Y*Z*v*(v^2-1)^2*(v^6*N^4-1)))*1)
    unfold originalValue
    rw [denominator_binding v N Y Z 26]
    simp [originalNumerator,factorDenominator,eval,originalNumerator26,FirstK2RankFour811.reducedCoefficients,FirstK2CoefficientRecipes811.coefficientMatrix]
    all_goals simp only [FirstK2CoefficientRecipes811.coefficient10,FirstK2CoefficientRecipes811.numerator10,FirstK2CoefficientRecipes811.denominator_binding10,FirstK2CoefficientRecipes811.factorDenominator10]
    all_goals field_simp (discharger := first
      | field_simp_discharge
      | exact h.v_ne
      | exact h.N_ne
      | exact h.x3_ne
      | exact hZ
      | simpa only [mul_comm,mul_left_comm,mul_assoc] using h.quantum
      | simpa only [mul_comm,mul_left_comm,mul_assoc] using h.color3
      | simpa only [mul_comm,mul_left_comm,mul_assoc] using h.self
      | simpa only [mul_comm,mul_left_comm,mul_assoc] using h.mixed
      | simpa only [mul_comm,mul_left_comm,mul_assoc] using h.interior
      | simpa only [mul_comm,mul_left_comm,mul_assoc] using hY
      | simpa only [mul_comm,mul_left_comm,mul_assoc] using hQ
      | simpa only [mul_comm,mul_left_comm,mul_assoc] using hT
      | simpa only [mul_comm,mul_left_comm,mul_assoc] using hminus
      | simpa only [mul_comm,mul_left_comm,mul_assoc] using hplus)
    all_goals ring
  · change originalValue v N Y Z 0=FirstK2RankFour811.reducedCoefficients v N Y 1 4*(((v^2*N^2-Y)*(v^2*N^2-Z)/(N^2*Y*Z*v*(v^2-1)^2*(v^6*N^4-1)))*0)
    unfold originalValue
    rw [denominator_binding v N Y Z 0]
    simp [originalNumerator,factorDenominator,eval,originalNumerator0,FirstK2RankFour811.reducedCoefficients,FirstK2CoefficientRecipes811.coefficientMatrix]
  · change originalValue v N Y Z 0=FirstK2RankFour811.reducedCoefficients v N Y 1 5*((-v*(v^2*Y*Z-1)/(Z*(v^2-1)^2))*1)
    unfold originalValue
    rw [denominator_binding v N Y Z 0]
    simp [originalNumerator,factorDenominator,eval,originalNumerator0,FirstK2RankFour811.reducedCoefficients,FirstK2CoefficientRecipes811.coefficientMatrix]
  · change originalValue v N Y Z 0=FirstK2RankFour811.reducedCoefficients v N Y 1 5*((-v*(v^2*Y*Z-1)/(Z*(v^2-1)^2))*0)
    unfold originalValue
    rw [denominator_binding v N Y Z 0]
    simp [originalNumerator,factorDenominator,eval,originalNumerator0,FirstK2RankFour811.reducedCoefficients,FirstK2CoefficientRecipes811.coefficientMatrix]
  · change originalValue v N Y Z 0=FirstK2RankFour811.reducedCoefficients v N Y 1 5*(((v^2*N^2-Y)*(v^2*N^2-Z)/(N^2*Y*Z*v*(v^2-1)^2*(v^6*N^4-1)))*1)
    unfold originalValue
    rw [denominator_binding v N Y Z 0]
    simp [originalNumerator,factorDenominator,eval,originalNumerator0,FirstK2RankFour811.reducedCoefficients,FirstK2CoefficientRecipes811.coefficientMatrix]
  · change originalValue v N Y Z 0=FirstK2RankFour811.reducedCoefficients v N Y 1 5*(((v^2*N^2-Y)*(v^2*N^2-Z)/(N^2*Y*Z*v*(v^2-1)^2*(v^6*N^4-1)))*0)
    unfold originalValue
    rw [denominator_binding v N Y Z 0]
    simp [originalNumerator,factorDenominator,eval,originalNumerator0,FirstK2RankFour811.reducedCoefficients,FirstK2CoefficientRecipes811.coefficientMatrix]
  · change originalValue v N Y Z 27=FirstK2RankFour811.reducedCoefficients v N Y 1 6*((-v*(v^2*Y*Z-1)/(Z*(v^2-1)^2))*1)
    unfold originalValue
    rw [denominator_binding v N Y Z 27]
    simp [originalNumerator,factorDenominator,eval,originalNumerator27,FirstK2RankFour811.reducedCoefficients,FirstK2CoefficientRecipes811.coefficientMatrix]
    all_goals simp only [FirstK2CoefficientRecipes811.coefficient11,FirstK2CoefficientRecipes811.numerator11,FirstK2CoefficientRecipes811.denominator_binding11,FirstK2CoefficientRecipes811.factorDenominator11]
    all_goals field_simp (discharger := first
      | field_simp_discharge
      | exact h.v_ne
      | exact h.N_ne
      | exact h.x3_ne
      | exact hZ
      | simpa only [mul_comm,mul_left_comm,mul_assoc] using h.quantum
      | simpa only [mul_comm,mul_left_comm,mul_assoc] using h.color3
      | simpa only [mul_comm,mul_left_comm,mul_assoc] using h.self
      | simpa only [mul_comm,mul_left_comm,mul_assoc] using h.mixed
      | simpa only [mul_comm,mul_left_comm,mul_assoc] using h.interior
      | simpa only [mul_comm,mul_left_comm,mul_assoc] using hY
      | simpa only [mul_comm,mul_left_comm,mul_assoc] using hQ
      | simpa only [mul_comm,mul_left_comm,mul_assoc] using hT
      | simpa only [mul_comm,mul_left_comm,mul_assoc] using hminus
      | simpa only [mul_comm,mul_left_comm,mul_assoc] using hplus)
    all_goals ring
  · change originalValue v N Y Z 0=FirstK2RankFour811.reducedCoefficients v N Y 1 6*((-v*(v^2*Y*Z-1)/(Z*(v^2-1)^2))*0)
    unfold originalValue
    rw [denominator_binding v N Y Z 0]
    simp [originalNumerator,factorDenominator,eval,originalNumerator0,FirstK2RankFour811.reducedCoefficients,FirstK2CoefficientRecipes811.coefficientMatrix]
  · change originalValue v N Y Z 28=FirstK2RankFour811.reducedCoefficients v N Y 1 6*(((v^2*N^2-Y)*(v^2*N^2-Z)/(N^2*Y*Z*v*(v^2-1)^2*(v^6*N^4-1)))*1)
    unfold originalValue
    rw [denominator_binding v N Y Z 28]
    simp [originalNumerator,factorDenominator,eval,originalNumerator28,FirstK2RankFour811.reducedCoefficients,FirstK2CoefficientRecipes811.coefficientMatrix]
    all_goals simp only [FirstK2CoefficientRecipes811.coefficient11,FirstK2CoefficientRecipes811.numerator11,FirstK2CoefficientRecipes811.denominator_binding11,FirstK2CoefficientRecipes811.factorDenominator11]
    all_goals field_simp (discharger := first
      | field_simp_discharge
      | exact h.v_ne
      | exact h.N_ne
      | exact h.x3_ne
      | exact hZ
      | simpa only [mul_comm,mul_left_comm,mul_assoc] using h.quantum
      | simpa only [mul_comm,mul_left_comm,mul_assoc] using h.color3
      | simpa only [mul_comm,mul_left_comm,mul_assoc] using h.self
      | simpa only [mul_comm,mul_left_comm,mul_assoc] using h.mixed
      | simpa only [mul_comm,mul_left_comm,mul_assoc] using h.interior
      | simpa only [mul_comm,mul_left_comm,mul_assoc] using hY
      | simpa only [mul_comm,mul_left_comm,mul_assoc] using hQ
      | simpa only [mul_comm,mul_left_comm,mul_assoc] using hT
      | simpa only [mul_comm,mul_left_comm,mul_assoc] using hminus
      | simpa only [mul_comm,mul_left_comm,mul_assoc] using hplus)
    all_goals ring
  · change originalValue v N Y Z 0=FirstK2RankFour811.reducedCoefficients v N Y 1 6*(((v^2*N^2-Y)*(v^2*N^2-Z)/(N^2*Y*Z*v*(v^2-1)^2*(v^6*N^4-1)))*0)
    unfold originalValue
    rw [denominator_binding v N Y Z 0]
    simp [originalNumerator,factorDenominator,eval,originalNumerator0,FirstK2RankFour811.reducedCoefficients,FirstK2CoefficientRecipes811.coefficientMatrix]
  · change originalValue v N Y Z 29=FirstK2RankFour811.reducedCoefficients v N Y 1 7*((-v*(v^2*Y*Z-1)/(Z*(v^2-1)^2))*1)
    unfold originalValue
    rw [denominator_binding v N Y Z 29]
    simp [originalNumerator,factorDenominator,eval,originalNumerator29,FirstK2RankFour811.reducedCoefficients,FirstK2CoefficientRecipes811.coefficientMatrix]
    all_goals simp only [FirstK2CoefficientRecipes811.coefficient12,FirstK2CoefficientRecipes811.numerator12,FirstK2CoefficientRecipes811.denominator_binding12,FirstK2CoefficientRecipes811.factorDenominator12,FirstK2CoefficientRecipes811.coefficient14,FirstK2CoefficientRecipes811.numerator14,FirstK2CoefficientRecipes811.denominator_binding14,FirstK2CoefficientRecipes811.factorDenominator14]
    all_goals simp only [RankFourPrimitive811.gConst,RankFourPrimitive811.gSelf,
      RankFourPrimitiveBinding811.literalBirth,RankFourPrimitive811.literal_denominator,RankFourPrimitive811.common]
    all_goals field_simp (discharger := first
      | field_simp_discharge
      | exact h.v_ne
      | exact h.N_ne
      | exact h.x3_ne
      | exact hZ
      | simpa only [mul_comm,mul_left_comm,mul_assoc] using h.quantum
      | simpa only [mul_comm,mul_left_comm,mul_assoc] using h.color3
      | simpa only [mul_comm,mul_left_comm,mul_assoc] using h.self
      | simpa only [mul_comm,mul_left_comm,mul_assoc] using h.mixed
      | simpa only [mul_comm,mul_left_comm,mul_assoc] using h.interior
      | simpa only [mul_comm,mul_left_comm,mul_assoc] using hY
      | simpa only [mul_comm,mul_left_comm,mul_assoc] using hQ
      | simpa only [mul_comm,mul_left_comm,mul_assoc] using hT
      | simpa only [mul_comm,mul_left_comm,mul_assoc] using hminus
      | simpa only [mul_comm,mul_left_comm,mul_assoc] using hplus)
    all_goals ring
  · change originalValue v N Y Z 0=FirstK2RankFour811.reducedCoefficients v N Y 1 7*((-v*(v^2*Y*Z-1)/(Z*(v^2-1)^2))*0)
    unfold originalValue
    rw [denominator_binding v N Y Z 0]
    simp [originalNumerator,factorDenominator,eval,originalNumerator0,FirstK2RankFour811.reducedCoefficients,FirstK2CoefficientRecipes811.coefficientMatrix]
  · change originalValue v N Y Z 30=FirstK2RankFour811.reducedCoefficients v N Y 1 7*(((v^2*N^2-Y)*(v^2*N^2-Z)/(N^2*Y*Z*v*(v^2-1)^2*(v^6*N^4-1)))*1)
    unfold originalValue
    rw [denominator_binding v N Y Z 30]
    simp [originalNumerator,factorDenominator,eval,originalNumerator30,FirstK2RankFour811.reducedCoefficients,FirstK2CoefficientRecipes811.coefficientMatrix]
    all_goals simp only [FirstK2CoefficientRecipes811.coefficient12,FirstK2CoefficientRecipes811.numerator12,FirstK2CoefficientRecipes811.denominator_binding12,FirstK2CoefficientRecipes811.factorDenominator12,FirstK2CoefficientRecipes811.coefficient14,FirstK2CoefficientRecipes811.numerator14,FirstK2CoefficientRecipes811.denominator_binding14,FirstK2CoefficientRecipes811.factorDenominator14]
    all_goals simp only [RankFourPrimitive811.gConst,RankFourPrimitive811.gSelf,
      RankFourPrimitiveBinding811.literalBirth,RankFourPrimitive811.literal_denominator,RankFourPrimitive811.common]
    all_goals field_simp (discharger := first
      | field_simp_discharge
      | exact h.v_ne
      | exact h.N_ne
      | exact h.x3_ne
      | exact hZ
      | simpa only [mul_comm,mul_left_comm,mul_assoc] using h.quantum
      | simpa only [mul_comm,mul_left_comm,mul_assoc] using h.color3
      | simpa only [mul_comm,mul_left_comm,mul_assoc] using h.self
      | simpa only [mul_comm,mul_left_comm,mul_assoc] using h.mixed
      | simpa only [mul_comm,mul_left_comm,mul_assoc] using h.interior
      | simpa only [mul_comm,mul_left_comm,mul_assoc] using hY
      | simpa only [mul_comm,mul_left_comm,mul_assoc] using hQ
      | simpa only [mul_comm,mul_left_comm,mul_assoc] using hT
      | simpa only [mul_comm,mul_left_comm,mul_assoc] using hminus
      | simpa only [mul_comm,mul_left_comm,mul_assoc] using hplus)
    all_goals ring
  · change originalValue v N Y Z 0=FirstK2RankFour811.reducedCoefficients v N Y 1 7*(((v^2*N^2-Y)*(v^2*N^2-Z)/(N^2*Y*Z*v*(v^2-1)^2*(v^6*N^4-1)))*0)
    unfold originalValue
    rw [denominator_binding v N Y Z 0]
    simp [originalNumerator,factorDenominator,eval,originalNumerator0,FirstK2RankFour811.reducedCoefficients,FirstK2CoefficientRecipes811.coefficientMatrix]
  · change originalValue v N Y Z 0=FirstK2RankFour811.reducedCoefficients v N Y 1 8*((-v*(v^2*Y*Z-1)/(Z*(v^2-1)^2))*1)
    unfold originalValue
    rw [denominator_binding v N Y Z 0]
    simp [originalNumerator,factorDenominator,eval,originalNumerator0,FirstK2RankFour811.reducedCoefficients,FirstK2CoefficientRecipes811.coefficientMatrix]
  · change originalValue v N Y Z 0=FirstK2RankFour811.reducedCoefficients v N Y 1 8*((-v*(v^2*Y*Z-1)/(Z*(v^2-1)^2))*0)
    unfold originalValue
    rw [denominator_binding v N Y Z 0]
    simp [originalNumerator,factorDenominator,eval,originalNumerator0,FirstK2RankFour811.reducedCoefficients,FirstK2CoefficientRecipes811.coefficientMatrix]
  · change originalValue v N Y Z 0=FirstK2RankFour811.reducedCoefficients v N Y 1 8*(((v^2*N^2-Y)*(v^2*N^2-Z)/(N^2*Y*Z*v*(v^2-1)^2*(v^6*N^4-1)))*1)
    unfold originalValue
    rw [denominator_binding v N Y Z 0]
    simp [originalNumerator,factorDenominator,eval,originalNumerator0,FirstK2RankFour811.reducedCoefficients,FirstK2CoefficientRecipes811.coefficientMatrix]
  · change originalValue v N Y Z 0=FirstK2RankFour811.reducedCoefficients v N Y 1 8*(((v^2*N^2-Y)*(v^2*N^2-Z)/(N^2*Y*Z*v*(v^2-1)^2*(v^6*N^4-1)))*0)
    unfold originalValue
    rw [denominator_binding v N Y Z 0]
    simp [originalNumerator,factorDenominator,eval,originalNumerator0,FirstK2RankFour811.reducedCoefficients,FirstK2CoefficientRecipes811.coefficientMatrix]
  · change originalValue v N Y Z 31=FirstK2RankFour811.reducedCoefficients v N Y 1 9*((-v*(v^2*Y*Z-1)/(Z*(v^2-1)^2))*1)
    unfold originalValue
    rw [denominator_binding v N Y Z 31]
    simp [originalNumerator,factorDenominator,eval,originalNumerator31,FirstK2RankFour811.reducedCoefficients,FirstK2CoefficientRecipes811.coefficientMatrix]
    all_goals simp only [FirstK2CoefficientRecipes811.coefficient13,FirstK2CoefficientRecipes811.numerator13,FirstK2CoefficientRecipes811.denominator_binding13,FirstK2CoefficientRecipes811.factorDenominator13,FirstK2CoefficientRecipes811.coefficient14,FirstK2CoefficientRecipes811.numerator14,FirstK2CoefficientRecipes811.denominator_binding14,FirstK2CoefficientRecipes811.factorDenominator14]
    all_goals simp only [RankFourPrimitive811.gConst,RankFourPrimitive811.gSelf,
      RankFourPrimitiveBinding811.literalBirth,RankFourPrimitive811.literal_denominator,RankFourPrimitive811.common]
    all_goals field_simp (discharger := first
      | field_simp_discharge
      | exact h.v_ne
      | exact h.N_ne
      | exact h.x3_ne
      | exact hZ
      | simpa only [mul_comm,mul_left_comm,mul_assoc] using h.quantum
      | simpa only [mul_comm,mul_left_comm,mul_assoc] using h.color3
      | simpa only [mul_comm,mul_left_comm,mul_assoc] using h.self
      | simpa only [mul_comm,mul_left_comm,mul_assoc] using h.mixed
      | simpa only [mul_comm,mul_left_comm,mul_assoc] using h.interior
      | simpa only [mul_comm,mul_left_comm,mul_assoc] using hY
      | simpa only [mul_comm,mul_left_comm,mul_assoc] using hQ
      | simpa only [mul_comm,mul_left_comm,mul_assoc] using hT
      | simpa only [mul_comm,mul_left_comm,mul_assoc] using hminus
      | simpa only [mul_comm,mul_left_comm,mul_assoc] using hplus)
    all_goals ring
  · change originalValue v N Y Z 0=FirstK2RankFour811.reducedCoefficients v N Y 1 9*((-v*(v^2*Y*Z-1)/(Z*(v^2-1)^2))*0)
    unfold originalValue
    rw [denominator_binding v N Y Z 0]
    simp [originalNumerator,factorDenominator,eval,originalNumerator0,FirstK2RankFour811.reducedCoefficients,FirstK2CoefficientRecipes811.coefficientMatrix]
  · change originalValue v N Y Z 32=FirstK2RankFour811.reducedCoefficients v N Y 1 9*(((v^2*N^2-Y)*(v^2*N^2-Z)/(N^2*Y*Z*v*(v^2-1)^2*(v^6*N^4-1)))*1)
    unfold originalValue
    rw [denominator_binding v N Y Z 32]
    simp [originalNumerator,factorDenominator,eval,originalNumerator32,FirstK2RankFour811.reducedCoefficients,FirstK2CoefficientRecipes811.coefficientMatrix]
    all_goals simp only [FirstK2CoefficientRecipes811.coefficient13,FirstK2CoefficientRecipes811.numerator13,FirstK2CoefficientRecipes811.denominator_binding13,FirstK2CoefficientRecipes811.factorDenominator13,FirstK2CoefficientRecipes811.coefficient14,FirstK2CoefficientRecipes811.numerator14,FirstK2CoefficientRecipes811.denominator_binding14,FirstK2CoefficientRecipes811.factorDenominator14]
    all_goals simp only [RankFourPrimitive811.gConst,RankFourPrimitive811.gSelf,
      RankFourPrimitiveBinding811.literalBirth,RankFourPrimitive811.literal_denominator,RankFourPrimitive811.common]
    all_goals field_simp (discharger := first
      | field_simp_discharge
      | exact h.v_ne
      | exact h.N_ne
      | exact h.x3_ne
      | exact hZ
      | simpa only [mul_comm,mul_left_comm,mul_assoc] using h.quantum
      | simpa only [mul_comm,mul_left_comm,mul_assoc] using h.color3
      | simpa only [mul_comm,mul_left_comm,mul_assoc] using h.self
      | simpa only [mul_comm,mul_left_comm,mul_assoc] using h.mixed
      | simpa only [mul_comm,mul_left_comm,mul_assoc] using h.interior
      | simpa only [mul_comm,mul_left_comm,mul_assoc] using hY
      | simpa only [mul_comm,mul_left_comm,mul_assoc] using hQ
      | simpa only [mul_comm,mul_left_comm,mul_assoc] using hT
      | simpa only [mul_comm,mul_left_comm,mul_assoc] using hminus
      | simpa only [mul_comm,mul_left_comm,mul_assoc] using hplus)
    all_goals ring
  · change originalValue v N Y Z 0=FirstK2RankFour811.reducedCoefficients v N Y 1 9*(((v^2*N^2-Y)*(v^2*N^2-Z)/(N^2*Y*Z*v*(v^2-1)^2*(v^6*N^4-1)))*0)
    unfold originalValue
    rw [denominator_binding v N Y Z 0]
    simp [originalNumerator,factorDenominator,eval,originalNumerator0,FirstK2RankFour811.reducedCoefficients,FirstK2CoefficientRecipes811.coefficientMatrix]
  · change originalValue v N Y Z 33=FirstK2RankFour811.reducedCoefficients v N Y 1 10*((-v*(v^2*Y*Z-1)/(Z*(v^2-1)^2))*1)
    unfold originalValue
    rw [denominator_binding v N Y Z 33]
    simp [originalNumerator,factorDenominator,eval,originalNumerator33,FirstK2RankFour811.reducedCoefficients,FirstK2CoefficientRecipes811.coefficientMatrix]
    all_goals simp only [FirstK2CoefficientRecipes811.coefficient14,FirstK2CoefficientRecipes811.numerator14,FirstK2CoefficientRecipes811.denominator_binding14,FirstK2CoefficientRecipes811.factorDenominator14]
    all_goals simp only [RankFourPrimitive811.gConst,RankFourPrimitive811.gSelf,
      RankFourPrimitiveBinding811.literalBirth,RankFourPrimitive811.literal_denominator,RankFourPrimitive811.common]
    all_goals field_simp (discharger := first
      | field_simp_discharge
      | exact h.v_ne
      | exact h.N_ne
      | exact h.x3_ne
      | exact hZ
      | simpa only [mul_comm,mul_left_comm,mul_assoc] using h.quantum
      | simpa only [mul_comm,mul_left_comm,mul_assoc] using h.color3
      | simpa only [mul_comm,mul_left_comm,mul_assoc] using h.self
      | simpa only [mul_comm,mul_left_comm,mul_assoc] using h.mixed
      | simpa only [mul_comm,mul_left_comm,mul_assoc] using h.interior
      | simpa only [mul_comm,mul_left_comm,mul_assoc] using hY
      | simpa only [mul_comm,mul_left_comm,mul_assoc] using hQ
      | simpa only [mul_comm,mul_left_comm,mul_assoc] using hT
      | simpa only [mul_comm,mul_left_comm,mul_assoc] using hminus
      | simpa only [mul_comm,mul_left_comm,mul_assoc] using hplus)
    all_goals ring
  · change originalValue v N Y Z 0=FirstK2RankFour811.reducedCoefficients v N Y 1 10*((-v*(v^2*Y*Z-1)/(Z*(v^2-1)^2))*0)
    unfold originalValue
    rw [denominator_binding v N Y Z 0]
    simp [originalNumerator,factorDenominator,eval,originalNumerator0,FirstK2RankFour811.reducedCoefficients,FirstK2CoefficientRecipes811.coefficientMatrix]
  · change originalValue v N Y Z 34=FirstK2RankFour811.reducedCoefficients v N Y 1 10*(((v^2*N^2-Y)*(v^2*N^2-Z)/(N^2*Y*Z*v*(v^2-1)^2*(v^6*N^4-1)))*1)
    unfold originalValue
    rw [denominator_binding v N Y Z 34]
    simp [originalNumerator,factorDenominator,eval,originalNumerator34,FirstK2RankFour811.reducedCoefficients,FirstK2CoefficientRecipes811.coefficientMatrix]
    all_goals simp only [FirstK2CoefficientRecipes811.coefficient14,FirstK2CoefficientRecipes811.numerator14,FirstK2CoefficientRecipes811.denominator_binding14,FirstK2CoefficientRecipes811.factorDenominator14]
    all_goals simp only [RankFourPrimitive811.gConst,RankFourPrimitive811.gSelf,
      RankFourPrimitiveBinding811.literalBirth,RankFourPrimitive811.literal_denominator,RankFourPrimitive811.common]
    all_goals field_simp (discharger := first
      | field_simp_discharge
      | exact h.v_ne
      | exact h.N_ne
      | exact h.x3_ne
      | exact hZ
      | simpa only [mul_comm,mul_left_comm,mul_assoc] using h.quantum
      | simpa only [mul_comm,mul_left_comm,mul_assoc] using h.color3
      | simpa only [mul_comm,mul_left_comm,mul_assoc] using h.self
      | simpa only [mul_comm,mul_left_comm,mul_assoc] using h.mixed
      | simpa only [mul_comm,mul_left_comm,mul_assoc] using h.interior
      | simpa only [mul_comm,mul_left_comm,mul_assoc] using hY
      | simpa only [mul_comm,mul_left_comm,mul_assoc] using hQ
      | simpa only [mul_comm,mul_left_comm,mul_assoc] using hT
      | simpa only [mul_comm,mul_left_comm,mul_assoc] using hminus
      | simpa only [mul_comm,mul_left_comm,mul_assoc] using hplus)
    all_goals ring
  · change originalValue v N Y Z 0=FirstK2RankFour811.reducedCoefficients v N Y 1 10*(((v^2*N^2-Y)*(v^2*N^2-Z)/(N^2*Y*Z*v*(v^2-1)^2*(v^6*N^4-1)))*0)
    unfold originalValue
    rw [denominator_binding v N Y Z 0]
    simp [originalNumerator,factorDenominator,eval,originalNumerator0,FirstK2RankFour811.reducedCoefficients,FirstK2CoefficientRecipes811.coefficientMatrix]
#print axioms original_binding
end
end JonesRec.Holonomic.FirstK2RemainingRows811.R1T0

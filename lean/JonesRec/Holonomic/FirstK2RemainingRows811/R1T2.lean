import JonesRec.Holonomic.FirstK2RemainingRows811.Definitions

namespace JonesRec.Holonomic.FirstK2RemainingRows811.R1T2
open Recon.PolynomialCircuit
open scoped Matrix BigOperators
noncomputable section
variable {K : Type*} [Field K]
set_option maxHeartbeats 3000000
set_option maxRecDepth 100000
theorem original_binding (v N Y Z : K) (h : ThirdSourceIndex811.Regular v N 1 Y)
    (hZ : Z ≠ 0) (hQ : v^2*N^2-1 ≠ 0) (hT : v^4*N^2-1 ≠ 0) (c : Fin 44) :
    originalRemaining v N Y Z 1 2 c=targetEntry v N Y Z 1 2 c := by
  have hminus := (split_color3 v N Y h).1
  have hplus := (split_color3 v N Y h).2
  have hY : Y-N^2 ≠ 0 := by convert neg_ne_zero.mpr h.interior using 1 <;> ring
  fin_cases c
  · change originalValue v N Y Z 0=FirstK2RankFour811.reducedCoefficients v N Y 1 0*(0*1)
    unfold originalValue
    rw [denominator_binding v N Y Z 0]
    simp [originalNumerator,factorDenominator,eval,originalNumerator0,FirstK2RankFour811.reducedCoefficients,FirstK2CoefficientRecipes811.coefficientMatrix]
  · change originalValue v N Y Z 0=FirstK2RankFour811.reducedCoefficients v N Y 1 0*(0*0)
    unfold originalValue
    rw [denominator_binding v N Y Z 0]
    simp [originalNumerator,factorDenominator,eval,originalNumerator0,FirstK2RankFour811.reducedCoefficients,FirstK2CoefficientRecipes811.coefficientMatrix]
  · change originalValue v N Y Z 0=FirstK2RankFour811.reducedCoefficients v N Y 1 0*(((v^2*N^2-Y)*(v^4*N^2*Y-1)/(N^2*Y*v*(v^2-1)^2))*1)
    unfold originalValue
    rw [denominator_binding v N Y Z 0]
    simp [originalNumerator,factorDenominator,eval,originalNumerator0,FirstK2RankFour811.reducedCoefficients,FirstK2CoefficientRecipes811.coefficientMatrix]
  · change originalValue v N Y Z 0=FirstK2RankFour811.reducedCoefficients v N Y 1 0*(((v^2*N^2-Y)*(v^4*N^2*Y-1)/(N^2*Y*v*(v^2-1)^2))*0)
    unfold originalValue
    rw [denominator_binding v N Y Z 0]
    simp [originalNumerator,factorDenominator,eval,originalNumerator0,FirstK2RankFour811.reducedCoefficients,FirstK2CoefficientRecipes811.coefficientMatrix]
  · change originalValue v N Y Z 0=FirstK2RankFour811.reducedCoefficients v N Y 1 1*(0*1)
    unfold originalValue
    rw [denominator_binding v N Y Z 0]
    simp [originalNumerator,factorDenominator,eval,originalNumerator0,FirstK2RankFour811.reducedCoefficients,FirstK2CoefficientRecipes811.coefficientMatrix]
  · change originalValue v N Y Z 0=FirstK2RankFour811.reducedCoefficients v N Y 1 1*(0*0)
    unfold originalValue
    rw [denominator_binding v N Y Z 0]
    simp [originalNumerator,factorDenominator,eval,originalNumerator0,FirstK2RankFour811.reducedCoefficients,FirstK2CoefficientRecipes811.coefficientMatrix]
  · change originalValue v N Y Z 0=FirstK2RankFour811.reducedCoefficients v N Y 1 1*(((v^2*N^2-Y)*(v^4*N^2*Y-1)/(N^2*Y*v*(v^2-1)^2))*1)
    unfold originalValue
    rw [denominator_binding v N Y Z 0]
    simp [originalNumerator,factorDenominator,eval,originalNumerator0,FirstK2RankFour811.reducedCoefficients,FirstK2CoefficientRecipes811.coefficientMatrix]
  · change originalValue v N Y Z 0=FirstK2RankFour811.reducedCoefficients v N Y 1 1*(((v^2*N^2-Y)*(v^4*N^2*Y-1)/(N^2*Y*v*(v^2-1)^2))*0)
    unfold originalValue
    rw [denominator_binding v N Y Z 0]
    simp [originalNumerator,factorDenominator,eval,originalNumerator0,FirstK2RankFour811.reducedCoefficients,FirstK2CoefficientRecipes811.coefficientMatrix]
  · change originalValue v N Y Z 0=FirstK2RankFour811.reducedCoefficients v N Y 1 2*(0*1)
    unfold originalValue
    rw [denominator_binding v N Y Z 0]
    simp [originalNumerator,factorDenominator,eval,originalNumerator0,FirstK2RankFour811.reducedCoefficients,FirstK2CoefficientRecipes811.coefficientMatrix]
  · change originalValue v N Y Z 0=FirstK2RankFour811.reducedCoefficients v N Y 1 2*(0*0)
    unfold originalValue
    rw [denominator_binding v N Y Z 0]
    simp [originalNumerator,factorDenominator,eval,originalNumerator0,FirstK2RankFour811.reducedCoefficients,FirstK2CoefficientRecipes811.coefficientMatrix]
  · change originalValue v N Y Z 0=FirstK2RankFour811.reducedCoefficients v N Y 1 2*(((v^2*N^2-Y)*(v^4*N^2*Y-1)/(N^2*Y*v*(v^2-1)^2))*1)
    unfold originalValue
    rw [denominator_binding v N Y Z 0]
    simp [originalNumerator,factorDenominator,eval,originalNumerator0,FirstK2RankFour811.reducedCoefficients,FirstK2CoefficientRecipes811.coefficientMatrix]
  · change originalValue v N Y Z 0=FirstK2RankFour811.reducedCoefficients v N Y 1 2*(((v^2*N^2-Y)*(v^4*N^2*Y-1)/(N^2*Y*v*(v^2-1)^2))*0)
    unfold originalValue
    rw [denominator_binding v N Y Z 0]
    simp [originalNumerator,factorDenominator,eval,originalNumerator0,FirstK2RankFour811.reducedCoefficients,FirstK2CoefficientRecipes811.coefficientMatrix]
  · change originalValue v N Y Z 0=FirstK2RankFour811.reducedCoefficients v N Y 1 3*(0*1)
    unfold originalValue
    rw [denominator_binding v N Y Z 0]
    simp [originalNumerator,factorDenominator,eval,originalNumerator0,FirstK2RankFour811.reducedCoefficients,FirstK2CoefficientRecipes811.coefficientMatrix]
  · change originalValue v N Y Z 0=FirstK2RankFour811.reducedCoefficients v N Y 1 3*(0*0)
    unfold originalValue
    rw [denominator_binding v N Y Z 0]
    simp [originalNumerator,factorDenominator,eval,originalNumerator0,FirstK2RankFour811.reducedCoefficients,FirstK2CoefficientRecipes811.coefficientMatrix]
  · change originalValue v N Y Z 0=FirstK2RankFour811.reducedCoefficients v N Y 1 3*(((v^2*N^2-Y)*(v^4*N^2*Y-1)/(N^2*Y*v*(v^2-1)^2))*1)
    unfold originalValue
    rw [denominator_binding v N Y Z 0]
    simp [originalNumerator,factorDenominator,eval,originalNumerator0,FirstK2RankFour811.reducedCoefficients,FirstK2CoefficientRecipes811.coefficientMatrix]
  · change originalValue v N Y Z 0=FirstK2RankFour811.reducedCoefficients v N Y 1 3*(((v^2*N^2-Y)*(v^4*N^2*Y-1)/(N^2*Y*v*(v^2-1)^2))*0)
    unfold originalValue
    rw [denominator_binding v N Y Z 0]
    simp [originalNumerator,factorDenominator,eval,originalNumerator0,FirstK2RankFour811.reducedCoefficients,FirstK2CoefficientRecipes811.coefficientMatrix]
  · change originalValue v N Y Z 0=FirstK2RankFour811.reducedCoefficients v N Y 1 4*(0*1)
    unfold originalValue
    rw [denominator_binding v N Y Z 0]
    simp [originalNumerator,factorDenominator,eval,originalNumerator0,FirstK2RankFour811.reducedCoefficients,FirstK2CoefficientRecipes811.coefficientMatrix]
  · change originalValue v N Y Z 0=FirstK2RankFour811.reducedCoefficients v N Y 1 4*(0*0)
    unfold originalValue
    rw [denominator_binding v N Y Z 0]
    simp [originalNumerator,factorDenominator,eval,originalNumerator0,FirstK2RankFour811.reducedCoefficients,FirstK2CoefficientRecipes811.coefficientMatrix]
  · change originalValue v N Y Z 35=FirstK2RankFour811.reducedCoefficients v N Y 1 4*(((v^2*N^2-Y)*(v^4*N^2*Y-1)/(N^2*Y*v*(v^2-1)^2))*1)
    unfold originalValue
    rw [denominator_binding v N Y Z 35]
    simp [originalNumerator,factorDenominator,eval,originalNumerator35,FirstK2RankFour811.reducedCoefficients,FirstK2CoefficientRecipes811.coefficientMatrix]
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
  · change originalValue v N Y Z 0=FirstK2RankFour811.reducedCoefficients v N Y 1 4*(((v^2*N^2-Y)*(v^4*N^2*Y-1)/(N^2*Y*v*(v^2-1)^2))*0)
    unfold originalValue
    rw [denominator_binding v N Y Z 0]
    simp [originalNumerator,factorDenominator,eval,originalNumerator0,FirstK2RankFour811.reducedCoefficients,FirstK2CoefficientRecipes811.coefficientMatrix]
  · change originalValue v N Y Z 0=FirstK2RankFour811.reducedCoefficients v N Y 1 5*(0*1)
    unfold originalValue
    rw [denominator_binding v N Y Z 0]
    simp [originalNumerator,factorDenominator,eval,originalNumerator0,FirstK2RankFour811.reducedCoefficients,FirstK2CoefficientRecipes811.coefficientMatrix]
  · change originalValue v N Y Z 0=FirstK2RankFour811.reducedCoefficients v N Y 1 5*(0*0)
    unfold originalValue
    rw [denominator_binding v N Y Z 0]
    simp [originalNumerator,factorDenominator,eval,originalNumerator0,FirstK2RankFour811.reducedCoefficients,FirstK2CoefficientRecipes811.coefficientMatrix]
  · change originalValue v N Y Z 0=FirstK2RankFour811.reducedCoefficients v N Y 1 5*(((v^2*N^2-Y)*(v^4*N^2*Y-1)/(N^2*Y*v*(v^2-1)^2))*1)
    unfold originalValue
    rw [denominator_binding v N Y Z 0]
    simp [originalNumerator,factorDenominator,eval,originalNumerator0,FirstK2RankFour811.reducedCoefficients,FirstK2CoefficientRecipes811.coefficientMatrix]
  · change originalValue v N Y Z 0=FirstK2RankFour811.reducedCoefficients v N Y 1 5*(((v^2*N^2-Y)*(v^4*N^2*Y-1)/(N^2*Y*v*(v^2-1)^2))*0)
    unfold originalValue
    rw [denominator_binding v N Y Z 0]
    simp [originalNumerator,factorDenominator,eval,originalNumerator0,FirstK2RankFour811.reducedCoefficients,FirstK2CoefficientRecipes811.coefficientMatrix]
  · change originalValue v N Y Z 0=FirstK2RankFour811.reducedCoefficients v N Y 1 6*(0*1)
    unfold originalValue
    rw [denominator_binding v N Y Z 0]
    simp [originalNumerator,factorDenominator,eval,originalNumerator0,FirstK2RankFour811.reducedCoefficients,FirstK2CoefficientRecipes811.coefficientMatrix]
  · change originalValue v N Y Z 0=FirstK2RankFour811.reducedCoefficients v N Y 1 6*(0*0)
    unfold originalValue
    rw [denominator_binding v N Y Z 0]
    simp [originalNumerator,factorDenominator,eval,originalNumerator0,FirstK2RankFour811.reducedCoefficients,FirstK2CoefficientRecipes811.coefficientMatrix]
  · change originalValue v N Y Z 36=FirstK2RankFour811.reducedCoefficients v N Y 1 6*(((v^2*N^2-Y)*(v^4*N^2*Y-1)/(N^2*Y*v*(v^2-1)^2))*1)
    unfold originalValue
    rw [denominator_binding v N Y Z 36]
    simp [originalNumerator,factorDenominator,eval,originalNumerator36,FirstK2RankFour811.reducedCoefficients,FirstK2CoefficientRecipes811.coefficientMatrix]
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
  · change originalValue v N Y Z 0=FirstK2RankFour811.reducedCoefficients v N Y 1 6*(((v^2*N^2-Y)*(v^4*N^2*Y-1)/(N^2*Y*v*(v^2-1)^2))*0)
    unfold originalValue
    rw [denominator_binding v N Y Z 0]
    simp [originalNumerator,factorDenominator,eval,originalNumerator0,FirstK2RankFour811.reducedCoefficients,FirstK2CoefficientRecipes811.coefficientMatrix]
  · change originalValue v N Y Z 0=FirstK2RankFour811.reducedCoefficients v N Y 1 7*(0*1)
    unfold originalValue
    rw [denominator_binding v N Y Z 0]
    simp [originalNumerator,factorDenominator,eval,originalNumerator0,FirstK2RankFour811.reducedCoefficients,FirstK2CoefficientRecipes811.coefficientMatrix]
  · change originalValue v N Y Z 0=FirstK2RankFour811.reducedCoefficients v N Y 1 7*(0*0)
    unfold originalValue
    rw [denominator_binding v N Y Z 0]
    simp [originalNumerator,factorDenominator,eval,originalNumerator0,FirstK2RankFour811.reducedCoefficients,FirstK2CoefficientRecipes811.coefficientMatrix]
  · change originalValue v N Y Z 37=FirstK2RankFour811.reducedCoefficients v N Y 1 7*(((v^2*N^2-Y)*(v^4*N^2*Y-1)/(N^2*Y*v*(v^2-1)^2))*1)
    unfold originalValue
    rw [denominator_binding v N Y Z 37]
    simp [originalNumerator,factorDenominator,eval,originalNumerator37,FirstK2RankFour811.reducedCoefficients,FirstK2CoefficientRecipes811.coefficientMatrix]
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
  · change originalValue v N Y Z 0=FirstK2RankFour811.reducedCoefficients v N Y 1 7*(((v^2*N^2-Y)*(v^4*N^2*Y-1)/(N^2*Y*v*(v^2-1)^2))*0)
    unfold originalValue
    rw [denominator_binding v N Y Z 0]
    simp [originalNumerator,factorDenominator,eval,originalNumerator0,FirstK2RankFour811.reducedCoefficients,FirstK2CoefficientRecipes811.coefficientMatrix]
  · change originalValue v N Y Z 0=FirstK2RankFour811.reducedCoefficients v N Y 1 8*(0*1)
    unfold originalValue
    rw [denominator_binding v N Y Z 0]
    simp [originalNumerator,factorDenominator,eval,originalNumerator0,FirstK2RankFour811.reducedCoefficients,FirstK2CoefficientRecipes811.coefficientMatrix]
  · change originalValue v N Y Z 0=FirstK2RankFour811.reducedCoefficients v N Y 1 8*(0*0)
    unfold originalValue
    rw [denominator_binding v N Y Z 0]
    simp [originalNumerator,factorDenominator,eval,originalNumerator0,FirstK2RankFour811.reducedCoefficients,FirstK2CoefficientRecipes811.coefficientMatrix]
  · change originalValue v N Y Z 0=FirstK2RankFour811.reducedCoefficients v N Y 1 8*(((v^2*N^2-Y)*(v^4*N^2*Y-1)/(N^2*Y*v*(v^2-1)^2))*1)
    unfold originalValue
    rw [denominator_binding v N Y Z 0]
    simp [originalNumerator,factorDenominator,eval,originalNumerator0,FirstK2RankFour811.reducedCoefficients,FirstK2CoefficientRecipes811.coefficientMatrix]
  · change originalValue v N Y Z 0=FirstK2RankFour811.reducedCoefficients v N Y 1 8*(((v^2*N^2-Y)*(v^4*N^2*Y-1)/(N^2*Y*v*(v^2-1)^2))*0)
    unfold originalValue
    rw [denominator_binding v N Y Z 0]
    simp [originalNumerator,factorDenominator,eval,originalNumerator0,FirstK2RankFour811.reducedCoefficients,FirstK2CoefficientRecipes811.coefficientMatrix]
  · change originalValue v N Y Z 0=FirstK2RankFour811.reducedCoefficients v N Y 1 9*(0*1)
    unfold originalValue
    rw [denominator_binding v N Y Z 0]
    simp [originalNumerator,factorDenominator,eval,originalNumerator0,FirstK2RankFour811.reducedCoefficients,FirstK2CoefficientRecipes811.coefficientMatrix]
  · change originalValue v N Y Z 0=FirstK2RankFour811.reducedCoefficients v N Y 1 9*(0*0)
    unfold originalValue
    rw [denominator_binding v N Y Z 0]
    simp [originalNumerator,factorDenominator,eval,originalNumerator0,FirstK2RankFour811.reducedCoefficients,FirstK2CoefficientRecipes811.coefficientMatrix]
  · change originalValue v N Y Z 38=FirstK2RankFour811.reducedCoefficients v N Y 1 9*(((v^2*N^2-Y)*(v^4*N^2*Y-1)/(N^2*Y*v*(v^2-1)^2))*1)
    unfold originalValue
    rw [denominator_binding v N Y Z 38]
    simp [originalNumerator,factorDenominator,eval,originalNumerator38,FirstK2RankFour811.reducedCoefficients,FirstK2CoefficientRecipes811.coefficientMatrix]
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
  · change originalValue v N Y Z 0=FirstK2RankFour811.reducedCoefficients v N Y 1 9*(((v^2*N^2-Y)*(v^4*N^2*Y-1)/(N^2*Y*v*(v^2-1)^2))*0)
    unfold originalValue
    rw [denominator_binding v N Y Z 0]
    simp [originalNumerator,factorDenominator,eval,originalNumerator0,FirstK2RankFour811.reducedCoefficients,FirstK2CoefficientRecipes811.coefficientMatrix]
  · change originalValue v N Y Z 0=FirstK2RankFour811.reducedCoefficients v N Y 1 10*(0*1)
    unfold originalValue
    rw [denominator_binding v N Y Z 0]
    simp [originalNumerator,factorDenominator,eval,originalNumerator0,FirstK2RankFour811.reducedCoefficients,FirstK2CoefficientRecipes811.coefficientMatrix]
  · change originalValue v N Y Z 0=FirstK2RankFour811.reducedCoefficients v N Y 1 10*(0*0)
    unfold originalValue
    rw [denominator_binding v N Y Z 0]
    simp [originalNumerator,factorDenominator,eval,originalNumerator0,FirstK2RankFour811.reducedCoefficients,FirstK2CoefficientRecipes811.coefficientMatrix]
  · change originalValue v N Y Z 39=FirstK2RankFour811.reducedCoefficients v N Y 1 10*(((v^2*N^2-Y)*(v^4*N^2*Y-1)/(N^2*Y*v*(v^2-1)^2))*1)
    unfold originalValue
    rw [denominator_binding v N Y Z 39]
    simp [originalNumerator,factorDenominator,eval,originalNumerator39,FirstK2RankFour811.reducedCoefficients,FirstK2CoefficientRecipes811.coefficientMatrix]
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
  · change originalValue v N Y Z 0=FirstK2RankFour811.reducedCoefficients v N Y 1 10*(((v^2*N^2-Y)*(v^4*N^2*Y-1)/(N^2*Y*v*(v^2-1)^2))*0)
    unfold originalValue
    rw [denominator_binding v N Y Z 0]
    simp [originalNumerator,factorDenominator,eval,originalNumerator0,FirstK2RankFour811.reducedCoefficients,FirstK2CoefficientRecipes811.coefficientMatrix]
#print axioms original_binding
end
end JonesRec.Holonomic.FirstK2RemainingRows811.R1T2

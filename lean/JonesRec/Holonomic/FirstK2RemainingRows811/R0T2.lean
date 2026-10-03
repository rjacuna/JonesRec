import JonesRec.Holonomic.FirstK2RemainingRows811.Definitions

namespace JonesRec.Holonomic.FirstK2RemainingRows811.R0T2
open Recon.PolynomialCircuit
open scoped Matrix BigOperators
noncomputable section
variable {K : Type*} [Field K]
set_option maxHeartbeats 3000000
set_option maxRecDepth 100000
theorem original_binding (v N Y Z : K) (h : ThirdSourceIndex811.Regular v N 1 Y)
    (hZ : Z ≠ 0) (hQ : v^2*N^2-1 ≠ 0) (hT : v^4*N^2-1 ≠ 0) (c : Fin 44) :
    originalRemaining v N Y Z 0 2 c=targetEntry v N Y Z 0 2 c := by
  have hminus := (split_color3 v N Y h).1
  have hplus := (split_color3 v N Y h).2
  have hY : Y-N^2 ≠ 0 := by convert neg_ne_zero.mpr h.interior using 1 <;> ring
  fin_cases c
  · change originalValue v N Y Z 0=FirstK2RankFour811.reducedCoefficients v N Y 0 0*(0*1)
    unfold originalValue
    rw [denominator_binding v N Y Z 0]
    simp [originalNumerator,factorDenominator,eval,originalNumerator0,FirstK2RankFour811.reducedCoefficients,FirstK2CoefficientRecipes811.coefficientMatrix]
  · change originalValue v N Y Z 0=FirstK2RankFour811.reducedCoefficients v N Y 0 0*(0*0)
    unfold originalValue
    rw [denominator_binding v N Y Z 0]
    simp [originalNumerator,factorDenominator,eval,originalNumerator0,FirstK2RankFour811.reducedCoefficients,FirstK2CoefficientRecipes811.coefficientMatrix]
  · change originalValue v N Y Z 17=FirstK2RankFour811.reducedCoefficients v N Y 0 0*(((v^2*N^2-Y)*(v^4*N^2*Y-1)/(N^2*Y*v*(v^2-1)^2))*1)
    unfold originalValue
    rw [denominator_binding v N Y Z 17]
    simp [originalNumerator,factorDenominator,eval,originalNumerator17,FirstK2RankFour811.reducedCoefficients,FirstK2CoefficientRecipes811.coefficientMatrix]
    all_goals simp only [FirstK2CoefficientRecipes811.coefficient0,FirstK2CoefficientRecipes811.numerator0,FirstK2CoefficientRecipes811.denominator_binding0,FirstK2CoefficientRecipes811.factorDenominator0]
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
  · change originalValue v N Y Z 0=FirstK2RankFour811.reducedCoefficients v N Y 0 0*(((v^2*N^2-Y)*(v^4*N^2*Y-1)/(N^2*Y*v*(v^2-1)^2))*0)
    unfold originalValue
    rw [denominator_binding v N Y Z 0]
    simp [originalNumerator,factorDenominator,eval,originalNumerator0,FirstK2RankFour811.reducedCoefficients,FirstK2CoefficientRecipes811.coefficientMatrix]
  · change originalValue v N Y Z 0=FirstK2RankFour811.reducedCoefficients v N Y 0 1*(0*1)
    unfold originalValue
    rw [denominator_binding v N Y Z 0]
    simp [originalNumerator,factorDenominator,eval,originalNumerator0,FirstK2RankFour811.reducedCoefficients,FirstK2CoefficientRecipes811.coefficientMatrix]
  · change originalValue v N Y Z 0=FirstK2RankFour811.reducedCoefficients v N Y 0 1*(0*0)
    unfold originalValue
    rw [denominator_binding v N Y Z 0]
    simp [originalNumerator,factorDenominator,eval,originalNumerator0,FirstK2RankFour811.reducedCoefficients,FirstK2CoefficientRecipes811.coefficientMatrix]
  · change originalValue v N Y Z 18=FirstK2RankFour811.reducedCoefficients v N Y 0 1*(((v^2*N^2-Y)*(v^4*N^2*Y-1)/(N^2*Y*v*(v^2-1)^2))*1)
    unfold originalValue
    rw [denominator_binding v N Y Z 18]
    simp [originalNumerator,factorDenominator,eval,originalNumerator18,FirstK2RankFour811.reducedCoefficients,FirstK2CoefficientRecipes811.coefficientMatrix]
    all_goals simp only [FirstK2CoefficientRecipes811.coefficient1,FirstK2CoefficientRecipes811.numerator1,FirstK2CoefficientRecipes811.denominator_binding1,FirstK2CoefficientRecipes811.factorDenominator1]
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
  · change originalValue v N Y Z 0=FirstK2RankFour811.reducedCoefficients v N Y 0 1*(((v^2*N^2-Y)*(v^4*N^2*Y-1)/(N^2*Y*v*(v^2-1)^2))*0)
    unfold originalValue
    rw [denominator_binding v N Y Z 0]
    simp [originalNumerator,factorDenominator,eval,originalNumerator0,FirstK2RankFour811.reducedCoefficients,FirstK2CoefficientRecipes811.coefficientMatrix]
  · change originalValue v N Y Z 0=FirstK2RankFour811.reducedCoefficients v N Y 0 2*(0*1)
    unfold originalValue
    rw [denominator_binding v N Y Z 0]
    simp [originalNumerator,factorDenominator,eval,originalNumerator0,FirstK2RankFour811.reducedCoefficients,FirstK2CoefficientRecipes811.coefficientMatrix]
  · change originalValue v N Y Z 0=FirstK2RankFour811.reducedCoefficients v N Y 0 2*(0*0)
    unfold originalValue
    rw [denominator_binding v N Y Z 0]
    simp [originalNumerator,factorDenominator,eval,originalNumerator0,FirstK2RankFour811.reducedCoefficients,FirstK2CoefficientRecipes811.coefficientMatrix]
  · change originalValue v N Y Z 19=FirstK2RankFour811.reducedCoefficients v N Y 0 2*(((v^2*N^2-Y)*(v^4*N^2*Y-1)/(N^2*Y*v*(v^2-1)^2))*1)
    unfold originalValue
    rw [denominator_binding v N Y Z 19]
    simp [originalNumerator,factorDenominator,eval,originalNumerator19,FirstK2RankFour811.reducedCoefficients,FirstK2CoefficientRecipes811.coefficientMatrix]
    all_goals simp only [FirstK2CoefficientRecipes811.coefficient2,FirstK2CoefficientRecipes811.numerator2,FirstK2CoefficientRecipes811.denominator_binding2,FirstK2CoefficientRecipes811.factorDenominator2]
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
  · change originalValue v N Y Z 0=FirstK2RankFour811.reducedCoefficients v N Y 0 2*(((v^2*N^2-Y)*(v^4*N^2*Y-1)/(N^2*Y*v*(v^2-1)^2))*0)
    unfold originalValue
    rw [denominator_binding v N Y Z 0]
    simp [originalNumerator,factorDenominator,eval,originalNumerator0,FirstK2RankFour811.reducedCoefficients,FirstK2CoefficientRecipes811.coefficientMatrix]
  · change originalValue v N Y Z 0=FirstK2RankFour811.reducedCoefficients v N Y 0 3*(0*1)
    unfold originalValue
    rw [denominator_binding v N Y Z 0]
    simp [originalNumerator,factorDenominator,eval,originalNumerator0,FirstK2RankFour811.reducedCoefficients,FirstK2CoefficientRecipes811.coefficientMatrix]
  · change originalValue v N Y Z 0=FirstK2RankFour811.reducedCoefficients v N Y 0 3*(0*0)
    unfold originalValue
    rw [denominator_binding v N Y Z 0]
    simp [originalNumerator,factorDenominator,eval,originalNumerator0,FirstK2RankFour811.reducedCoefficients,FirstK2CoefficientRecipes811.coefficientMatrix]
  · change originalValue v N Y Z 18=FirstK2RankFour811.reducedCoefficients v N Y 0 3*(((v^2*N^2-Y)*(v^4*N^2*Y-1)/(N^2*Y*v*(v^2-1)^2))*1)
    unfold originalValue
    rw [denominator_binding v N Y Z 18]
    simp [originalNumerator,factorDenominator,eval,originalNumerator18,FirstK2RankFour811.reducedCoefficients,FirstK2CoefficientRecipes811.coefficientMatrix]
    all_goals simp only [FirstK2CoefficientRecipes811.coefficient3,FirstK2CoefficientRecipes811.numerator3,FirstK2CoefficientRecipes811.denominator_binding3,FirstK2CoefficientRecipes811.factorDenominator3]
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
  · change originalValue v N Y Z 0=FirstK2RankFour811.reducedCoefficients v N Y 0 3*(((v^2*N^2-Y)*(v^4*N^2*Y-1)/(N^2*Y*v*(v^2-1)^2))*0)
    unfold originalValue
    rw [denominator_binding v N Y Z 0]
    simp [originalNumerator,factorDenominator,eval,originalNumerator0,FirstK2RankFour811.reducedCoefficients,FirstK2CoefficientRecipes811.coefficientMatrix]
  · change originalValue v N Y Z 0=FirstK2RankFour811.reducedCoefficients v N Y 0 4*(0*1)
    unfold originalValue
    rw [denominator_binding v N Y Z 0]
    simp [originalNumerator,factorDenominator,eval,originalNumerator0,FirstK2RankFour811.reducedCoefficients,FirstK2CoefficientRecipes811.coefficientMatrix]
  · change originalValue v N Y Z 0=FirstK2RankFour811.reducedCoefficients v N Y 0 4*(0*0)
    unfold originalValue
    rw [denominator_binding v N Y Z 0]
    simp [originalNumerator,factorDenominator,eval,originalNumerator0,FirstK2RankFour811.reducedCoefficients,FirstK2CoefficientRecipes811.coefficientMatrix]
  · change originalValue v N Y Z 20=FirstK2RankFour811.reducedCoefficients v N Y 0 4*(((v^2*N^2-Y)*(v^4*N^2*Y-1)/(N^2*Y*v*(v^2-1)^2))*1)
    unfold originalValue
    rw [denominator_binding v N Y Z 20]
    simp [originalNumerator,factorDenominator,eval,originalNumerator20,FirstK2RankFour811.reducedCoefficients,FirstK2CoefficientRecipes811.coefficientMatrix]
    all_goals simp only [FirstK2CoefficientRecipes811.coefficient4,FirstK2CoefficientRecipes811.numerator4,FirstK2CoefficientRecipes811.denominator_binding4,FirstK2CoefficientRecipes811.factorDenominator4]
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
  · change originalValue v N Y Z 0=FirstK2RankFour811.reducedCoefficients v N Y 0 4*(((v^2*N^2-Y)*(v^4*N^2*Y-1)/(N^2*Y*v*(v^2-1)^2))*0)
    unfold originalValue
    rw [denominator_binding v N Y Z 0]
    simp [originalNumerator,factorDenominator,eval,originalNumerator0,FirstK2RankFour811.reducedCoefficients,FirstK2CoefficientRecipes811.coefficientMatrix]
  · change originalValue v N Y Z 0=FirstK2RankFour811.reducedCoefficients v N Y 0 5*(0*1)
    unfold originalValue
    rw [denominator_binding v N Y Z 0]
    simp [originalNumerator,factorDenominator,eval,originalNumerator0,FirstK2RankFour811.reducedCoefficients,FirstK2CoefficientRecipes811.coefficientMatrix]
  · change originalValue v N Y Z 0=FirstK2RankFour811.reducedCoefficients v N Y 0 5*(0*0)
    unfold originalValue
    rw [denominator_binding v N Y Z 0]
    simp [originalNumerator,factorDenominator,eval,originalNumerator0,FirstK2RankFour811.reducedCoefficients,FirstK2CoefficientRecipes811.coefficientMatrix]
  · change originalValue v N Y Z 18=FirstK2RankFour811.reducedCoefficients v N Y 0 5*(((v^2*N^2-Y)*(v^4*N^2*Y-1)/(N^2*Y*v*(v^2-1)^2))*1)
    unfold originalValue
    rw [denominator_binding v N Y Z 18]
    simp [originalNumerator,factorDenominator,eval,originalNumerator18,FirstK2RankFour811.reducedCoefficients,FirstK2CoefficientRecipes811.coefficientMatrix]
    all_goals simp only [FirstK2CoefficientRecipes811.coefficient5,FirstK2CoefficientRecipes811.numerator5,FirstK2CoefficientRecipes811.denominator_binding5,FirstK2CoefficientRecipes811.factorDenominator5]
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
  · change originalValue v N Y Z 0=FirstK2RankFour811.reducedCoefficients v N Y 0 5*(((v^2*N^2-Y)*(v^4*N^2*Y-1)/(N^2*Y*v*(v^2-1)^2))*0)
    unfold originalValue
    rw [denominator_binding v N Y Z 0]
    simp [originalNumerator,factorDenominator,eval,originalNumerator0,FirstK2RankFour811.reducedCoefficients,FirstK2CoefficientRecipes811.coefficientMatrix]
  · change originalValue v N Y Z 0=FirstK2RankFour811.reducedCoefficients v N Y 0 6*(0*1)
    unfold originalValue
    rw [denominator_binding v N Y Z 0]
    simp [originalNumerator,factorDenominator,eval,originalNumerator0,FirstK2RankFour811.reducedCoefficients,FirstK2CoefficientRecipes811.coefficientMatrix]
  · change originalValue v N Y Z 0=FirstK2RankFour811.reducedCoefficients v N Y 0 6*(0*0)
    unfold originalValue
    rw [denominator_binding v N Y Z 0]
    simp [originalNumerator,factorDenominator,eval,originalNumerator0,FirstK2RankFour811.reducedCoefficients,FirstK2CoefficientRecipes811.coefficientMatrix]
  · change originalValue v N Y Z 21=FirstK2RankFour811.reducedCoefficients v N Y 0 6*(((v^2*N^2-Y)*(v^4*N^2*Y-1)/(N^2*Y*v*(v^2-1)^2))*1)
    unfold originalValue
    rw [denominator_binding v N Y Z 21]
    simp [originalNumerator,factorDenominator,eval,originalNumerator21,FirstK2RankFour811.reducedCoefficients,FirstK2CoefficientRecipes811.coefficientMatrix]
    all_goals simp only [FirstK2CoefficientRecipes811.coefficient6,FirstK2CoefficientRecipes811.numerator6,FirstK2CoefficientRecipes811.denominator_binding6,FirstK2CoefficientRecipes811.factorDenominator6]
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
  · change originalValue v N Y Z 0=FirstK2RankFour811.reducedCoefficients v N Y 0 6*(((v^2*N^2-Y)*(v^4*N^2*Y-1)/(N^2*Y*v*(v^2-1)^2))*0)
    unfold originalValue
    rw [denominator_binding v N Y Z 0]
    simp [originalNumerator,factorDenominator,eval,originalNumerator0,FirstK2RankFour811.reducedCoefficients,FirstK2CoefficientRecipes811.coefficientMatrix]
  · change originalValue v N Y Z 0=FirstK2RankFour811.reducedCoefficients v N Y 0 7*(0*1)
    unfold originalValue
    rw [denominator_binding v N Y Z 0]
    simp [originalNumerator,factorDenominator,eval,originalNumerator0,FirstK2RankFour811.reducedCoefficients,FirstK2CoefficientRecipes811.coefficientMatrix]
  · change originalValue v N Y Z 0=FirstK2RankFour811.reducedCoefficients v N Y 0 7*(0*0)
    unfold originalValue
    rw [denominator_binding v N Y Z 0]
    simp [originalNumerator,factorDenominator,eval,originalNumerator0,FirstK2RankFour811.reducedCoefficients,FirstK2CoefficientRecipes811.coefficientMatrix]
  · change originalValue v N Y Z 22=FirstK2RankFour811.reducedCoefficients v N Y 0 7*(((v^2*N^2-Y)*(v^4*N^2*Y-1)/(N^2*Y*v*(v^2-1)^2))*1)
    unfold originalValue
    rw [denominator_binding v N Y Z 22]
    simp [originalNumerator,factorDenominator,eval,originalNumerator22,FirstK2RankFour811.reducedCoefficients,FirstK2CoefficientRecipes811.coefficientMatrix]
    all_goals simp only [FirstK2CoefficientRecipes811.coefficient7,FirstK2CoefficientRecipes811.numerator7,FirstK2CoefficientRecipes811.denominator_binding7,FirstK2CoefficientRecipes811.factorDenominator7]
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
  · change originalValue v N Y Z 0=FirstK2RankFour811.reducedCoefficients v N Y 0 7*(((v^2*N^2-Y)*(v^4*N^2*Y-1)/(N^2*Y*v*(v^2-1)^2))*0)
    unfold originalValue
    rw [denominator_binding v N Y Z 0]
    simp [originalNumerator,factorDenominator,eval,originalNumerator0,FirstK2RankFour811.reducedCoefficients,FirstK2CoefficientRecipes811.coefficientMatrix]
  · change originalValue v N Y Z 0=FirstK2RankFour811.reducedCoefficients v N Y 0 8*(0*1)
    unfold originalValue
    rw [denominator_binding v N Y Z 0]
    simp [originalNumerator,factorDenominator,eval,originalNumerator0,FirstK2RankFour811.reducedCoefficients,FirstK2CoefficientRecipes811.coefficientMatrix]
  · change originalValue v N Y Z 0=FirstK2RankFour811.reducedCoefficients v N Y 0 8*(0*0)
    unfold originalValue
    rw [denominator_binding v N Y Z 0]
    simp [originalNumerator,factorDenominator,eval,originalNumerator0,FirstK2RankFour811.reducedCoefficients,FirstK2CoefficientRecipes811.coefficientMatrix]
  · change originalValue v N Y Z 23=FirstK2RankFour811.reducedCoefficients v N Y 0 8*(((v^2*N^2-Y)*(v^4*N^2*Y-1)/(N^2*Y*v*(v^2-1)^2))*1)
    unfold originalValue
    rw [denominator_binding v N Y Z 23]
    simp [originalNumerator,factorDenominator,eval,originalNumerator23,FirstK2RankFour811.reducedCoefficients,FirstK2CoefficientRecipes811.coefficientMatrix]
    all_goals simp only [FirstK2CoefficientRecipes811.coefficient8,FirstK2CoefficientRecipes811.numerator8,FirstK2CoefficientRecipes811.denominator_binding8,FirstK2CoefficientRecipes811.factorDenominator8]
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
  · change originalValue v N Y Z 0=FirstK2RankFour811.reducedCoefficients v N Y 0 8*(((v^2*N^2-Y)*(v^4*N^2*Y-1)/(N^2*Y*v*(v^2-1)^2))*0)
    unfold originalValue
    rw [denominator_binding v N Y Z 0]
    simp [originalNumerator,factorDenominator,eval,originalNumerator0,FirstK2RankFour811.reducedCoefficients,FirstK2CoefficientRecipes811.coefficientMatrix]
  · change originalValue v N Y Z 0=FirstK2RankFour811.reducedCoefficients v N Y 0 9*(0*1)
    unfold originalValue
    rw [denominator_binding v N Y Z 0]
    simp [originalNumerator,factorDenominator,eval,originalNumerator0,FirstK2RankFour811.reducedCoefficients,FirstK2CoefficientRecipes811.coefficientMatrix]
  · change originalValue v N Y Z 0=FirstK2RankFour811.reducedCoefficients v N Y 0 9*(0*0)
    unfold originalValue
    rw [denominator_binding v N Y Z 0]
    simp [originalNumerator,factorDenominator,eval,originalNumerator0,FirstK2RankFour811.reducedCoefficients,FirstK2CoefficientRecipes811.coefficientMatrix]
  · change originalValue v N Y Z 24=FirstK2RankFour811.reducedCoefficients v N Y 0 9*(((v^2*N^2-Y)*(v^4*N^2*Y-1)/(N^2*Y*v*(v^2-1)^2))*1)
    unfold originalValue
    rw [denominator_binding v N Y Z 24]
    simp [originalNumerator,factorDenominator,eval,originalNumerator24,FirstK2RankFour811.reducedCoefficients,FirstK2CoefficientRecipes811.coefficientMatrix]
    all_goals simp only [FirstK2CoefficientRecipes811.coefficient9,FirstK2CoefficientRecipes811.numerator9,FirstK2CoefficientRecipes811.denominator_binding9,FirstK2CoefficientRecipes811.factorDenominator9]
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
  · change originalValue v N Y Z 0=FirstK2RankFour811.reducedCoefficients v N Y 0 9*(((v^2*N^2-Y)*(v^4*N^2*Y-1)/(N^2*Y*v*(v^2-1)^2))*0)
    unfold originalValue
    rw [denominator_binding v N Y Z 0]
    simp [originalNumerator,factorDenominator,eval,originalNumerator0,FirstK2RankFour811.reducedCoefficients,FirstK2CoefficientRecipes811.coefficientMatrix]
  · change originalValue v N Y Z 0=FirstK2RankFour811.reducedCoefficients v N Y 0 10*(0*1)
    unfold originalValue
    rw [denominator_binding v N Y Z 0]
    simp [originalNumerator,factorDenominator,eval,originalNumerator0,FirstK2RankFour811.reducedCoefficients,FirstK2CoefficientRecipes811.coefficientMatrix]
  · change originalValue v N Y Z 0=FirstK2RankFour811.reducedCoefficients v N Y 0 10*(0*0)
    unfold originalValue
    rw [denominator_binding v N Y Z 0]
    simp [originalNumerator,factorDenominator,eval,originalNumerator0,FirstK2RankFour811.reducedCoefficients,FirstK2CoefficientRecipes811.coefficientMatrix]
  · change originalValue v N Y Z 0=FirstK2RankFour811.reducedCoefficients v N Y 0 10*(((v^2*N^2-Y)*(v^4*N^2*Y-1)/(N^2*Y*v*(v^2-1)^2))*1)
    unfold originalValue
    rw [denominator_binding v N Y Z 0]
    simp [originalNumerator,factorDenominator,eval,originalNumerator0,FirstK2RankFour811.reducedCoefficients,FirstK2CoefficientRecipes811.coefficientMatrix]
  · change originalValue v N Y Z 0=FirstK2RankFour811.reducedCoefficients v N Y 0 10*(((v^2*N^2-Y)*(v^4*N^2*Y-1)/(N^2*Y*v*(v^2-1)^2))*0)
    unfold originalValue
    rw [denominator_binding v N Y Z 0]
    simp [originalNumerator,factorDenominator,eval,originalNumerator0,FirstK2RankFour811.reducedCoefficients,FirstK2CoefficientRecipes811.coefficientMatrix]
#print axioms original_binding
end
end JonesRec.Holonomic.FirstK2RemainingRows811.R0T2

import JonesRec.Holonomic.Born3SecondBinding811.Definitions

namespace JonesRec.Holonomic.Born3SecondBinding811.R4
open Recon.PolynomialCircuit
open scoped Matrix BigOperators
noncomputable section
variable {K : Type*} [Field K]
set_option maxHeartbeats 3000000
set_option maxRecDepth 100000
theorem original_binding (v N Y : K) (h : ThirdSourceIndex811.Regular v N 1 Y)
    (hQ : v^2*N^2-1 ≠ 0) (hT : v^4*N^2-1 ≠ 0) (c : Fin 11) :
    originalK11 v N Y 4 c=compactK11 v N Y 4 c := by
  have hminus := (FirstK2RemainingRows811.split_color3 v N Y h).1
  have hplus := (FirstK2RemainingRows811.split_color3 v N Y h).2
  have hY : Y-N^2 ≠ 0 := by convert neg_ne_zero.mpr h.interior using 1 <;> ring
  fin_cases c
  · simp only [originalK11,originalRowIds,rowIds4,Matrix.cons_val_zero,Matrix.cons_val_succ]
    change originalValue v N Y 0=compactK11 v N Y 4 0
    unfold originalValue
    rw [denominator_binding v N Y 0]
    simp [originalNumerator,factorDenominator,eval,originalNumerator0,compactK11,directEntry,nodeD,FirstK2RankFour811.reducedCoefficients,FirstK2CoefficientRecipes811.coefficientMatrix,SecondSourceDirectVolume811.incidentMatrix]
  · simp only [originalK11,originalRowIds,rowIds4,Matrix.cons_val_zero,Matrix.cons_val_succ]
    change originalValue v N Y 0=compactK11 v N Y 4 1
    unfold originalValue
    rw [denominator_binding v N Y 0]
    simp [originalNumerator,factorDenominator,eval,originalNumerator0,compactK11,directEntry,nodeD,FirstK2RankFour811.reducedCoefficients,FirstK2CoefficientRecipes811.coefficientMatrix,SecondSourceDirectVolume811.incidentMatrix]
  · simp only [originalK11,originalRowIds,rowIds4,Matrix.cons_val_zero,Matrix.cons_val_succ]
    change originalValue v N Y 0=compactK11 v N Y 4 2
    unfold originalValue
    rw [denominator_binding v N Y 0]
    simp [originalNumerator,factorDenominator,eval,originalNumerator0,compactK11,directEntry,nodeD,FirstK2RankFour811.reducedCoefficients,FirstK2CoefficientRecipes811.coefficientMatrix,SecondSourceDirectVolume811.incidentMatrix]
  · simp only [originalK11,originalRowIds,rowIds4,Matrix.cons_val_zero,Matrix.cons_val_succ]
    change originalValue v N Y 0=compactK11 v N Y 4 3
    unfold originalValue
    rw [denominator_binding v N Y 0]
    simp [originalNumerator,factorDenominator,eval,originalNumerator0,compactK11,directEntry,nodeD,FirstK2RankFour811.reducedCoefficients,FirstK2CoefficientRecipes811.coefficientMatrix,SecondSourceDirectVolume811.incidentMatrix]
  · simp only [originalK11,originalRowIds,rowIds4,Matrix.cons_val_zero,Matrix.cons_val_succ]
    change originalValue v N Y 14=compactK11 v N Y 4 4
    unfold originalValue
    rw [denominator_binding v N Y 14]
    simp [originalNumerator,factorDenominator,eval,originalNumerator14,compactK11,directEntry,nodeD,FirstK2RankFour811.reducedCoefficients,FirstK2CoefficientRecipes811.coefficientMatrix,SecondSourceDirectVolume811.incidentMatrix]
    all_goals simp only [FirstK2CoefficientRecipes811.coefficient10,FirstK2CoefficientRecipes811.numerator10,FirstK2CoefficientRecipes811.denominator_binding10,FirstK2CoefficientRecipes811.factorDenominator10]
    all_goals field_simp (discharger := first
      | field_simp_discharge
      | exact h.v_ne
      | exact h.N_ne
      | exact h.x3_ne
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
  · simp only [originalK11,originalRowIds,rowIds4,Matrix.cons_val_zero,Matrix.cons_val_succ]
    change originalValue v N Y 0=compactK11 v N Y 4 5
    unfold originalValue
    rw [denominator_binding v N Y 0]
    simp [originalNumerator,factorDenominator,eval,originalNumerator0,compactK11,directEntry,nodeD,FirstK2RankFour811.reducedCoefficients,FirstK2CoefficientRecipes811.coefficientMatrix,SecondSourceDirectVolume811.incidentMatrix]
  · simp only [originalK11,originalRowIds,rowIds4,Matrix.cons_val_zero,Matrix.cons_val_succ]
    change originalValue v N Y 15=compactK11 v N Y 4 6
    unfold originalValue
    rw [denominator_binding v N Y 15]
    simp [originalNumerator,factorDenominator,eval,originalNumerator15,compactK11,directEntry,nodeD,FirstK2RankFour811.reducedCoefficients,FirstK2CoefficientRecipes811.coefficientMatrix,SecondSourceDirectVolume811.incidentMatrix]
    all_goals simp only [FirstK2CoefficientRecipes811.coefficient11,FirstK2CoefficientRecipes811.numerator11,FirstK2CoefficientRecipes811.denominator_binding11,FirstK2CoefficientRecipes811.factorDenominator11]
    all_goals field_simp (discharger := first
      | field_simp_discharge
      | exact h.v_ne
      | exact h.N_ne
      | exact h.x3_ne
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
  · simp only [originalK11,originalRowIds,rowIds4,Matrix.cons_val_zero,Matrix.cons_val_succ]
    change originalValue v N Y 16=compactK11 v N Y 4 7
    unfold originalValue
    rw [denominator_binding v N Y 16]
    simp [originalNumerator,factorDenominator,eval,originalNumerator16,compactK11,directEntry,nodeD,FirstK2RankFour811.reducedCoefficients,FirstK2CoefficientRecipes811.coefficientMatrix,SecondSourceDirectVolume811.incidentMatrix]
    all_goals simp only [FirstK2CoefficientRecipes811.coefficient12,FirstK2CoefficientRecipes811.numerator12,FirstK2CoefficientRecipes811.denominator_binding12,FirstK2CoefficientRecipes811.factorDenominator12,FirstK2CoefficientRecipes811.coefficient14,FirstK2CoefficientRecipes811.numerator14,FirstK2CoefficientRecipes811.denominator_binding14,FirstK2CoefficientRecipes811.factorDenominator14]
    all_goals simp only [RankFourPrimitive811.gConst,RankFourPrimitive811.gSelf,
      RankFourPrimitiveBinding811.literalBirth,RankFourPrimitive811.literal_denominator,RankFourPrimitive811.common]
    all_goals field_simp (discharger := first
      | field_simp_discharge
      | exact h.v_ne
      | exact h.N_ne
      | exact h.x3_ne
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
  · simp only [originalK11,originalRowIds,rowIds4,Matrix.cons_val_zero,Matrix.cons_val_succ]
    change originalValue v N Y 0=compactK11 v N Y 4 8
    unfold originalValue
    rw [denominator_binding v N Y 0]
    simp [originalNumerator,factorDenominator,eval,originalNumerator0,compactK11,directEntry,nodeD,FirstK2RankFour811.reducedCoefficients,FirstK2CoefficientRecipes811.coefficientMatrix,SecondSourceDirectVolume811.incidentMatrix]
  · simp only [originalK11,originalRowIds,rowIds4,Matrix.cons_val_zero,Matrix.cons_val_succ]
    change originalValue v N Y 17=compactK11 v N Y 4 9
    unfold originalValue
    rw [denominator_binding v N Y 17]
    simp [originalNumerator,factorDenominator,eval,originalNumerator17,compactK11,directEntry,nodeD,FirstK2RankFour811.reducedCoefficients,FirstK2CoefficientRecipes811.coefficientMatrix,SecondSourceDirectVolume811.incidentMatrix]
    all_goals simp only [FirstK2CoefficientRecipes811.coefficient13,FirstK2CoefficientRecipes811.numerator13,FirstK2CoefficientRecipes811.denominator_binding13,FirstK2CoefficientRecipes811.factorDenominator13,FirstK2CoefficientRecipes811.coefficient14,FirstK2CoefficientRecipes811.numerator14,FirstK2CoefficientRecipes811.denominator_binding14,FirstK2CoefficientRecipes811.factorDenominator14]
    all_goals simp only [RankFourPrimitive811.gConst,RankFourPrimitive811.gSelf,
      RankFourPrimitiveBinding811.literalBirth,RankFourPrimitive811.literal_denominator,RankFourPrimitive811.common]
    all_goals field_simp (discharger := first
      | field_simp_discharge
      | exact h.v_ne
      | exact h.N_ne
      | exact h.x3_ne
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
  · simp only [originalK11,originalRowIds,rowIds4,Matrix.cons_val_zero,Matrix.cons_val_succ]
    change originalValue v N Y 18=compactK11 v N Y 4 10
    unfold originalValue
    rw [denominator_binding v N Y 18]
    simp [originalNumerator,factorDenominator,eval,originalNumerator18,compactK11,directEntry,nodeD,FirstK2RankFour811.reducedCoefficients,FirstK2CoefficientRecipes811.coefficientMatrix,SecondSourceDirectVolume811.incidentMatrix]
    all_goals simp only [FirstK2CoefficientRecipes811.coefficient14,FirstK2CoefficientRecipes811.numerator14,FirstK2CoefficientRecipes811.denominator_binding14,FirstK2CoefficientRecipes811.factorDenominator14]
    all_goals simp only [RankFourPrimitive811.gConst,RankFourPrimitive811.gSelf,
      RankFourPrimitiveBinding811.literalBirth,RankFourPrimitive811.literal_denominator,RankFourPrimitive811.common]
    all_goals field_simp (discharger := first
      | field_simp_discharge
      | exact h.v_ne
      | exact h.N_ne
      | exact h.x3_ne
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
#print axioms original_binding
end
end JonesRec.Holonomic.Born3SecondBinding811.R4

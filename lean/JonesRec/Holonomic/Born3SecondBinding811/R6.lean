import JonesRec.Holonomic.Born3SecondBinding811.Definitions

namespace JonesRec.Holonomic.Born3SecondBinding811.R6
open Recon.PolynomialCircuit
open scoped Matrix BigOperators
noncomputable section
variable {K : Type*} [Field K]
set_option maxHeartbeats 3000000
set_option maxRecDepth 100000
theorem original_binding (v N Y : K) (h : ThirdSourceIndex811.Regular v N 1 Y)
    (hQ : v^2*N^2-1 ≠ 0) (hT : v^4*N^2-1 ≠ 0) (c : Fin 11) :
    originalK11 v N Y 6 c=compactK11 v N Y 6 c := by
  have hminus := (FirstK2RemainingRows811.split_color3 v N Y h).1
  have hplus := (FirstK2RemainingRows811.split_color3 v N Y h).2
  have hY : Y-N^2 ≠ 0 := by convert neg_ne_zero.mpr h.interior using 1 <;> ring
  fin_cases c
  · simp only [originalK11,originalRowIds,rowIds6,Matrix.cons_val_zero,Matrix.cons_val_succ]
    change originalValue v N Y 0=compactK11 v N Y 6 0
    unfold originalValue
    rw [denominator_binding v N Y 0]
    simp [originalNumerator,factorDenominator,eval,originalNumerator0,compactK11,directEntry,nodeD,FirstK2RankFour811.reducedCoefficients,FirstK2CoefficientRecipes811.coefficientMatrix,SecondSourceDirectVolume811.incidentMatrix]
  · simp only [originalK11,originalRowIds,rowIds6,Matrix.cons_val_zero,Matrix.cons_val_succ]
    change originalValue v N Y 0=compactK11 v N Y 6 1
    unfold originalValue
    rw [denominator_binding v N Y 0]
    simp [originalNumerator,factorDenominator,eval,originalNumerator0,compactK11,directEntry,nodeD,FirstK2RankFour811.reducedCoefficients,FirstK2CoefficientRecipes811.coefficientMatrix,SecondSourceDirectVolume811.incidentMatrix]
  · simp only [originalK11,originalRowIds,rowIds6,Matrix.cons_val_zero,Matrix.cons_val_succ]
    change originalValue v N Y 0=compactK11 v N Y 6 2
    unfold originalValue
    rw [denominator_binding v N Y 0]
    simp [originalNumerator,factorDenominator,eval,originalNumerator0,compactK11,directEntry,nodeD,FirstK2RankFour811.reducedCoefficients,FirstK2CoefficientRecipes811.coefficientMatrix,SecondSourceDirectVolume811.incidentMatrix]
  · simp only [originalK11,originalRowIds,rowIds6,Matrix.cons_val_zero,Matrix.cons_val_succ]
    change originalValue v N Y 0=compactK11 v N Y 6 3
    unfold originalValue
    rw [denominator_binding v N Y 0]
    simp [originalNumerator,factorDenominator,eval,originalNumerator0,compactK11,directEntry,nodeD,FirstK2RankFour811.reducedCoefficients,FirstK2CoefficientRecipes811.coefficientMatrix,SecondSourceDirectVolume811.incidentMatrix]
  · simp only [originalK11,originalRowIds,rowIds6,Matrix.cons_val_zero,Matrix.cons_val_succ]
    change originalValue v N Y 9=compactK11 v N Y 6 4
    unfold originalValue
    rw [denominator_binding v N Y 9]
    simp [originalNumerator,factorDenominator,eval,originalNumerator9,compactK11,directEntry,nodeD,FirstK2RankFour811.reducedCoefficients,FirstK2CoefficientRecipes811.coefficientMatrix,SecondSourceDirectVolume811.incidentMatrix]
    all_goals dsimp only [ThirdSourceIndex811.indexFactor,
      SecondSourceDirectVolume811.constantCoefficient,SecondSourceDirectVolume811.mixedCoefficient,
      SecondSourceDirectVolume811.selfCoefficient,SecondSourceDirectVolume811.topCoefficient,
      RankFourPrimitive811.topMultiplier,SecondSourceChild811.childScalar]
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
  · simp only [originalK11,originalRowIds,rowIds6,Matrix.cons_val_zero,Matrix.cons_val_succ]
    change originalValue v N Y 0=compactK11 v N Y 6 5
    unfold originalValue
    rw [denominator_binding v N Y 0]
    simp [originalNumerator,factorDenominator,eval,originalNumerator0,compactK11,directEntry,nodeD,FirstK2RankFour811.reducedCoefficients,FirstK2CoefficientRecipes811.coefficientMatrix,SecondSourceDirectVolume811.incidentMatrix]
  · simp only [originalK11,originalRowIds,rowIds6,Matrix.cons_val_zero,Matrix.cons_val_succ]
    change originalValue v N Y 19=compactK11 v N Y 6 6
    unfold originalValue
    rw [denominator_binding v N Y 19]
    simp [originalNumerator,factorDenominator,eval,originalNumerator19,compactK11,directEntry,nodeD,FirstK2RankFour811.reducedCoefficients,FirstK2CoefficientRecipes811.coefficientMatrix,SecondSourceDirectVolume811.incidentMatrix]
    all_goals dsimp only [ThirdSourceIndex811.indexFactor,
      SecondSourceDirectVolume811.constantCoefficient,SecondSourceDirectVolume811.mixedCoefficient,
      SecondSourceDirectVolume811.selfCoefficient,SecondSourceDirectVolume811.topCoefficient,
      RankFourPrimitive811.topMultiplier,SecondSourceChild811.childScalar]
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
  · simp only [originalK11,originalRowIds,rowIds6,Matrix.cons_val_zero,Matrix.cons_val_succ]
    change originalValue v N Y 11=compactK11 v N Y 6 7
    unfold originalValue
    rw [denominator_binding v N Y 11]
    simp [originalNumerator,factorDenominator,eval,originalNumerator11,compactK11,directEntry,nodeD,FirstK2RankFour811.reducedCoefficients,FirstK2CoefficientRecipes811.coefficientMatrix,SecondSourceDirectVolume811.incidentMatrix]
    all_goals dsimp only [ThirdSourceIndex811.indexFactor,
      SecondSourceDirectVolume811.constantCoefficient,SecondSourceDirectVolume811.mixedCoefficient,
      SecondSourceDirectVolume811.selfCoefficient,SecondSourceDirectVolume811.topCoefficient,
      RankFourPrimitive811.topMultiplier,SecondSourceChild811.childScalar]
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
  · simp only [originalK11,originalRowIds,rowIds6,Matrix.cons_val_zero,Matrix.cons_val_succ]
    change originalValue v N Y 0=compactK11 v N Y 6 8
    unfold originalValue
    rw [denominator_binding v N Y 0]
    simp [originalNumerator,factorDenominator,eval,originalNumerator0,compactK11,directEntry,nodeD,FirstK2RankFour811.reducedCoefficients,FirstK2CoefficientRecipes811.coefficientMatrix,SecondSourceDirectVolume811.incidentMatrix]
  · simp only [originalK11,originalRowIds,rowIds6,Matrix.cons_val_zero,Matrix.cons_val_succ]
    change originalValue v N Y 20=compactK11 v N Y 6 9
    unfold originalValue
    rw [denominator_binding v N Y 20]
    simp [originalNumerator,factorDenominator,eval,originalNumerator20,compactK11,directEntry,nodeD,FirstK2RankFour811.reducedCoefficients,FirstK2CoefficientRecipes811.coefficientMatrix,SecondSourceDirectVolume811.incidentMatrix]
    all_goals dsimp only [ThirdSourceIndex811.indexFactor,
      SecondSourceDirectVolume811.constantCoefficient,SecondSourceDirectVolume811.mixedCoefficient,
      SecondSourceDirectVolume811.selfCoefficient,SecondSourceDirectVolume811.topCoefficient,
      RankFourPrimitive811.topMultiplier,SecondSourceChild811.childScalar]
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
  · simp only [originalK11,originalRowIds,rowIds6,Matrix.cons_val_zero,Matrix.cons_val_succ]
    change originalValue v N Y 0=compactK11 v N Y 6 10
    unfold originalValue
    rw [denominator_binding v N Y 0]
    simp [originalNumerator,factorDenominator,eval,originalNumerator0,compactK11,directEntry,nodeD,FirstK2RankFour811.reducedCoefficients,FirstK2CoefficientRecipes811.coefficientMatrix,SecondSourceDirectVolume811.incidentMatrix]
#print axioms original_binding
end
end JonesRec.Holonomic.Born3SecondBinding811.R6

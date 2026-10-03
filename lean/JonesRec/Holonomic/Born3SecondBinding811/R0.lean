import JonesRec.Holonomic.Born3SecondBinding811.Definitions

namespace JonesRec.Holonomic.Born3SecondBinding811.R0
open Recon.PolynomialCircuit
open scoped Matrix BigOperators
noncomputable section
variable {K : Type*} [Field K]
set_option maxHeartbeats 3000000
set_option maxRecDepth 100000
theorem original_binding (v N Y : K) (h : ThirdSourceIndex811.Regular v N 1 Y)
    (hQ : v^2*N^2-1 ≠ 0) (hT : v^4*N^2-1 ≠ 0) (c : Fin 11) :
    originalK11 v N Y 0 c=compactK11 v N Y 0 c := by
  have hminus := (FirstK2RemainingRows811.split_color3 v N Y h).1
  have hplus := (FirstK2RemainingRows811.split_color3 v N Y h).2
  have hY : Y-N^2 ≠ 0 := by convert neg_ne_zero.mpr h.interior using 1 <;> ring
  fin_cases c
  · simp only [originalK11,originalRowIds,rowIds0,Matrix.cons_val_zero,Matrix.cons_val_succ]
    change originalValue v N Y 1=compactK11 v N Y 0 0
    unfold originalValue
    rw [denominator_binding v N Y 1]
    simp [originalNumerator,factorDenominator,eval,originalNumerator1,compactK11,directEntry,nodeD,FirstK2RankFour811.reducedCoefficients,FirstK2CoefficientRecipes811.coefficientMatrix,SecondSourceDirectVolume811.incidentMatrix]
    all_goals simp only [FirstK2CoefficientRecipes811.coefficient0,FirstK2CoefficientRecipes811.numerator0,FirstK2CoefficientRecipes811.denominator_binding0,FirstK2CoefficientRecipes811.factorDenominator0]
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
  · simp only [originalK11,originalRowIds,rowIds0,Matrix.cons_val_zero,Matrix.cons_val_succ]
    change originalValue v N Y 2=compactK11 v N Y 0 1
    unfold originalValue
    rw [denominator_binding v N Y 2]
    simp [originalNumerator,factorDenominator,eval,originalNumerator2,compactK11,directEntry,nodeD,FirstK2RankFour811.reducedCoefficients,FirstK2CoefficientRecipes811.coefficientMatrix,SecondSourceDirectVolume811.incidentMatrix]
    all_goals simp only [FirstK2CoefficientRecipes811.coefficient1,FirstK2CoefficientRecipes811.numerator1,FirstK2CoefficientRecipes811.denominator_binding1,FirstK2CoefficientRecipes811.factorDenominator1]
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
  · simp only [originalK11,originalRowIds,rowIds0,Matrix.cons_val_zero,Matrix.cons_val_succ]
    change originalValue v N Y 3=compactK11 v N Y 0 2
    unfold originalValue
    rw [denominator_binding v N Y 3]
    simp [originalNumerator,factorDenominator,eval,originalNumerator3,compactK11,directEntry,nodeD,FirstK2RankFour811.reducedCoefficients,FirstK2CoefficientRecipes811.coefficientMatrix,SecondSourceDirectVolume811.incidentMatrix]
    all_goals simp only [FirstK2CoefficientRecipes811.coefficient2,FirstK2CoefficientRecipes811.numerator2,FirstK2CoefficientRecipes811.denominator_binding2,FirstK2CoefficientRecipes811.factorDenominator2]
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
  · simp only [originalK11,originalRowIds,rowIds0,Matrix.cons_val_zero,Matrix.cons_val_succ]
    change originalValue v N Y 2=compactK11 v N Y 0 3
    unfold originalValue
    rw [denominator_binding v N Y 2]
    simp [originalNumerator,factorDenominator,eval,originalNumerator2,compactK11,directEntry,nodeD,FirstK2RankFour811.reducedCoefficients,FirstK2CoefficientRecipes811.coefficientMatrix,SecondSourceDirectVolume811.incidentMatrix]
    all_goals simp only [FirstK2CoefficientRecipes811.coefficient3,FirstK2CoefficientRecipes811.numerator3,FirstK2CoefficientRecipes811.denominator_binding3,FirstK2CoefficientRecipes811.factorDenominator3]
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
  · simp only [originalK11,originalRowIds,rowIds0,Matrix.cons_val_zero,Matrix.cons_val_succ]
    change originalValue v N Y 4=compactK11 v N Y 0 4
    unfold originalValue
    rw [denominator_binding v N Y 4]
    simp [originalNumerator,factorDenominator,eval,originalNumerator4,compactK11,directEntry,nodeD,FirstK2RankFour811.reducedCoefficients,FirstK2CoefficientRecipes811.coefficientMatrix,SecondSourceDirectVolume811.incidentMatrix]
    all_goals simp only [FirstK2CoefficientRecipes811.coefficient4,FirstK2CoefficientRecipes811.numerator4,FirstK2CoefficientRecipes811.denominator_binding4,FirstK2CoefficientRecipes811.factorDenominator4]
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
  · simp only [originalK11,originalRowIds,rowIds0,Matrix.cons_val_zero,Matrix.cons_val_succ]
    change originalValue v N Y 2=compactK11 v N Y 0 5
    unfold originalValue
    rw [denominator_binding v N Y 2]
    simp [originalNumerator,factorDenominator,eval,originalNumerator2,compactK11,directEntry,nodeD,FirstK2RankFour811.reducedCoefficients,FirstK2CoefficientRecipes811.coefficientMatrix,SecondSourceDirectVolume811.incidentMatrix]
    all_goals simp only [FirstK2CoefficientRecipes811.coefficient5,FirstK2CoefficientRecipes811.numerator5,FirstK2CoefficientRecipes811.denominator_binding5,FirstK2CoefficientRecipes811.factorDenominator5]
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
  · simp only [originalK11,originalRowIds,rowIds0,Matrix.cons_val_zero,Matrix.cons_val_succ]
    change originalValue v N Y 5=compactK11 v N Y 0 6
    unfold originalValue
    rw [denominator_binding v N Y 5]
    simp [originalNumerator,factorDenominator,eval,originalNumerator5,compactK11,directEntry,nodeD,FirstK2RankFour811.reducedCoefficients,FirstK2CoefficientRecipes811.coefficientMatrix,SecondSourceDirectVolume811.incidentMatrix]
    all_goals simp only [FirstK2CoefficientRecipes811.coefficient6,FirstK2CoefficientRecipes811.numerator6,FirstK2CoefficientRecipes811.denominator_binding6,FirstK2CoefficientRecipes811.factorDenominator6]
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
  · simp only [originalK11,originalRowIds,rowIds0,Matrix.cons_val_zero,Matrix.cons_val_succ]
    change originalValue v N Y 6=compactK11 v N Y 0 7
    unfold originalValue
    rw [denominator_binding v N Y 6]
    simp [originalNumerator,factorDenominator,eval,originalNumerator6,compactK11,directEntry,nodeD,FirstK2RankFour811.reducedCoefficients,FirstK2CoefficientRecipes811.coefficientMatrix,SecondSourceDirectVolume811.incidentMatrix]
    all_goals simp only [FirstK2CoefficientRecipes811.coefficient7,FirstK2CoefficientRecipes811.numerator7,FirstK2CoefficientRecipes811.denominator_binding7,FirstK2CoefficientRecipes811.factorDenominator7]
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
  · simp only [originalK11,originalRowIds,rowIds0,Matrix.cons_val_zero,Matrix.cons_val_succ]
    change originalValue v N Y 7=compactK11 v N Y 0 8
    unfold originalValue
    rw [denominator_binding v N Y 7]
    simp [originalNumerator,factorDenominator,eval,originalNumerator7,compactK11,directEntry,nodeD,FirstK2RankFour811.reducedCoefficients,FirstK2CoefficientRecipes811.coefficientMatrix,SecondSourceDirectVolume811.incidentMatrix]
    all_goals simp only [FirstK2CoefficientRecipes811.coefficient8,FirstK2CoefficientRecipes811.numerator8,FirstK2CoefficientRecipes811.denominator_binding8,FirstK2CoefficientRecipes811.factorDenominator8]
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
  · simp only [originalK11,originalRowIds,rowIds0,Matrix.cons_val_zero,Matrix.cons_val_succ]
    change originalValue v N Y 8=compactK11 v N Y 0 9
    unfold originalValue
    rw [denominator_binding v N Y 8]
    simp [originalNumerator,factorDenominator,eval,originalNumerator8,compactK11,directEntry,nodeD,FirstK2RankFour811.reducedCoefficients,FirstK2CoefficientRecipes811.coefficientMatrix,SecondSourceDirectVolume811.incidentMatrix]
    all_goals simp only [FirstK2CoefficientRecipes811.coefficient9,FirstK2CoefficientRecipes811.numerator9,FirstK2CoefficientRecipes811.denominator_binding9,FirstK2CoefficientRecipes811.factorDenominator9]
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
  · simp only [originalK11,originalRowIds,rowIds0,Matrix.cons_val_zero,Matrix.cons_val_succ]
    change originalValue v N Y 0=compactK11 v N Y 0 10
    unfold originalValue
    rw [denominator_binding v N Y 0]
    simp [originalNumerator,factorDenominator,eval,originalNumerator0,compactK11,directEntry,nodeD,FirstK2RankFour811.reducedCoefficients,FirstK2CoefficientRecipes811.coefficientMatrix,SecondSourceDirectVolume811.incidentMatrix]
#print axioms original_binding
end
end JonesRec.Holonomic.Born3SecondBinding811.R0

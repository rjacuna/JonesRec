import JonesRec.Holonomic.PhysicalSecondSelectedM811.Bindings
import Mathlib.Tactic.FinCases

namespace JonesRec.Holonomic.PhysicalSecondSelectedM811.R02
open JonesRec.Holonomic.PhysicalSecondSelectedM811.Data JonesRec.Holonomic.PhysicalSecondSelectedM811.Bindings
noncomputable section
variable {K : Type*} [Field K]

def flatRow (v N Y Z : K) (j : Fin 44) : K := FirstK2RemainingRows811.originalRemaining v N Y Z 0 2 j

theorem row_binding (v N Y Z : K) (h : Regular v N Y Z) (j : Fin 44) :
    row02 v N Y Z j=flatRow v N Y Z j := by
  fin_cases j
  · change 0 = FirstK2RemainingRows811.originalValue v N Y Z 0
    simp [FirstK2RemainingRows811.originalValue,FirstK2RemainingRows811.originalNumerator,FirstK2RemainingRows811.originalDenominator,FirstK2RemainingRows811.originalNumerator0,FirstK2RemainingRows811.originalDenominator0,Recon.PolynomialCircuit.eval]
  · change 0 = FirstK2RemainingRows811.originalValue v N Y Z 0
    simp [FirstK2RemainingRows811.originalValue,FirstK2RemainingRows811.originalNumerator,FirstK2RemainingRows811.originalDenominator,FirstK2RemainingRows811.originalNumerator0,FirstK2RemainingRows811.originalDenominator0,Recon.PolynomialCircuit.eval]
  · change value0 v N Y Z = FirstK2RemainingRows811.originalValue v N Y Z 17
    simpa only [named0,mul_one] using binding0 v N Y Z h
  · change 0 = FirstK2RemainingRows811.originalValue v N Y Z 0
    simp [FirstK2RemainingRows811.originalValue,FirstK2RemainingRows811.originalNumerator,FirstK2RemainingRows811.originalDenominator,FirstK2RemainingRows811.originalNumerator0,FirstK2RemainingRows811.originalDenominator0,Recon.PolynomialCircuit.eval]
  · change 0 = FirstK2RemainingRows811.originalValue v N Y Z 0
    simp [FirstK2RemainingRows811.originalValue,FirstK2RemainingRows811.originalNumerator,FirstK2RemainingRows811.originalDenominator,FirstK2RemainingRows811.originalNumerator0,FirstK2RemainingRows811.originalDenominator0,Recon.PolynomialCircuit.eval]
  · change 0 = FirstK2RemainingRows811.originalValue v N Y Z 0
    simp [FirstK2RemainingRows811.originalValue,FirstK2RemainingRows811.originalNumerator,FirstK2RemainingRows811.originalDenominator,FirstK2RemainingRows811.originalNumerator0,FirstK2RemainingRows811.originalDenominator0,Recon.PolynomialCircuit.eval]
  · change value1 v N Y Z = FirstK2RemainingRows811.originalValue v N Y Z 18
    simpa only [named1,mul_one] using binding1 v N Y Z h
  · change 0 = FirstK2RemainingRows811.originalValue v N Y Z 0
    simp [FirstK2RemainingRows811.originalValue,FirstK2RemainingRows811.originalNumerator,FirstK2RemainingRows811.originalDenominator,FirstK2RemainingRows811.originalNumerator0,FirstK2RemainingRows811.originalDenominator0,Recon.PolynomialCircuit.eval]
  · change 0 = FirstK2RemainingRows811.originalValue v N Y Z 0
    simp [FirstK2RemainingRows811.originalValue,FirstK2RemainingRows811.originalNumerator,FirstK2RemainingRows811.originalDenominator,FirstK2RemainingRows811.originalNumerator0,FirstK2RemainingRows811.originalDenominator0,Recon.PolynomialCircuit.eval]
  · change 0 = FirstK2RemainingRows811.originalValue v N Y Z 0
    simp [FirstK2RemainingRows811.originalValue,FirstK2RemainingRows811.originalNumerator,FirstK2RemainingRows811.originalDenominator,FirstK2RemainingRows811.originalNumerator0,FirstK2RemainingRows811.originalDenominator0,Recon.PolynomialCircuit.eval]
  · change value2 v N Y Z = FirstK2RemainingRows811.originalValue v N Y Z 19
    simpa only [named2,mul_one] using binding2 v N Y Z h
  · change 0 = FirstK2RemainingRows811.originalValue v N Y Z 0
    simp [FirstK2RemainingRows811.originalValue,FirstK2RemainingRows811.originalNumerator,FirstK2RemainingRows811.originalDenominator,FirstK2RemainingRows811.originalNumerator0,FirstK2RemainingRows811.originalDenominator0,Recon.PolynomialCircuit.eval]
  · change 0 = FirstK2RemainingRows811.originalValue v N Y Z 0
    simp [FirstK2RemainingRows811.originalValue,FirstK2RemainingRows811.originalNumerator,FirstK2RemainingRows811.originalDenominator,FirstK2RemainingRows811.originalNumerator0,FirstK2RemainingRows811.originalDenominator0,Recon.PolynomialCircuit.eval]
  · change 0 = FirstK2RemainingRows811.originalValue v N Y Z 0
    simp [FirstK2RemainingRows811.originalValue,FirstK2RemainingRows811.originalNumerator,FirstK2RemainingRows811.originalDenominator,FirstK2RemainingRows811.originalNumerator0,FirstK2RemainingRows811.originalDenominator0,Recon.PolynomialCircuit.eval]
  · change value1 v N Y Z = FirstK2RemainingRows811.originalValue v N Y Z 18
    simpa only [named1,mul_one] using binding1 v N Y Z h
  · change 0 = FirstK2RemainingRows811.originalValue v N Y Z 0
    simp [FirstK2RemainingRows811.originalValue,FirstK2RemainingRows811.originalNumerator,FirstK2RemainingRows811.originalDenominator,FirstK2RemainingRows811.originalNumerator0,FirstK2RemainingRows811.originalDenominator0,Recon.PolynomialCircuit.eval]
  · change 0 = FirstK2RemainingRows811.originalValue v N Y Z 0
    simp [FirstK2RemainingRows811.originalValue,FirstK2RemainingRows811.originalNumerator,FirstK2RemainingRows811.originalDenominator,FirstK2RemainingRows811.originalNumerator0,FirstK2RemainingRows811.originalDenominator0,Recon.PolynomialCircuit.eval]
  · change 0 = FirstK2RemainingRows811.originalValue v N Y Z 0
    simp [FirstK2RemainingRows811.originalValue,FirstK2RemainingRows811.originalNumerator,FirstK2RemainingRows811.originalDenominator,FirstK2RemainingRows811.originalNumerator0,FirstK2RemainingRows811.originalDenominator0,Recon.PolynomialCircuit.eval]
  · change value3 v N Y Z = FirstK2RemainingRows811.originalValue v N Y Z 20
    simpa only [named3,mul_one] using binding3 v N Y Z h
  · change 0 = FirstK2RemainingRows811.originalValue v N Y Z 0
    simp [FirstK2RemainingRows811.originalValue,FirstK2RemainingRows811.originalNumerator,FirstK2RemainingRows811.originalDenominator,FirstK2RemainingRows811.originalNumerator0,FirstK2RemainingRows811.originalDenominator0,Recon.PolynomialCircuit.eval]
  · change 0 = FirstK2RemainingRows811.originalValue v N Y Z 0
    simp [FirstK2RemainingRows811.originalValue,FirstK2RemainingRows811.originalNumerator,FirstK2RemainingRows811.originalDenominator,FirstK2RemainingRows811.originalNumerator0,FirstK2RemainingRows811.originalDenominator0,Recon.PolynomialCircuit.eval]
  · change 0 = FirstK2RemainingRows811.originalValue v N Y Z 0
    simp [FirstK2RemainingRows811.originalValue,FirstK2RemainingRows811.originalNumerator,FirstK2RemainingRows811.originalDenominator,FirstK2RemainingRows811.originalNumerator0,FirstK2RemainingRows811.originalDenominator0,Recon.PolynomialCircuit.eval]
  · change value1 v N Y Z = FirstK2RemainingRows811.originalValue v N Y Z 18
    simpa only [named1,mul_one] using binding1 v N Y Z h
  · change 0 = FirstK2RemainingRows811.originalValue v N Y Z 0
    simp [FirstK2RemainingRows811.originalValue,FirstK2RemainingRows811.originalNumerator,FirstK2RemainingRows811.originalDenominator,FirstK2RemainingRows811.originalNumerator0,FirstK2RemainingRows811.originalDenominator0,Recon.PolynomialCircuit.eval]
  · change 0 = FirstK2RemainingRows811.originalValue v N Y Z 0
    simp [FirstK2RemainingRows811.originalValue,FirstK2RemainingRows811.originalNumerator,FirstK2RemainingRows811.originalDenominator,FirstK2RemainingRows811.originalNumerator0,FirstK2RemainingRows811.originalDenominator0,Recon.PolynomialCircuit.eval]
  · change 0 = FirstK2RemainingRows811.originalValue v N Y Z 0
    simp [FirstK2RemainingRows811.originalValue,FirstK2RemainingRows811.originalNumerator,FirstK2RemainingRows811.originalDenominator,FirstK2RemainingRows811.originalNumerator0,FirstK2RemainingRows811.originalDenominator0,Recon.PolynomialCircuit.eval]
  · change value4 v N Y Z = FirstK2RemainingRows811.originalValue v N Y Z 21
    simpa only [named4,mul_one] using binding4 v N Y Z h
  · change 0 = FirstK2RemainingRows811.originalValue v N Y Z 0
    simp [FirstK2RemainingRows811.originalValue,FirstK2RemainingRows811.originalNumerator,FirstK2RemainingRows811.originalDenominator,FirstK2RemainingRows811.originalNumerator0,FirstK2RemainingRows811.originalDenominator0,Recon.PolynomialCircuit.eval]
  · change 0 = FirstK2RemainingRows811.originalValue v N Y Z 0
    simp [FirstK2RemainingRows811.originalValue,FirstK2RemainingRows811.originalNumerator,FirstK2RemainingRows811.originalDenominator,FirstK2RemainingRows811.originalNumerator0,FirstK2RemainingRows811.originalDenominator0,Recon.PolynomialCircuit.eval]
  · change 0 = FirstK2RemainingRows811.originalValue v N Y Z 0
    simp [FirstK2RemainingRows811.originalValue,FirstK2RemainingRows811.originalNumerator,FirstK2RemainingRows811.originalDenominator,FirstK2RemainingRows811.originalNumerator0,FirstK2RemainingRows811.originalDenominator0,Recon.PolynomialCircuit.eval]
  · change value5 v N Y Z = FirstK2RemainingRows811.originalValue v N Y Z 22
    simpa only [named5,mul_one] using binding5 v N Y Z h
  · change 0 = FirstK2RemainingRows811.originalValue v N Y Z 0
    simp [FirstK2RemainingRows811.originalValue,FirstK2RemainingRows811.originalNumerator,FirstK2RemainingRows811.originalDenominator,FirstK2RemainingRows811.originalNumerator0,FirstK2RemainingRows811.originalDenominator0,Recon.PolynomialCircuit.eval]
  · change 0 = FirstK2RemainingRows811.originalValue v N Y Z 0
    simp [FirstK2RemainingRows811.originalValue,FirstK2RemainingRows811.originalNumerator,FirstK2RemainingRows811.originalDenominator,FirstK2RemainingRows811.originalNumerator0,FirstK2RemainingRows811.originalDenominator0,Recon.PolynomialCircuit.eval]
  · change 0 = FirstK2RemainingRows811.originalValue v N Y Z 0
    simp [FirstK2RemainingRows811.originalValue,FirstK2RemainingRows811.originalNumerator,FirstK2RemainingRows811.originalDenominator,FirstK2RemainingRows811.originalNumerator0,FirstK2RemainingRows811.originalDenominator0,Recon.PolynomialCircuit.eval]
  · change value1 v N Y Z = FirstK2RemainingRows811.originalValue v N Y Z 23
    simpa only [named6,mul_one] using binding6 v N Y Z h
  · change 0 = FirstK2RemainingRows811.originalValue v N Y Z 0
    simp [FirstK2RemainingRows811.originalValue,FirstK2RemainingRows811.originalNumerator,FirstK2RemainingRows811.originalDenominator,FirstK2RemainingRows811.originalNumerator0,FirstK2RemainingRows811.originalDenominator0,Recon.PolynomialCircuit.eval]
  · change 0 = FirstK2RemainingRows811.originalValue v N Y Z 0
    simp [FirstK2RemainingRows811.originalValue,FirstK2RemainingRows811.originalNumerator,FirstK2RemainingRows811.originalDenominator,FirstK2RemainingRows811.originalNumerator0,FirstK2RemainingRows811.originalDenominator0,Recon.PolynomialCircuit.eval]
  · change 0 = FirstK2RemainingRows811.originalValue v N Y Z 0
    simp [FirstK2RemainingRows811.originalValue,FirstK2RemainingRows811.originalNumerator,FirstK2RemainingRows811.originalDenominator,FirstK2RemainingRows811.originalNumerator0,FirstK2RemainingRows811.originalDenominator0,Recon.PolynomialCircuit.eval]
  · change value6 v N Y Z = FirstK2RemainingRows811.originalValue v N Y Z 24
    simpa only [named7,mul_one] using binding7 v N Y Z h
  · change 0 = FirstK2RemainingRows811.originalValue v N Y Z 0
    simp [FirstK2RemainingRows811.originalValue,FirstK2RemainingRows811.originalNumerator,FirstK2RemainingRows811.originalDenominator,FirstK2RemainingRows811.originalNumerator0,FirstK2RemainingRows811.originalDenominator0,Recon.PolynomialCircuit.eval]
  · change 0 = FirstK2RemainingRows811.originalValue v N Y Z 0
    simp [FirstK2RemainingRows811.originalValue,FirstK2RemainingRows811.originalNumerator,FirstK2RemainingRows811.originalDenominator,FirstK2RemainingRows811.originalNumerator0,FirstK2RemainingRows811.originalDenominator0,Recon.PolynomialCircuit.eval]
  · change 0 = FirstK2RemainingRows811.originalValue v N Y Z 0
    simp [FirstK2RemainingRows811.originalValue,FirstK2RemainingRows811.originalNumerator,FirstK2RemainingRows811.originalDenominator,FirstK2RemainingRows811.originalNumerator0,FirstK2RemainingRows811.originalDenominator0,Recon.PolynomialCircuit.eval]
  · change 0 = FirstK2RemainingRows811.originalValue v N Y Z 0
    simp [FirstK2RemainingRows811.originalValue,FirstK2RemainingRows811.originalNumerator,FirstK2RemainingRows811.originalDenominator,FirstK2RemainingRows811.originalNumerator0,FirstK2RemainingRows811.originalDenominator0,Recon.PolynomialCircuit.eval]
  · change 0 = FirstK2RemainingRows811.originalValue v N Y Z 0
    simp [FirstK2RemainingRows811.originalValue,FirstK2RemainingRows811.originalNumerator,FirstK2RemainingRows811.originalDenominator,FirstK2RemainingRows811.originalNumerator0,FirstK2RemainingRows811.originalDenominator0,Recon.PolynomialCircuit.eval]

theorem actual_matrix_at (v : K) [Ore.QGeneric v] (n k2 k3 : ℕ) (hk : k2<n) (j : Fin 44) :
    row02 v (v^n) ((v^k2)^2) ((v^k3)^2) j=
      SecondSourceAssembly811.serializedMatrix v n k2 k3 2 j := by
  rw [row_binding _ _ _ _ (JonesRec.Holonomic.PhysicalSecondSelectedM811.Guards.regular_at v n k2 k3 hk)]
  change FirstK2RemainingRows811.originalRemaining v (v^n) ((v^k2)^2) ((v^k3)^2) 0 2 j = _
  exact FirstK2RemainingBinding811.original_remaining_matrix_at v n k2 k3 hk 0 2 j
#print axioms row_binding
#print axioms actual_matrix_at
end
end JonesRec.Holonomic.PhysicalSecondSelectedM811.R02

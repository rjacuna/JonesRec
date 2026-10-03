import JonesRec.Holonomic.PhysicalSecondSelectedM811.Bindings
import Mathlib.Tactic.FinCases

namespace JonesRec.Holonomic.PhysicalSecondSelectedM811.R19
open JonesRec.Holonomic.PhysicalSecondSelectedM811.Data JonesRec.Holonomic.PhysicalSecondSelectedM811.Bindings
noncomputable section
variable {K : Type*} [Field K]

def flatRow (v N Y Z : K) (j : Fin 44) : K := FirstK2RemainingRows811.originalRemaining v N Y Z 1 3 j

theorem row_binding (v N Y Z : K) (h : Regular v N Y Z) (j : Fin 44) :
    row19 v N Y Z j=flatRow v N Y Z j := by
  fin_cases j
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
  · change 0 = FirstK2RemainingRows811.originalValue v N Y Z 0
    simp [FirstK2RemainingRows811.originalValue,FirstK2RemainingRows811.originalNumerator,FirstK2RemainingRows811.originalDenominator,FirstK2RemainingRows811.originalNumerator0,FirstK2RemainingRows811.originalDenominator0,Recon.PolynomialCircuit.eval]
  · change 0 = FirstK2RemainingRows811.originalValue v N Y Z 0
    simp [FirstK2RemainingRows811.originalValue,FirstK2RemainingRows811.originalNumerator,FirstK2RemainingRows811.originalDenominator,FirstK2RemainingRows811.originalNumerator0,FirstK2RemainingRows811.originalDenominator0,Recon.PolynomialCircuit.eval]
  · change 0 = FirstK2RemainingRows811.originalValue v N Y Z 0
    simp [FirstK2RemainingRows811.originalValue,FirstK2RemainingRows811.originalNumerator,FirstK2RemainingRows811.originalDenominator,FirstK2RemainingRows811.originalNumerator0,FirstK2RemainingRows811.originalDenominator0,Recon.PolynomialCircuit.eval]
  · change 0 = FirstK2RemainingRows811.originalValue v N Y Z 0
    simp [FirstK2RemainingRows811.originalValue,FirstK2RemainingRows811.originalNumerator,FirstK2RemainingRows811.originalDenominator,FirstK2RemainingRows811.originalNumerator0,FirstK2RemainingRows811.originalDenominator0,Recon.PolynomialCircuit.eval]
  · change value14 v N Y Z = FirstK2RemainingRows811.originalValue v N Y Z 35
    simpa only [named15,mul_one] using binding15 v N Y Z h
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
  · change 0 = FirstK2RemainingRows811.originalValue v N Y Z 0
    simp [FirstK2RemainingRows811.originalValue,FirstK2RemainingRows811.originalNumerator,FirstK2RemainingRows811.originalDenominator,FirstK2RemainingRows811.originalNumerator0,FirstK2RemainingRows811.originalDenominator0,Recon.PolynomialCircuit.eval]
  · change 0 = FirstK2RemainingRows811.originalValue v N Y Z 0
    simp [FirstK2RemainingRows811.originalValue,FirstK2RemainingRows811.originalNumerator,FirstK2RemainingRows811.originalDenominator,FirstK2RemainingRows811.originalNumerator0,FirstK2RemainingRows811.originalDenominator0,Recon.PolynomialCircuit.eval]
  · change value15 v N Y Z = FirstK2RemainingRows811.originalValue v N Y Z 36
    simpa only [named16,mul_one] using binding16 v N Y Z h
  · change 0 = FirstK2RemainingRows811.originalValue v N Y Z 0
    simp [FirstK2RemainingRows811.originalValue,FirstK2RemainingRows811.originalNumerator,FirstK2RemainingRows811.originalDenominator,FirstK2RemainingRows811.originalNumerator0,FirstK2RemainingRows811.originalDenominator0,Recon.PolynomialCircuit.eval]
  · change 0 = FirstK2RemainingRows811.originalValue v N Y Z 0
    simp [FirstK2RemainingRows811.originalValue,FirstK2RemainingRows811.originalNumerator,FirstK2RemainingRows811.originalDenominator,FirstK2RemainingRows811.originalNumerator0,FirstK2RemainingRows811.originalDenominator0,Recon.PolynomialCircuit.eval]
  · change 0 = FirstK2RemainingRows811.originalValue v N Y Z 0
    simp [FirstK2RemainingRows811.originalValue,FirstK2RemainingRows811.originalNumerator,FirstK2RemainingRows811.originalDenominator,FirstK2RemainingRows811.originalNumerator0,FirstK2RemainingRows811.originalDenominator0,Recon.PolynomialCircuit.eval]
  · change value16 v N Y Z = FirstK2RemainingRows811.originalValue v N Y Z 37
    simpa only [named17,mul_one] using binding17 v N Y Z h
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
  · change 0 = FirstK2RemainingRows811.originalValue v N Y Z 0
    simp [FirstK2RemainingRows811.originalValue,FirstK2RemainingRows811.originalNumerator,FirstK2RemainingRows811.originalDenominator,FirstK2RemainingRows811.originalNumerator0,FirstK2RemainingRows811.originalDenominator0,Recon.PolynomialCircuit.eval]
  · change 0 = FirstK2RemainingRows811.originalValue v N Y Z 0
    simp [FirstK2RemainingRows811.originalValue,FirstK2RemainingRows811.originalNumerator,FirstK2RemainingRows811.originalDenominator,FirstK2RemainingRows811.originalNumerator0,FirstK2RemainingRows811.originalDenominator0,Recon.PolynomialCircuit.eval]
  · change value17 v N Y Z = FirstK2RemainingRows811.originalValue v N Y Z 38
    simpa only [named18,mul_one] using binding18 v N Y Z h
  · change 0 = FirstK2RemainingRows811.originalValue v N Y Z 0
    simp [FirstK2RemainingRows811.originalValue,FirstK2RemainingRows811.originalNumerator,FirstK2RemainingRows811.originalDenominator,FirstK2RemainingRows811.originalNumerator0,FirstK2RemainingRows811.originalDenominator0,Recon.PolynomialCircuit.eval]
  · change 0 = FirstK2RemainingRows811.originalValue v N Y Z 0
    simp [FirstK2RemainingRows811.originalValue,FirstK2RemainingRows811.originalNumerator,FirstK2RemainingRows811.originalDenominator,FirstK2RemainingRows811.originalNumerator0,FirstK2RemainingRows811.originalDenominator0,Recon.PolynomialCircuit.eval]
  · change 0 = FirstK2RemainingRows811.originalValue v N Y Z 0
    simp [FirstK2RemainingRows811.originalValue,FirstK2RemainingRows811.originalNumerator,FirstK2RemainingRows811.originalDenominator,FirstK2RemainingRows811.originalNumerator0,FirstK2RemainingRows811.originalDenominator0,Recon.PolynomialCircuit.eval]
  · change value18 v N Y Z = FirstK2RemainingRows811.originalValue v N Y Z 39
    simpa only [named19,mul_one] using binding19 v N Y Z h

theorem actual_matrix_at (v : K) [Ore.QGeneric v] (n k2 k3 : ℕ) (hk : k2<n) (j : Fin 44) :
    row19 v (v^n) ((v^k2)^2) ((v^k3)^2) j=
      SecondSourceAssembly811.serializedMatrix v n k2 k3 19 j := by
  rw [row_binding _ _ _ _ (JonesRec.Holonomic.PhysicalSecondSelectedM811.Guards.regular_at v n k2 k3 hk)]
  change FirstK2RemainingRows811.originalRemaining v (v^n) ((v^k2)^2) ((v^k3)^2) 1 3 j = _
  exact FirstK2RemainingBinding811.original_remaining_matrix_at v n k2 k3 hk 1 3 j
#print axioms row_binding
#print axioms actual_matrix_at
end
end JonesRec.Holonomic.PhysicalSecondSelectedM811.R19

import JonesRec.Recon.SuppliedPolynomialCircuit

namespace JonesRec.Recon.SuppliedPolynomialCircuitCheck
open PolynomialCircuit SuppliedPolynomialCircuit
open JonesRec.Ore.PackedNat

noncomputable def leaves : Fin 2 → Polynomial ℕ := ![poly [1,2,1], poly [1,1]]
def packed : Fin 2 → ℕ := ![289,17]
def relation : Expr 2 := .add (.var 0) (.mul (.int (-1)) (.pow (.var 1) 2))

theorem packed_binding (j : Fin 2) : packed j = (leaves j).eval 16 := by
  fin_cases j <;> simp [packed, leaves, eval_poly] <;> decide

theorem dense_square :
    PolynomialCircuit.eval (fun j => (leaves j).map (Nat.castRingHom ℤ)) relation = 0 := by
  apply zero_of_supplied_checks leaves relation 16 8 packed packed_binding
    (ms := [11]) (fuel := 3)
  · simp [relation, bound, leaves, eval_poly, Nat.ofDigits]
  · decide
  · simp
  · decide
  · intro p hp
    simp only [List.mem_singleton] at hp
    subst p
    decide

/-- A corrupted supplied value fails the actual digit checker. -/
theorem corrupted_literal_rejected :
    digitsCheck 16 11 3
      (fastParts ![290,17] relation).1 (fastParts ![290,17] relation).2 = false := by
  decide

/-- It also fails the independent semantic binding requirement. -/
theorem corrupted_binding_rejected : 290 ≠ (leaves 0).eval 16 := by
  simp [leaves, eval_poly]
  decide

end JonesRec.Recon.SuppliedPolynomialCircuitCheck

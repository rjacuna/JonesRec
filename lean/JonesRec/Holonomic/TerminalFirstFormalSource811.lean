import JonesRec.Holonomic.TerminalFirstRecovery811
import JonesRec.Holonomic.TerminalOriginalBinding811
import JonesRec.Ore.Check.Ann.A811StoredBraidAction
import Mathlib.FieldTheory.RatFunc.AsPolynomial

/-! Instantiate the independently proved terminal source identities at the
formal parameter of the actual8_11 Jones sequence. These are source relations,
not the unfinished annihilation theorem for the raw stored operator. -/
namespace JonesRec.Holonomic.TerminalFirstFormalSource811
open JonesRec.Ore.Check.Ann
open scoped Matrix BigOperators
noncomputable section

abbrev v : RatFunc ℚ := A811StoredBraidAction.formalV

theorem parameter_generic : Ore.QGeneric v := by
  exact QSeries.RacahNewton.generic_power RatFunc.X 2 (by decide)

theorem parameter_transcendental : Transcendental ℚ v := by
  have hx : Transcendental ℚ (RatFunc.X : RatFunc ℚ) := by
    convert RatFunc.transcendental_X (K := ℚ) using 1
    all_goals exact Subsingleton.elim _ _
  exact hx.pow (n := 2) (by decide)

theorem actual_first_source_constraint (n : ℕ) (r : Fin 2) :
    dotProduct (TerminalFirstRecipes811.scalarConstraint2x8 v (v^n) r)
      (TerminalFirstState811.firstSource8 v n)=0 := by
  letI := parameter_generic
  exact TerminalFirstPrimitive811.actual_first_source_constraint v
    parameter_transcendental n r

theorem actual_terminal_constraints (n k3 : ℕ) :
    (TerminalFirstRecipes811.originalHgen4x16 v (v^n)).mulVec
      (SecondSourceTerminalSource811.serializedTerminalSource16 v n k3)=0 := by
  letI := parameter_generic
  exact TerminalFirstPrimitive811.actual_terminal_constraints v
    parameter_transcendental n k3

theorem actual_terminal_matrix_recovery (n k3 : ℕ) :
    SecondSourceTerminalSource811.serializedTerminalSource16 v n k3=
      (TerminalFirstRecovery811.recoveryMatrix16x12 v (v^n)).mulVec
        (ThirdCoupledSource811.actualTerminalFamily12 v n k3) := by
  letI := parameter_generic
  exact TerminalFirstRecovery811.actual_terminal_matrix_recovery v
    parameter_transcendental n k3

theorem actual_full_terminal_recovery (n k3 : ℕ) (hk : k3≤n) :
    ThirdEndpointSource811.serializedSource44 v n n k3=
      (SecondSourceTerminalSource811.serializedTerminalMatrix v (v^n) ((v^k3)^2)*
        TerminalFirstRecovery811.recoveryMatrix16x12 v (v^n)).mulVec
          (ThirdCoupledSource811.actualTerminalFamily12 v n k3) := by
  letI := parameter_generic
  exact TerminalFirstRecovery811.actual_full_terminal_recovery v
    parameter_transcendental n k3 hk

/-- The literal stored Et table, rather than only its canonical factorization,
acts on the actual retained terminal source at the formal Jones parameter. -/
theorem actual_original_terminal (n k3 : ℕ) (hk : k3≤n) :
    ThirdEndpointSource811.serializedSource44 v n n k3=
      (TerminalOriginalTensor811.Data.originalMatrix v (v^n)
        ((v^n)^2) ((v^k3)^2)).mulVec
          (ThirdCoupledSource811.actualTerminalFamily12 v n k3) := by
  letI := parameter_generic
  exact TerminalOriginalBinding811.actual_original_terminal v
    parameter_transcendental n k3 hk

theorem actual_original_contraction (n k3 : ℕ) (hk : k3≤n)
    (a : Fin 44 → RatFunc ℚ) :
    dotProduct a (ThirdEndpointSource811.serializedSource44 v n n k3)=
      dotProduct (fun j : Fin 12 => ∑ r : Fin 44,
          a r*TerminalOriginalTensor811.Data.originalMatrix v (v^n)
            ((v^n)^2) ((v^k3)^2) r j)
        (ThirdCoupledSource811.actualTerminalFamily12 v n k3) := by
  letI := parameter_generic
  exact TerminalOriginalBinding811.actual_original_contraction v
    parameter_transcendental n k3 hk a

#print axioms parameter_generic
#print axioms parameter_transcendental
#print axioms actual_first_source_constraint
#print axioms actual_terminal_constraints
#print axioms actual_terminal_matrix_recovery
#print axioms actual_full_terminal_recovery
#print axioms actual_original_terminal
#print axioms actual_original_contraction
end
end JonesRec.Holonomic.TerminalFirstFormalSource811

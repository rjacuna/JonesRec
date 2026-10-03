import JonesRec.Holonomic.TerminalFirstFormalSource811

/-! Transfer the independently proved two first-axis constraints to the
genuine born3 upper source. Both coordinate descriptions are actual source
definitions; a proved nonzero tail coefficient is canceled. -/
namespace JonesRec.Holonomic.BornUpperConstraints811
open ThirdEndpointSource811 ThirdEndpointTail811 ThirdEndpointRational811
open SecondSourceTerminalSource811 TerminalFirstRecipes811
open scoped Matrix BigOperators
noncomputable section
variable {K : Type*} [Field K]

def upperSource8 (v : K) (n : ℕ) (a : Fin 8) : K :=
  born3Source v n n (keptIncident a)

theorem actual_upper_coordinate (v : K) [Ore.QGeneric v] (n : ℕ) (a : Fin 8) :
    weightedTail v n n 1*upperSource8 v n a=
      TerminalFirstState811.outside v n n 1*TerminalFirstState811.firstSource8 v n a := by
  calc
    weightedTail v n n 1*upperSource8 v n a=
        source44 v n n n (keptIncident a,1) :=
      (actual_source_component v n n le_rfl (keptIncident a,1)).symm
    _=terminalSource16 v n n (a,1) := rfl
    _=TerminalFirstState811.outside v n n 1*TerminalFirstState811.firstSource8 v n a :=
      TerminalFirstState811.actual_terminal_source16 v n n a 1

theorem endpoint_tail_ne (v : K) [Ore.QGeneric v] (n : ℕ) :
    weightedTail v n n 1 ≠ 0 := by
  rw [original_tail_at]
  unfold tailFraction
  apply div_ne_zero
  · have h : tailNumerator v (v^n) ((v^n)^2) 1=
        -(v^2*(v^n)^2-1)*(v^n)^2*(v^2-1) := by
      simp [tailNumerator]
      ring
    rw [h]
    exact mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr (regular_at v n n).color)
      (pow_ne_zero _ (regular_at v n n).N_ne)) (regular_at v n n).quantum
  · exact tail_denominators_ne v (v^n) ((v^n)^2) (regular_at v n n) 1

/-- The same original scalar rows vanish on the actual upper born source. -/
theorem actual_upper_constraints (v : K) [Ore.QGeneric v] [Algebra ℚ K]
    (hv : Transcendental ℚ v) (n : ℕ) (r : Fin 2) :
    dotProduct (scalarConstraint2x8 v (v^n) r) (upperSource8 v n)=0 := by
  apply (mul_left_cancel₀ (endpoint_tail_ne v n))
  calc
    weightedTail v n n 1*dotProduct (scalarConstraint2x8 v (v^n) r) (upperSource8 v n)=
        TerminalFirstState811.outside v n n 1*
          dotProduct (scalarConstraint2x8 v (v^n) r) (TerminalFirstState811.firstSource8 v n) := by
      unfold dotProduct
      rw [Finset.mul_sum,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro a _
      have h := actual_upper_coordinate v n a
      linear_combination scalarConstraint2x8 v (v^n) r a*h
    _=weightedTail v n n 1*0 := by
      rw [TerminalFirstPrimitive811.actual_first_source_constraint v hv n r]
      simp

#print axioms actual_upper_coordinate
#print axioms endpoint_tail_ne
#print axioms actual_upper_constraints
end
end JonesRec.Holonomic.BornUpperConstraints811

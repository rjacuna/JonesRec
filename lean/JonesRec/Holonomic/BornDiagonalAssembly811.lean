import JonesRec.Holonomic.BornDiagonalCompact811

/-! Assemble the independently derived physical diagonal source from a
literal row comparison modulo the two proved actual upper constraints.
The coefficient premise contains only scalar identities, never source
vanishing or an annihilation assertion. -/
namespace JonesRec.Holonomic.BornDiagonalAssembly811
open ThirdEndpointSource811 BornUpperConstraints811 BornDiagonalCompact811
open SecondSourceTerminalSource811 TerminalFirstRecipes811
open scoped Matrix BigOperators
noncomputable section
variable {K : Type*} [Field K]

def contractedRow (v N : K) (d : Fin 11 → K) : Fin 8 → K :=
  fun a => ∑ i : Fin 11, d i*terminalIncidentMatrix v N i a

/-- Pure scalar comparison obligation: original dense row, actual derived
physical row, and explicit multipliers of independently proved constraints. -/
def CoefficientIdentity (v : K) (n : ℕ) (d : Fin 11 → K) (l : Fin 2 → K) : Prop :=
  ∀ a : Fin 8, contractedRow v (v^n) d a =
    gamma v (v^n)*PhysicalSecondCreatedPrefix811.prefixRow v n a +
      l 0*scalarConstraint2x8 v (v^n) 0 a +
      l 1*scalarConstraint2x8 v (v^n) 1 a

theorem actual_source_row (v : K) [Ore.QGeneric v] [Algebra ℚ K]
    (hv : Transcendental ℚ v) (n : ℕ) (d : Fin 11 → K) (l : Fin 2 → K)
    (hc : CoefficientIdentity v n d l) :
    born3Source v (n+1) (n+1) 0 = dotProduct d (born3Source v n n) := by
  rw [BornDiagonalPhysical811.actual_upper_contraction]
  change _ = dotProduct (contractedRow v (v^n) d) (upperSource8 v n)
  have he : contractedRow v (v^n) d =
      gamma v (v^n) • PhysicalSecondCreatedPrefix811.prefixRow v n +
        l 0 • scalarConstraint2x8 v (v^n) 0 +
        l 1 • scalarConstraint2x8 v (v^n) 1 := by
    funext a
    exact hc a
  rw [he,add_dotProduct,add_dotProduct,smul_dotProduct,smul_dotProduct,smul_dotProduct,
    actual_upper_constraints v hv n 0,actual_upper_constraints v hv n 1]
  simpa only [smul_eq_mul,mul_zero,add_zero] using actual_rational_diagonal_upper v n

/-- At the actual formal Jones parameter, genericity and transcendence are
proved internally; only the concrete scalar comparison remains to check. -/
theorem actual_formal_source_row (n : ℕ) (d : Fin 11 → RatFunc ℚ)
    (l : Fin 2 → RatFunc ℚ)
    (hc : CoefficientIdentity TerminalFirstFormalSource811.v n d l) :
    born3Source TerminalFirstFormalSource811.v (n+1) (n+1) 0 =
      dotProduct d (born3Source TerminalFirstFormalSource811.v n n) := by
  letI := TerminalFirstFormalSource811.parameter_generic
  exact actual_source_row TerminalFirstFormalSource811.v
    TerminalFirstFormalSource811.parameter_transcendental n d l hc

#print axioms actual_formal_source_row
#print axioms actual_source_row
end
end JonesRec.Holonomic.BornDiagonalAssembly811

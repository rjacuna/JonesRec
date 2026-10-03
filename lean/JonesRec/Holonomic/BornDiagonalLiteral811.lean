import JonesRec.Holonomic.BornDiagonalAssembly811
import JonesRec.Holonomic.BornDiagonalLiteral811.C0
import JonesRec.Holonomic.BornDiagonalLiteral811.C1
import JonesRec.Holonomic.BornDiagonalLiteral811.C2
import JonesRec.Holonomic.BornDiagonalLiteral811.C3
import JonesRec.Holonomic.BornDiagonalLiteral811.C4
import JonesRec.Holonomic.BornDiagonalLiteral811.C5
import JonesRec.Holonomic.BornDiagonalLiteral811.C6
import JonesRec.Holonomic.BornDiagonalLiteral811.C7

namespace JonesRec.Holonomic.BornDiagonalLiteral811
open TerminalFirstRecipes811 TerminalFirstGuards811 SecondSourceTerminalSource811 BornDiagonalCompact811
open scoped Matrix BigOperators
noncomputable section
variable {K : Type*} [Field K]

theorem compactG_binding (v N : K) : compactG v N = scalarConstraint2x8 v N := by
  funext r a
  fin_cases r <;> fin_cases a <;>
    simp [compactG,scalarConstraint2x8,scalarConstraint2x8Ids,
      scalarConstraint2x8Ids0,scalarConstraint2x8Ids1,valueOpt,
      Matrix.cons_val,gvalue66_binding,gvalue67_binding,gvalue68_binding,
      gvalue69_binding,gvalue70_binding,TerminalFirstRecovery811.unit_value]

theorem prefixRational_at (v : K) [Ore.QGeneric v] (n : ℕ) :
    prefixRational v (v^n) = PhysicalSecondCreatedPrefix811.prefixRow v n := by
  funext a
  fin_cases a <;>
    simp [prefixRational,PhysicalSecondCreatedPrefix811.prefixRow,
      PhysicalSecondCreatedPrefix811.constantCoefficient,
      PhysicalSecondCreatedPrefix811.mixedCoefficient,
      div_eq_mul_inv,BornColorCompact811.reciprocal_top]

theorem coefficient_identity (v N : K) (h : Regular v N 1) (a : Fin 8) :
    (∑ i : Fin 11, originalRow v N i * terminalIncidentMatrix v N i a) =
      gamma v N * prefixRational v N a + multipliers v N 0 * scalarConstraint2x8 v N 0 a +
        multipliers v N 1 * scalarConstraint2x8 v N 1 a := by
  rw [← compactG_binding]
  simp only [multipliers,Matrix.cons_val_zero,Matrix.cons_val_one]
  fin_cases a
  · exact C0.coefficient v N h
  · exact C1.coefficient v N h
  · exact C2.coefficient v N h
  · exact C3.coefficient v N h
  · exact C4.coefficient v N h
  · exact C5.coefficient v N h
  · exact C6.coefficient v N h
  · exact C7.coefficient v N h

theorem actual_coefficient_identity (v : K) [Ore.QGeneric v] [Algebra ℚ K]
    (hv : Transcendental ℚ v) (n : ℕ) (a : Fin 8) :
    (∑ i : Fin 11, originalRow v (v^n) i * terminalIncidentMatrix v (v^n) i a) =
      gamma v (v^n) * PhysicalSecondCreatedPrefix811.prefixRow v n a +
        multipliers v (v^n) 0 * scalarConstraint2x8 v (v^n) 0 a +
        multipliers v (v^n) 1 * scalarConstraint2x8 v (v^n) 1 a := by
  rw [← prefixRational_at v n]
  exact coefficient_identity v (v^n) (first_lower_guard v hv n) a

#print axioms compactG_binding
#print axioms prefixRational_at
#print axioms coefficient_identity
#print axioms actual_coefficient_identity
end

noncomputable section
variable {K : Type*} [Field K]
theorem actual_source_row (v : K) [Ore.QGeneric v] [Algebra ℚ K]
    (hv : Transcendental ℚ v) (n : ℕ) :
    ThirdEndpointSource811.born3Source v (n+1) (n+1) 0 =
      dotProduct (originalRow v (v^n)) (ThirdEndpointSource811.born3Source v n n) := by
  apply BornDiagonalAssembly811.actual_source_row v hv n
    (originalRow v (v^n)) (multipliers v (v^n))
  exact actual_coefficient_identity v hv n

theorem actual_formal_source_row (n : ℕ) :
    ThirdEndpointSource811.born3Source TerminalFirstFormalSource811.v (n+1) (n+1) 0 =
      dotProduct (originalRow TerminalFirstFormalSource811.v (TerminalFirstFormalSource811.v^n))
        (ThirdEndpointSource811.born3Source TerminalFirstFormalSource811.v n n) := by
  letI := TerminalFirstFormalSource811.parameter_generic
  exact actual_source_row TerminalFirstFormalSource811.v
    TerminalFirstFormalSource811.parameter_transcendental n
#print axioms actual_source_row
#print axioms actual_formal_source_row
end
end JonesRec.Holonomic.BornDiagonalLiteral811

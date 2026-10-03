import JonesRec.Holonomic.PhysicalFirstLiteral811
import JonesRec.Holonomic.PhysicalSecondCreatedRational811
import JonesRec.Holonomic.ThirdSourceReadout811
import JonesRec.Holonomic.TerminalFirstFormalSource811

/-! Actual physical coupled color decomposition before second-index
primitive assembly. The old second-index box uses the original firstC44
row; the new second face is retained and derived separately. -/
namespace JonesRec.Holonomic.PhysicalCoupledColorDecomposition811
open ThirdCoupledSource811 ThirdEndpointSource811 ThirdSourceReadout811
open ThirdSourceMoments811 PhysicalFirstLiteral811
open scoped Matrix BigOperators
noncomputable section
variable {K : Type*} [Field K]

theorem actual_physical_sum (v : K) (n k3 : ℕ) :
    actualCoupled174 v n k3 0 =
      ∑ k2 ∈ Finset.range (n+1), serializedSource44 v n k2 k3 0 := by
  rw [coupled_physical,actual_quotient_component,moment_coordinates_zero]
  simp only [Prod.fst,Prod.snd,literal_shape_zero,one_mul]

theorem actual_old_color_row (v : K) [Ore.QGeneric v] (n k2 k3 : ℕ)
    (h2 : k2≤n) (h3 : k3≤n) :
    serializedSource44 v (n+1) k2 k3 0 =
      dotProduct (originalRow v (v^n) ((v^k2)^2) ((v^k3)^2))
        (source44 v n k2 k3) := by
  rw [serialized_physical,Finset.mul_sum]
  exact PhysicalFirstLiteral811.actual_source_row v n k2 k3 h2 h3

/-- Splitting the genuine next color box retains the new second face.
The old color law is used only in its proved domain k2,k3 <= n. -/
theorem actual_color_split (v : K) [Ore.QGeneric v] (n k3 : ℕ) (h3 : k3≤n) :
    actualCoupled174 v (n+1) k3 0 =
      (∑ k2 ∈ Finset.range (n+1),
        dotProduct (originalRow v (v^n) ((v^k2)^2) ((v^k3)^2))
          (source44 v n k2 k3)) +
      serializedSource44 v (n+1) (n+1) k3 0 := by
  rw [actual_physical_sum,Finset.sum_range_succ]
  congr 1
  apply Finset.sum_congr rfl
  intro k2 hk2
  exact actual_old_color_row v n k2 k3 (Nat.le_of_lt_succ (Finset.mem_range.mp hk2)) h3

/-- Complete physical decomposition on actual old sources, including the
independently derived new second face and genuine first-created children. -/
theorem actual_color_terminal12 (v : K) [Ore.QGeneric v] [Algebra ℚ K]
    (hv : Transcendental ℚ v) (n k3 : ℕ) (h3 : k3≤n) :
    actualCoupled174 v (n+1) k3 0 =
      (∑ k2 ∈ Finset.range (n+1),
        dotProduct (originalRow v (v^n) ((v^k2)^2) ((v^k3)^2))
          (source44 v n k2 k3)) +
      PhysicalSecondCreatedRational811.rationalFaceCoefficient v (v^n) ((v^k3)^2)*
        dotProduct (PhysicalSecondCreated811.serializedTerminalRow16 v n)
          ((TerminalFirstRecovery811.recoveryMatrix16x12 v (v^n)).mulVec
            (actualTerminalFamily12 v n k3)) := by
  rw [actual_color_split v n k3 h3,
    PhysicalSecondCreatedRational811.actual_created_terminal12 v hv n k3 h3]

/-- Original firstC44 coefficients in the exact serialized source layout. -/
def originalFirstRow44 (v N Y Z : K) (r : Fin 44) : K :=
  originalRow v N Y Z ((finProdFinEquiv : Fin 11 × Fin 4 ≃ Fin 44).symm r)

theorem original_first_contraction (v : K) (n k2 k3 : ℕ) :
    dotProduct (originalRow v (v^n) ((v^k2)^2) ((v^k3)^2)) (source44 v n k2 k3) =
      dotProduct (originalFirstRow44 v (v^n) ((v^k2)^2) ((v^k3)^2))
        (serializedSource44 v n k2 k3) := by
  simp only [dotProduct,originalFirstRow44,serializedSource44]
  exact Fintype.sum_equiv (finProdFinEquiv : Fin 11 × Fin 4 ≃ Fin 44) _ _
    (by intro j; simp)

/-- Same actual color decomposition in the literal44 coefficient layout
used by the second-index local certificate. No primitive law is presumed. -/
theorem actual_serialized_color_terminal12 (v : K) [Ore.QGeneric v] [Algebra ℚ K]
    (hv : Transcendental ℚ v) (n k3 : ℕ) (h3 : k3≤n) :
    actualCoupled174 v (n+1) k3 0 =
      (∑ k2 ∈ Finset.range (n+1),
        dotProduct (originalFirstRow44 v (v^n) ((v^k2)^2) ((v^k3)^2))
          (serializedSource44 v n k2 k3)) +
      PhysicalSecondCreatedRational811.rationalFaceCoefficient v (v^n) ((v^k3)^2)*
        dotProduct (PhysicalSecondCreated811.serializedTerminalRow16 v n)
          ((TerminalFirstRecovery811.recoveryMatrix16x12 v (v^n)).mulVec
            (actualTerminalFamily12 v n k3)) := by
  rw [actual_color_terminal12 v hv n k3 h3]
  simp_rw [original_first_contraction]

/-- At the actual Jones parameter only the real finite-box bound remains. -/
theorem actual_formal_color_terminal12 (n k3 : ℕ) (h3 : k3≤n) :
    actualCoupled174 TerminalFirstFormalSource811.v (n+1) k3 0 =
      (∑ k2 ∈ Finset.range (n+1),
        dotProduct (originalFirstRow44 TerminalFirstFormalSource811.v
          (TerminalFirstFormalSource811.v^n) ((TerminalFirstFormalSource811.v^k2)^2)
          ((TerminalFirstFormalSource811.v^k3)^2))
          (serializedSource44 TerminalFirstFormalSource811.v n k2 k3)) +
      PhysicalSecondCreatedRational811.rationalFaceCoefficient TerminalFirstFormalSource811.v
        (TerminalFirstFormalSource811.v^n) ((TerminalFirstFormalSource811.v^k3)^2)*
        dotProduct (PhysicalSecondCreated811.serializedTerminalRow16 TerminalFirstFormalSource811.v n)
          ((TerminalFirstRecovery811.recoveryMatrix16x12 TerminalFirstFormalSource811.v
            (TerminalFirstFormalSource811.v^n)).mulVec
              (actualTerminalFamily12 TerminalFirstFormalSource811.v n k3)) := by
  letI := TerminalFirstFormalSource811.parameter_generic
  exact actual_serialized_color_terminal12 TerminalFirstFormalSource811.v
    TerminalFirstFormalSource811.parameter_transcendental n k3 h3

#print axioms original_first_contraction
#print axioms actual_serialized_color_terminal12
#print axioms actual_formal_color_terminal12
#print axioms actual_physical_sum
#print axioms actual_old_color_row
#print axioms actual_color_split
#print axioms actual_color_terminal12
end
end JonesRec.Holonomic.PhysicalCoupledColorDecomposition811

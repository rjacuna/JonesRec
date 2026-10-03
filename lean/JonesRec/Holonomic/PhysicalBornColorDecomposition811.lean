import JonesRec.Holonomic.PhysicalCoupledColorDecomposition811
import JonesRec.Holonomic.BornPhysicalLiteral811
import JonesRec.Holonomic.BornDiagonalCompact811
import JonesRec.Holonomic.BornDiagonalLiteral811

/-! Actual outer new-color face, with its endpoint weight retained.
The old born box uses the original bornC11 row; its genuine new diagonal
uses the independently derived physical diagonal row. The literal variant
uses the independently checked original signed D11 contraction. No vanishing
or color law is assumed. -/
namespace JonesRec.Holonomic.PhysicalBornColorDecomposition811
open ThirdEndpointSource811 ThirdEndpointRational811 ThirdCoupledSource811
open PhysicalCoupledColorDecomposition811
open scoped Matrix BigOperators
noncomputable section
variable {K : Type*} [Field K]

theorem actual_endpoint_physical (v : K) [Ore.QGeneric v] (n k : ℕ) (hk : k≤n) :
    serializedSource44 v n k n 0 =
      tailFraction v (v^n) ((v^k)^2) 0*born3Source v n k 0 := by
  change source44 v n k n (0,0)=_
  rw [actual_source_component v n k hk,original_tail_at]

theorem actual_born_physical_sum (v : K) [Ore.QGeneric v] (n : ℕ) :
    actualCoupled174 v n n 0 =
      ∑ k ∈ Finset.range (n+1),
        tailFraction v (v^n) ((v^k)^2) 0*born3Source v n k 0 := by
  rw [actual_physical_sum]
  apply Finset.sum_congr rfl
  intro k hk
  exact actual_endpoint_physical v n k (Nat.le_of_lt_succ (Finset.mem_range.mp hk))

def oldBornRow (v : K) (n k : ℕ) : Fin 11 → K :=
  tailFraction v (v^(n+1)) ((v^k)^2) 0 •
    BornPhysicalLiteral811.originalRow v (v^n) ((v^k)^2)

def diagonalRow (v : K) (n : ℕ) : Fin 11 → K :=
  tailFraction v (v^(n+1)) ((v^(n+1))^2) 0 •
    BornDiagonalPhysical811.diagonalRow v n

/-- Complete actual new outer face, including its original endpoint weight
and true new diagonal cell, at every natural color including zero. -/
theorem actual_next_born (v : K) [Ore.QGeneric v] (n : ℕ) :
    actualCoupled174 v (n+1) (n+1) 0 =
      (∑ k ∈ Finset.range (n+1), dotProduct (oldBornRow v n k) (born3Source v n k)) +
      dotProduct (diagonalRow v n) (born3Source v n n) := by
  rw [actual_born_physical_sum,Finset.sum_range_succ]
  congr 1
  · apply Finset.sum_congr rfl
    intro k hk
    rw [BornPhysicalLiteral811.actual_source_row v n k
      (Nat.le_of_lt_succ (Finset.mem_range.mp hk))]
    unfold oldBornRow
    rw [smul_dotProduct]
    rfl
  · rw [BornDiagonalPhysical811.actual_diagonal_row]
    unfold diagonalRow
    rw [smul_dotProduct]
    rfl

/-- The actual formal parameter requires no supplied algebraic premise. -/
theorem actual_formal_next_born (n : ℕ) :
    actualCoupled174 TerminalFirstFormalSource811.v (n+1) (n+1) 0 =
      (∑ k ∈ Finset.range (n+1),
        dotProduct (oldBornRow TerminalFirstFormalSource811.v n k)
          (born3Source TerminalFirstFormalSource811.v n k)) +
      dotProduct (diagonalRow TerminalFirstFormalSource811.v n)
        (born3Source TerminalFirstFormalSource811.v n n) := by
  letI := TerminalFirstFormalSource811.parameter_generic
  exact actual_next_born TerminalFirstFormalSource811.v n

/-- Original signed D11 row with the actual next-color endpoint weight. -/
def originalDiagonalRow (v : K) (n : ℕ) : Fin 11 → K :=
  tailFraction v (v^(n+1)) ((v^(n+1))^2) 0 •
    BornDiagonalLiteral811.originalRow v (v^n)

theorem original_diagonal_readout (v : K) [Ore.QGeneric v] [Algebra ℚ K]
    (hv : Transcendental ℚ v) (n : ℕ) :
    dotProduct (diagonalRow v n) (born3Source v n n) =
      dotProduct (originalDiagonalRow v n) (born3Source v n n) := by
  unfold diagonalRow originalDiagonalRow
  rw [smul_dotProduct,smul_dotProduct,
    ← BornDiagonalPhysical811.actual_diagonal_row v n,
    ← BornDiagonalLiteral811.actual_source_row v hv n]

/-- All original bornC11 and signed D11 rows act on the actual outer face.
No supplied coefficient, source law, zero or Ann premise remains. -/
theorem actual_next_born_original (v : K) [Ore.QGeneric v] [Algebra ℚ K]
    (hv : Transcendental ℚ v) (n : ℕ) :
    actualCoupled174 v (n+1) (n+1) 0 =
      (∑ k ∈ Finset.range (n+1), dotProduct (oldBornRow v n k) (born3Source v n k)) +
      dotProduct (originalDiagonalRow v n) (born3Source v n n) := by
  rw [actual_next_born,original_diagonal_readout v hv n]

theorem actual_formal_next_born_original (n : ℕ) :
    actualCoupled174 TerminalFirstFormalSource811.v (n+1) (n+1) 0 =
      (∑ k ∈ Finset.range (n+1),
        dotProduct (oldBornRow TerminalFirstFormalSource811.v n k)
          (born3Source TerminalFirstFormalSource811.v n k)) +
      dotProduct (originalDiagonalRow TerminalFirstFormalSource811.v n)
        (born3Source TerminalFirstFormalSource811.v n n) := by
  letI := TerminalFirstFormalSource811.parameter_generic
  exact actual_next_born_original TerminalFirstFormalSource811.v
    TerminalFirstFormalSource811.parameter_transcendental n

#print axioms original_diagonal_readout
#print axioms actual_next_born_original
#print axioms actual_formal_next_born_original
#print axioms actual_endpoint_physical
#print axioms actual_born_physical_sum
#print axioms actual_next_born
#print axioms actual_formal_next_born
end
end JonesRec.Holonomic.PhysicalBornColorDecomposition811

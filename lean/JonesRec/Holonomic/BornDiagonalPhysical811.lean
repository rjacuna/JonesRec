import JonesRec.Holonomic.PhysicalSecondCreated811
import JonesRec.Holonomic.BornUpperConstraints811

/-! The genuine diagonal born physical source. Its new first-index prefix
is independently derived from actual channels. Transfer to the old born
upper coordinates uses an actual source readout, not a supplied D11 law. -/
namespace JonesRec.Holonomic.BornDiagonalPhysical811
open QSeries QSeries.RacahNewton ThirdEndpointSource811 ThirdEndpointTail811
open PhysicalSecondCreatedPrefix811 BornUpperConstraints811
open BirthStratumPrimitive811
open scoped Matrix BigOperators
noncomputable section
variable {K : Type*} [Field K]

theorem actual_diagonal_unscaled (v : K) (n : ℕ) :
    born3Source v (n+1) (n+1) 0 =
      born3Outside v (n+1) (n+1)*qfac v (2*n+2)*
        (∑ k ∈ Finset.range (n+2),prefixSummand v n k) := by
  rw [BornPhysicalColor811.physical_readout]
  simp_rw [PhysicalSecondCreated811.negative_created_middle]
  rw [Finset.mul_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  unfold prefixSummand
  ring

theorem actual_diagonal_first (v : K) [Ore.QGeneric v] (n : ℕ) :
    born3Source v (n+1) (n+1) 0 =
      qn v (2*(n : ℤ)+2)*born3Outside v (n+1) (n+1)*
        dotProduct (prefixRow v n) (TerminalFirstState811.firstSource8 v n) := by
  have hf : qfac v (2*n+1) ≠ 0 :=
    qfac_ne_zero (quantum_generic v (2*n+1)) _ le_rfl
  have hstep : qfac v (2*n+2)=qfac v (2*n+1)*qn v (2*(n : ℤ)+2) := by
    convert qfac_succ v (2*n+1) using 1 <;> congr 1 <;> omega
  apply mul_left_cancel₀ hf
  rw [actual_diagonal_unscaled,hstep,← actual_complete_prefix]
  ring

theorem actual_upper_prefix (v : K) [Ore.QGeneric v] (n : ℕ) :
    weightedTail v n n 1*dotProduct (prefixRow v n) (upperSource8 v n) =
      TerminalFirstState811.outside v n n 1*
        dotProduct (prefixRow v n) (TerminalFirstState811.firstSource8 v n) := by
  unfold dotProduct
  rw [Finset.mul_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  linear_combination (prefixRow v n i)*actual_upper_coordinate v n i

theorem actual_diagonal_cleared (v : K) [Ore.QGeneric v] (n : ℕ) :
    TerminalFirstState811.outside v n n 1*born3Source v (n+1) (n+1) 0 =
      (qn v (2*(n : ℤ)+2)*born3Outside v (n+1) (n+1)*weightedTail v n n 1)*
        dotProduct (prefixRow v n) (upperSource8 v n) := by
  rw [actual_diagonal_first]
  linear_combination
    -(qn v (2*(n : ℤ)+2)*born3Outside v (n+1) (n+1))*actual_upper_prefix v n

theorem actual_old_outside (v : K) [Ore.QGeneric v] (n : ℕ) :
    TerminalFirstState811.outside v n n 1 = born3Outside v n n*weightedTail v n n 1 := by
  rw [PhysicalSecondCreated811.actual_terminal_outside]
  change PhysicalSecondCreated811.terminalBase v n n*TwistedChannel.term false v n (n+1) = _
  unfold PhysicalSecondCreated811.terminalBase
  rw [middle_source_top v n n le_rfl,middle_top_removed,leaf_top_removed false v n]
  unfold born3Outside weightedTail tailRatios
  simp only [Matrix.cons_val_one,Matrix.cons_val_zero]
  linear_combination
    (TwistedSource811.scale v n*NewtonSource811.edgeWeight v n n*middleRatio v n n*
      TwistedChannel.term true v n (n+1)*TwistedChannel.term false v 0 (n+1))*
      edge_factorial_born v n

theorem outside_ne (v : K) [Ore.QGeneric v] (n : ℕ) :
    TerminalFirstState811.outside v n n 1 ≠ 0 := by
  rw [actual_old_outside]
  exact mul_ne_zero (BornPhysicalColor811.outside_ne v n n le_rfl) (endpoint_tail_ne v n)

def diagonalCoefficient (v : K) (n : ℕ) : K :=
  (qn v (2*(n : ℤ)+2)*born3Outside v (n+1) (n+1)*weightedTail v n n 1)/
    TerminalFirstState811.outside v n n 1

theorem diagonal_coefficient_ratio (v : K) [Ore.QGeneric v] (n : ℕ) :
    diagonalCoefficient v n =
      qn v (2*(n : ℤ)+2)*born3Outside v (n+1) (n+1)/born3Outside v n n := by
  unfold diagonalCoefficient
  rw [actual_old_outside]
  field_simp [endpoint_tail_ne v n,BornPhysicalColor811.outside_ne v n n le_rfl]

theorem actual_diagonal_upper (v : K) [Ore.QGeneric v] (n : ℕ) :
    born3Source v (n+1) (n+1) 0 =
      diagonalCoefficient v n*dotProduct (prefixRow v n) (upperSource8 v n) := by
  apply mul_left_cancel₀ (outside_ne v n)
  rw [actual_diagonal_cleared]
  unfold diagonalCoefficient
  field_simp [outside_ne v n]

def diagonalRow (v : K) (n : ℕ) : Fin 11 → K :=
  ∑ a : Fin 8, (diagonalCoefficient v n*prefixRow v n a) •
    Pi.single (SecondSourceTerminalSource811.keptIncident a) 1

theorem diagonal_row_readout (v : K) (n : ℕ) :
    dotProduct (diagonalRow v n) (born3Source v n n) =
      diagonalCoefficient v n*dotProduct (prefixRow v n) (upperSource8 v n) := by
  classical
  rw [diagonalRow,sum_dotProduct]
  simp only [smul_dotProduct,single_dotProduct,one_mul,smul_eq_mul]
  simp only [dotProduct,Finset.mul_sum,upperSource8,mul_assoc]

theorem actual_diagonal_row (v : K) [Ore.QGeneric v] (n : ℕ) :
    born3Source v (n+1) (n+1) 0 = dotProduct (diagonalRow v n) (born3Source v n n) := by
  rw [diagonal_row_readout]
  exact actual_diagonal_upper v n

/-- Actual old upper-born geometry, needed when comparing a full stored
eleven-coordinate row with a selected eight-coordinate readout. -/
theorem actual_upper_recovery (v : K) [Ore.QGeneric v] (n : ℕ) (i : Fin 11) :
    born3Source v n n i =
      ∑ a : Fin 8, SecondSourceTerminalSource811.terminalIncidentMatrix v (v^n) i a*
        upperSource8 v n a := by
  apply mul_left_cancel₀ (endpoint_tail_ne v n)
  calc
    weightedTail v n n 1*born3Source v n n i = source44 v n n n (i,1) :=
      (actual_source_component v n n le_rfl (i,1)).symm
    _ = ∑ a : Fin 8, SecondSourceTerminalSource811.terminalIncidentMatrix v (v^n) i a*
        source44 v n n n (SecondSourceTerminalSource811.keptIncident a,1) :=
      SecondSourceTerminalSource811.incident_source v n n i 1
    _ = weightedTail v n n 1*
        ∑ a : Fin 8, SecondSourceTerminalSource811.terminalIncidentMatrix v (v^n) i a*
          upperSource8 v n a := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro a _
      rw [actual_source_component v n n le_rfl]
      unfold upperSource8
      ring

theorem actual_upper_contraction (v : K) [Ore.QGeneric v] (n : ℕ) (d : Fin 11 → K) :
    dotProduct d (born3Source v n n) =
      dotProduct (fun a : Fin 8 => ∑ i : Fin 11,
        d i*SecondSourceTerminalSource811.terminalIncidentMatrix v (v^n) i a)
        (upperSource8 v n) := by
  simp only [dotProduct,actual_upper_recovery,Finset.mul_sum,Finset.sum_mul,mul_assoc]
  rw [Finset.sum_comm]

#print axioms actual_diagonal_unscaled
#print axioms actual_diagonal_first
#print axioms actual_upper_prefix
#print axioms actual_diagonal_cleared
#print axioms outside_ne
#print axioms actual_diagonal_upper
#print axioms diagonal_row_readout
#print axioms actual_diagonal_row
#print axioms actual_old_outside
#print axioms diagonal_coefficient_ratio
#print axioms actual_upper_recovery
#print axioms actual_upper_contraction
end
end JonesRec.Holonomic.BornDiagonalPhysical811

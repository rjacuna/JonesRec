import JonesRec.Holonomic.PhysicalThirdCreatedSavedRow811
import JonesRec.Holonomic.PhysicalCoupledColorDecomposition811

namespace JonesRec.Holonomic.PhysicalNextColorAssembly811
open PhysicalThirdCreatedSavedRow811 PhysicalCoupledColorDecomposition811
open ThirdEndpointSource811 ThirdCoupledSource811 ThirdSourceReadout811
open scoped BigOperators
noncomputable section
variable {K : Type*} [Field K] [Algebra ℚ K]

/-- Actual old-third-index contribution: original first row plus the genuine
created second face, expressed in the proved terminal12 source. -/
def oldSlice (v : K) (n k3 : ℕ) : K :=
  (∑ k2 ∈ Finset.range (n+1),
    dotProduct (originalFirstRow44 v (v^n) ((v^k2)^2) ((v^k3)^2))
      (serializedSource44 v n k2 k3)) +
  PhysicalSecondCreatedRational811.rationalFaceCoefficient v (v^n) ((v^k3)^2)*
    dotProduct (PhysicalSecondCreated811.serializedTerminalRow16 v n)
      ((TerminalFirstRecovery811.recoveryMatrix16x12 v (v^n)).mulVec
        (actualTerminalFamily12 v n k3))

theorem actual_next_channel_source (v : K) [Ore.QGeneric v]
    (hv : Transcendental ℚ v) (n : ℕ) :
    ChannelNetwork811.channelSource v (n+1) =
      (∑ k3 ∈ Finset.range (n+1), oldSlice v n k3) +
      ((∑ k ∈ Finset.range (n+1), dotProduct (savedRow v (v^n) (v^(2*k)))
        (born3Source v n k)) +
        dotProduct (savedDiagonalRow v (v^n)) (born3Source v n n)) := by
  rw [channel_source_readout, Finset.sum_range_succ]
  have he : actualCoupled174 v (n+1) (n+1) 0 =
      ∑ k2 ∈ Finset.range (n+2), ∑ k1 ∈ Finset.range (n+2),
        TwistedSource811.scale v (n+1)*ChannelNetwork811.term v (n+1) k1 k2 (n+1) := by
    rw [actual_physical_sum]
    simp_rw [PhysicalSecondCreated811.physical_source_readout]
  rw [he, actual_saved_complete_face v hv n]
  congr 1
  apply Finset.sum_congr rfl
  intro k hk
  exact actual_serialized_color_terminal12 v hv n k
    (by have h := Finset.mem_range.mp hk; omega)

#print axioms actual_next_channel_source
end
end JonesRec.Holonomic.PhysicalNextColorAssembly811

import JonesRec.Holonomic.PhysicalSecondCreated811

/-! The actual newly created third face, with both other index boxes complete.
This uses the next-color source, not an old-color endpoint substitution. -/
namespace JonesRec.Holonomic.PhysicalThirdCreated811
open ThirdEndpointSource811 ThirdEndpointTail811
open scoped BigOperators
noncomputable section
variable {K : Type*} [Field K]

theorem actual_created_first_box (v : K) [Ore.QGeneric v]
    (n k2 : ℕ) (h2 : k2 ≤ n+1) :
    (∑ k1 ∈ Finset.range (n+2),
      TwistedSource811.scale v (n+1)*ChannelNetwork811.term v (n+1) k1 k2 (n+1)) =
    weightedTail v (n+1) k2 0 * born3Source v (n+1) k2 0 := by
  have hp := PhysicalSecondCreated811.physical_source_readout v (n+1) k2 (n+1)
  have he := actual_source_component v (n+1) k2 h2 (0,0)
  change serializedSource44 v (n+1) k2 (n+1) 0 = _ at hp
  change serializedSource44 v (n+1) k2 (n+1) 0 = _ at he
  exact hp.symm.trans he

/-- The true created third face includes the new second-index corner. -/
theorem actual_created_face (v : K) [Ore.QGeneric v] (n : ℕ) :
    (∑ k2 ∈ Finset.range (n+2), ∑ k1 ∈ Finset.range (n+2),
      TwistedSource811.scale v (n+1)*ChannelNetwork811.term v (n+1) k1 k2 (n+1)) =
    ∑ k2 ∈ Finset.range (n+2),
      weightedTail v (n+1) k2 0 * born3Source v (n+1) k2 0 := by
  apply Finset.sum_congr rfl
  intro k2 hk2
  exact actual_created_first_box v n k2 (by have h := Finset.mem_range.mp hk2; omega)

#print axioms actual_created_first_box
#print axioms actual_created_face
end
end JonesRec.Holonomic.PhysicalThirdCreated811

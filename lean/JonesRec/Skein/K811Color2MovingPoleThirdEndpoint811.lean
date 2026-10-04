import JonesRec.Skein.K811Color2MovingPoleSourceRow811

namespace JonesRec.Skein.K811Color2MovingPoleThirdEndpoint811
open Holonomic Holonomic.ThirdEndpointSource811 K811Color2MovingPoleSourceRow811
open scoped BigOperators
noncomputable section
variable {K : Type*} [Field K]

/-- The actual moving-pole row contracted onto the third endpoint source. -/
def endpointRow11 (v : K) (n k2 : ℕ) (j : Fin 11) : K :=
  ∑ t : Fin 4, sourceRow44 v n k2 n (j,t)*Holonomic.ThirdEndpointTail811.weightedTail v n k2 t

theorem actual_endpoint_contraction (v : K) [Ore.QGeneric v]
    (n k2 : ℕ) (h2 : k2 ≤ n) :
    dotProduct (sourceRow44 v n k2 n) (source44 v n k2 n) =
      dotProduct (endpointRow11 v n k2) (born3Source v n k2) := by
  simp only [dotProduct, Fintype.sum_prod_type, endpointRow11]
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro t _
  rw [actual_source_component v n k2 h2 (j,t)]
  ring

/-- The physical first-index sum at the last old third index has its actual
born3 readout. The lower source is retained explicitly. -/
theorem actual_physical_endpoint (v : K) [Ore.QGeneric v]
    (n k2 : ℕ) (h2 : k2 ≤ n) :
    (∑ k ∈ Finset.range (n+2),
      (TwistedSource811.scale v (n+1)*ChannelNetwork811.term v (n+1) k k2 n) /
        ((v^k)^2-1/(v^6*(v^n)^2))) =
    dotProduct (endpointRow11 v n k2) (born3Source v n k2) +
      dotProduct (lowerRow8 v n k2 n) (lowerSource8 v n k2 n) := by
  rw [actual_complete_first_readout v n k2 n h2 (Nat.le_refl n),
    actual_endpoint_contraction v n k2 h2]

#print axioms actual_endpoint_contraction
#print axioms actual_physical_endpoint
end
end JonesRec.Skein.K811Color2MovingPoleThirdEndpoint811

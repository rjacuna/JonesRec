import JonesRec.Holonomic.ThirdCoupledSource811

/-! The physical coordinate of the actual selected source, before any
transport or reduction, sums to the braid-defined Jones sequence.  Every
summation box is the actual color box; this needs no genericity premise. -/
namespace JonesRec.Holonomic.ThirdSourceReadout811
open ThirdEndpointSource811 ThirdSourceMoments811 ThirdCoupledSource811
open scoped BigOperators
noncomputable section
variable {K : Type*} [Field K]
set_option maxHeartbeats 2000000

theorem moment_coordinates_zero : momentCoordinates 0 = (0,0) := by rfl

theorem literal_shape_zero (v N X : K) : literalShape v N X 0 = 1 := by
  simp only [literalShape,literalNumerator,literalDenominator,Matrix.cons_val_zero,div_one]

theorem physical_coordinate_zero :
    Boundary13State811.coordinate (originalIncident 0) 0 = fun _ => 0 := by
  funext j
  fin_cases j <;> rfl

theorem original_shape_zero (v N X : K) : originalShape v N X 0 = 1 := by rfl

theorem serialized_physical (v : K) (n k2 k3 : ℕ) :
    serializedSource44 v n k2 k3 0 =
      TwistedSource811.scale v n *
        ∑ k1 ∈ Finset.range (n+1), ChannelNetwork811.term v n k1 k2 k3 := by
  change source44Volume v n k2 k3 0 0 = _
  unfold source44Volume
  simp only [original_shape_zero,
    one_mul,physical_coordinate_zero,WeightedChannelState811.readout,Finset.mul_sum]

theorem quotient_physical (v : K) (n k3 : ℕ) :
    actualQuotient130 v n k3 0 =
      TwistedSource811.scale v n *
        ∑ k2 ∈ Finset.range (n+1), ∑ k1 ∈ Finset.range (n+1),
          ChannelNetwork811.term v n k1 k2 k3 := by
  rw [actual_quotient_component,moment_coordinates_zero]
  simp only [Prod.fst,Prod.snd,literal_shape_zero,one_mul,serialized_physical,Finset.mul_sum]

theorem coupled_physical (v : K) (n k3 : ℕ) :
    actualCoupled174 v n k3 0 = actualQuotient130 v n k3 0 := by
  exact Fin.append_left _ _ (0 : Fin 130)

theorem channel_source_readout (v : K) (n : ℕ) :
    ChannelNetwork811.channelSource v n =
      ∑ k3 ∈ Finset.range (n+1), actualCoupled174 v n k3 0 := by
  simp only [coupled_physical,quotient_physical,← Finset.mul_sum]
  change TwistedSource811.scale v n *
    (∑ k1 ∈ Finset.range (n+1), ∑ k2 ∈ Finset.range (n+1),
      ∑ k3 ∈ Finset.range (n+1), ChannelNetwork811.term v n k1 k2 k3) = _
  congr 1
  calc
    (∑ k1 ∈ Finset.range (n+1), ∑ k2 ∈ Finset.range (n+1),
      ∑ k3 ∈ Finset.range (n+1), ChannelNetwork811.term v n k1 k2 k3) =
      ∑ k2 ∈ Finset.range (n+1), ∑ k1 ∈ Finset.range (n+1),
        ∑ k3 ∈ Finset.range (n+1), ChannelNetwork811.term v n k1 k2 k3 := Finset.sum_comm
    _ = ∑ k2 ∈ Finset.range (n+1), ∑ k3 ∈ Finset.range (n+1),
        ∑ k1 ∈ Finset.range (n+1), ChannelNetwork811.term v n k1 k2 k3 := by
      apply Finset.sum_congr rfl
      intro k2 _
      exact Finset.sum_comm
    _ = ∑ k3 ∈ Finset.range (n+1), ∑ k2 ∈ Finset.range (n+1),
        ∑ k1 ∈ Finset.range (n+1), ChannelNetwork811.term v n k1 k2 k3 := Finset.sum_comm

theorem jones_source_readout (n : ℕ) :
    PlatSymbolic.jones Ore.Check.PlatSources.p811 n =
      ∑ k3 ∈ Finset.range (n+1), actualCoupled174 (RatFunc.X^2) n k3 0 := by
  rw [ChannelNetwork811.jones_channel_source,channel_source_readout]

#print axioms moment_coordinates_zero
#print axioms literal_shape_zero
#print axioms physical_coordinate_zero
#print axioms original_shape_zero
#print axioms serialized_physical
#print axioms quotient_physical
#print axioms coupled_physical
#print axioms channel_source_readout
#print axioms jones_source_readout
end
end JonesRec.Holonomic.ThirdSourceReadout811

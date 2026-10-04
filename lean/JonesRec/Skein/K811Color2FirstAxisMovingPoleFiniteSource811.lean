import JonesRec.Skein.K811Color2FirstAxisMovingPoleFace811
import JonesRec.Skein.K811Color2FirstAxisNormalizedEndpoint811

/-! Endpoint-safe finite source identities for the original moving-pole flux.
The first-axis scalar pole is handled by a proved correction mask, and the
actual lower source is retained. These are required W2 inputs, not W2 itself. -/
namespace JonesRec.Skein.K811Color2FirstAxisMovingPoleFiniteSource811
open Holonomic K811Color2FirstAxisMovingPoleFace811
open K811Color2FirstAxisOriginalVector811 K811Color2FirstAxisMovingPoleLower811
open Holonomic.Boundary13State811 (tailBits)
open scoped Matrix BigOperators
noncomputable section
variable {K : Type*} [Field K]
set_option maxHeartbeats 2000000

private theorem index_denominator_ne (v : K) [Ore.QGeneric v]
    (n k : ℕ) (hk : k < n) : ChannelFluxFace811.indexDenominator v n k ≠ 0 := by
  have hq (m : ℤ) (hm : 0 < m) : QSeries.qn v m ≠ 0 := by
    have h := QSeries.RacahNewton.quantum_generic v m.toNat m.toNat (by omega) le_rfl
    simpa only [Int.toNat_of_nonneg (by omega : 0 ≤ m)] using h
  exact mul_ne_zero (mul_ne_zero (pow_ne_zero 2 (hq _ (by omega)))
    (hq _ (by omega))) (hq _ (by omega))

/-- The regularized original flux law holds at every index in the old box,
including the genuine scalar transport pole k1=n. -/
theorem actual_cleared_flux_point (v : K) [Ore.QGeneric v]
    (n k1 k2 k3 : ℕ) (h1 : k1 ≤ n) (a b : Fin 2) :
    originalFluxState v n (k1+1) k2 k3 a b - originalFluxState v n k1 k2 k3 a b =
      dotProduct (differenceRow v n k1 k2 k3 a b)
        (WeightedChannelState811.state v n k1 k2 k3) := by
  by_cases hi : k1 < n
  · have hw : ChannelFluxFace811.indexDenominator v n k1 *
        WeightedChannelState811.scalar v n (k1+1) k2 k3 +
        WeightedChannelState811.scalar v n k1 k2 k3 = 0 := by
      rw [WeightedChannelState811.scalar_k1 v n k1 k2 k3 hi]
      change ChannelFluxFace811.indexDenominator v n k1 *
        ((-1 / ChannelFluxFace811.indexDenominator v n k1) *
          WeightedChannelState811.scalar v n k1 k2 k3) +
          WeightedChannelState811.scalar v n k1 k2 k3 = 0
      field_simp [index_denominator_ne v n k1 hi]
      ring
    have h := ChannelFluxFace811.cleared_row_defect
      (ChannelTensorState.tensorMatrix (ChannelState811.matricesK1 v n k1 k2 k3))
      (ChannelState811.tensor v n k1 k2 k3) (ChannelState811.tensor v n (k1+1) k2 k3)
      (originalRow v n k1 k2 a b) (originalRow v n (k1+1) k2 a b)
      (dividedRow v n k1 k2 a b) (ChannelFluxFace811.indexDenominator v n k1)
      (WeightedChannelState811.scalar v n k1 k2 k3)
      (WeightedChannelState811.scalar v n (k1+1) k2 k3)
      (ChannelState811.tensor_k1 v n k1 k2 k3) (actual_shifted_factor v n k1 k2 a b)
    rw [hw,zero_mul,add_zero] at h
    change dotProduct (originalRow v n (k1+1) k2 a b)
        (WeightedChannelState811.state v n (k1+1) k2 k3) -
      dotProduct (originalRow v n k1 k2 a b)
        (WeightedChannelState811.state v n k1 k2 k3) = _ at h
    rw [original_row_dot,original_row_dot] at h
    exact h
  · have he : k1 = n := by omega
    subst k1
    exact actual_endpoint_balance v n k2 k3 a b

/-- Sum over the complete old first-index box. The only surviving boundary
is the actual lower source; the upper correction has been proved zero. -/
theorem actual_cleared_flux_finite (v : K) [Ore.QGeneric v]
    (n k2 k3 : ℕ) (h2 : k2 ≤ n) (a b : Fin 2) :
    (∑ k ∈ Finset.range (n+1),
      dotProduct (differenceRow v n k k2 k3 a b)
        (WeightedChannelState811.state v n k k2 k3)) =
      -(∑ r : Fin 2, lowerCoefficient v (v^n) (v^k2) r *
        RankFourPrimitiveBinding811.solverReduced v n k2 k3 (r,(a,b))) := by
  have hs : (∑ k ∈ Finset.range (n+1),
      dotProduct (differenceRow v n k k2 k3 a b)
        (WeightedChannelState811.state v n k k2 k3)) =
      ∑ k ∈ Finset.range (n+1),
        (originalFluxState v n (k+1) k2 k3 a b - originalFluxState v n k k2 k3 a b) := by
    apply Finset.sum_congr rfl
    intro k hk
    exact (actual_cleared_flux_point v n k k2 k3
      (by have h := Finset.mem_range.mp hk; omega) a b).symm
  rw [hs,Finset.sum_range_sub (fun k => originalFluxState v n k k2 k3 a b),
    actual_original_upper_state_zero,zero_sub,actual_original_lower_state v n k2 k3 h2]

/-- The accepted incoming finite sum with both original boundary fluxes
bound to actual source data. It retains the old upper cleared row explicitly. -/
theorem actual_strict_readout_with_bound_sources (v : K) [Ore.QGeneric v]
    (n k2 k3 : ℕ) (h2 : k2 ≤ n) (h3 : k3 ≤ n) :
    (∑ k ∈ Finset.range n,
      (TwistedSource811.scale v (n+1) * ChannelNetwork811.term v (n+1) k k2 k3) /
        ((v^k)^2-1/(v^6*(v^n)^2))) =
    FirstAxisColorOne811.remainingColor v (v^n) ((v^k2)^2) ((v^k3)^2) *
      ∑ t : Fin 4,
        (-dotProduct (differenceRow v n n k2 k3 (tailBits t).1 (tailBits t).2)
            (WeightedChannelState811.state v n n k2 k3) -
          (∑ r : Fin 2, lowerCoefficient v (v^n) (v^k2) r *
            RankFourPrimitiveBinding811.solverReduced v n k2 k3 (r,tailBits t)) +
          ∑ i : Fin 13,
            K811Color2FirstAxisMovingPoleProducts811.savedCoefficient v (v^n) ((v^k2)^2) i *
              (∑ k ∈ Finset.range n, Boundary13State811.state v n k k2 k3 (i,t))) := by
  rw [actual_strict_readout_with_lower_source v n k2 k3 h2 h3]
  simp_rw [actual_old_upper_readout]

#print axioms actual_cleared_flux_point
#print axioms actual_cleared_flux_finite
#print axioms actual_strict_readout_with_bound_sources
end
end JonesRec.Skein.K811Color2FirstAxisMovingPoleFiniteSource811

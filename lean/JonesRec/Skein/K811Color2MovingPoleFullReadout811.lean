import JonesRec.Skein.K811Color2MovingPoleEndpointState811
import JonesRec.Skein.K811Color2MovingPoleIncomingEndpoint811

/-! Complete first-axis reduction of the physical moving-pole contribution.
All old-box indices, thirteen retained moments and the genuine lower source
are included. Other contributions and axes of the whole W2 remain separate. -/
namespace JonesRec.Skein.K811Color2MovingPoleFullReadout811
open K811Color2MovingPoleEndpointState811 K811Color2MovingPoleIncomingEndpoint811
open K811Color2FirstAxisMovingPoleStateBalance811
open K811Color2FirstAxisMovingPoleReadout811
open K811Color2FirstAxisMovingPoleProducts811 K811Color2FirstAxisMovingPoleLower811
open Holonomic.Boundary13State811 (tailBits)
open scoped BigOperators
noncomputable section
variable {K : Type*} [Field K]

/-- Actual incoming first-color moving-pole contribution, reduced on the
complete old first-index box. No supplied relation, transition or Ann premise. -/
theorem actual_full_moving_pole_readout (v : K) [Ore.QGeneric v]
    (n k2 k3 : ℕ) (h2 : k2≤n) (h3 : k3≤n) :
    (∑ k ∈ Finset.range (n+1),
      (Holonomic.TwistedSource811.scale v (n+1) *
        Holonomic.ChannelNetwork811.term v (n+1) k k2 k3) /
        ((v^k)^2-1/(v^6*(v^n)^2))) =
    Holonomic.FirstAxisColorOne811.remainingColor v (v^n) ((v^k2)^2) ((v^k3)^2) *
      ∑ t : Fin 4,
        (-(∑ r : Fin 2, lowerCoefficient v (v^n) (v^k2) r *
            Holonomic.RankFourPrimitiveBinding811.solverReduced v n k2 k3 (r,tailBits t)) +
          ∑ i : Fin 13, savedCoefficient v (v^n) ((v^k2)^2) i *
            (∑ k ∈ Finset.range (n+1),
              Holonomic.Boundary13State811.state v n k k2 k3 (i,t))) := by
  have hsplit (k : ℕ) :
      (∑ d : Fin 4 → Fin 2,
        K811Color2FirstAxisLiteral811.literal0 v (v^n) ((v^k)^2) ((v^k2)^2) *
          Holonomic.WeightedChannelState811.state v n k k2 k3 d) =
      ∑ t : Fin 4,
        K811Color2FirstAxisLiteral811.literal0 v (v^n) ((v^k)^2) ((v^k2)^2) *
          (∑ c : Fin 4, firstState v n k k2 k3 t c) := by
    rw [← Finset.mul_sum,actual_sum_first_states,Finset.mul_sum]
  rw [actual_old_box_incoming v n k2 k3 h2 h3]
  congr 1
  simp_rw [hsplit]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro t _
  exact actual_finite_balance v n k2 k3 h2 t

#print axioms actual_full_moving_pole_readout
end
end JonesRec.Skein.K811Color2MovingPoleFullReadout811

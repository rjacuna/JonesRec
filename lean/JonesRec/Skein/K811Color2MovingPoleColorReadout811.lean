import JonesRec.Skein.K811Color2FirstAxisLiteral811
import JonesRec.Skein.K811Color2FirstAxisMovingPoleActual811
import JonesRec.Holonomic.ChannelColorTarget811

namespace JonesRec.Skein.K811Color2MovingPoleColorReadout811
open K811Color2FirstAxisLiteral811 K811Color2FirstAxisMovingPoleActual811
open Holonomic.FirstAxisColorOne811 Holonomic.ChannelColorTarget811
open scoped BigOperators
noncomputable section
variable {K : Type*} [Field K]

/-- The pinned incoming moving-pole scalar is an actual first-color readout
contribution, with the complete sixteen-state old box and outside factor.
It is not yet its first-axis finite reduction or the complete color2 readout. -/
theorem actual_first_color_moving_pole (v : K) [Ore.QGeneric v]
    (n k1 k2 k3 : ℕ) (h1 : k1<n) (h2 : k2≤n) (h3 : k3≤n) :
    (Holonomic.TwistedSource811.scale v (n+1)*
      Holonomic.ChannelNetwork811.term v (n+1) k1 k2 k3) /
        ((v^k1)^2-1/(v^6*(v^n)^2)) =
    remainingColor v (v^n) ((v^k2)^2) ((v^k3)^2) *
      ∑ c : Coordinate, literal0 v (v^n) ((v^k1)^2) ((v^k2)^2) *
        Holonomic.WeightedChannelState811.state v n k1 k2 k3 c := by
  have hd := regular_at v n k1 k2 h1 h2
  have hc (c : Coordinate) : colorRow v (v^n) (v^k1) (v^k2) (v^k3) 1 c =
      remainingColor v (v^n) ((v^k2)^2) ((v^k3)^2) *
        Holonomic.ChannelState811Rational.colorEdge v (v^n) ((v^k1)^2) := by
    rw [actual_color_row_reduction v n k1 k2 k3 c]
    rw [← edge_profile v (v^n) ((v^k1)^2) hd.v_ne hd.N_ne hd.retained]
  rw [shifted_term v n k1 k2 k3 1 (Nat.le_of_lt h1) h2 h3]
  simp only [dotProduct,hc]
  rw [← Finset.mul_sum, ← Finset.mul_sum, literal0_alias _ _ _ _ hd]
  ring

#print axioms actual_first_color_moving_pole
end
end JonesRec.Skein.K811Color2MovingPoleColorReadout811

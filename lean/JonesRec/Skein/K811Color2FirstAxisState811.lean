import JonesRec.Skein.K811Color2FirstAxisMovingPoleActual811
import JonesRec.Holonomic.FirstAxisSourceRow811

namespace JonesRec.Skein.K811Color2FirstAxisState811
open K811Color2FirstAxisMovingPole811 K811Color2FirstAxisMovingPoleActual811
open Holonomic.ChannelState811Rational Holonomic.FirstAxisSourceRow811
noncomputable section
variable {K : Type*} [Field K]
set_option maxHeartbeats 2000000

/-- A genuine actual weighted-state telescope seed. The three higher first-pair
coordinates remain explicit; they are not silently set to zero by scalar
projection. This is the moving-pole coefficient needed by contracted color2. -/
theorem actual_moving_pole_state (v : K) [Ore.QGeneric v]
    (n k1 k2 k3 : ℕ) (h1 : k1<n) (h2 : k2≤n) (a b : Fin 2) :
    (colorEdge v (v^n) ((v^k1)^2) / ((v^k1)^2-1/(v^6*(v^n)^2))) *
      Holonomic.WeightedChannelState811.state v n k1 k2 k3 (coord 0 0 a b) =
    (flux v (v^n) (v^2*(v^k1)^2) ((v^k2)^2) *
        Holonomic.WeightedChannelState811.state v n (k1+1) k2 k3 (coord 0 0 a b) -
      flux v (v^n) ((v^k1)^2) ((v^k2)^2) *
        Holonomic.WeightedChannelState811.state v n k1 k2 k3 (coord 0 0 a b)) +
    (constant v (v^n) ((v^k2)^2) +
      pole_coefficient v (v^n) ((v^k2)^2) / ((v^k1)^2-1/(v^4*(v^n)^2))) *
        Holonomic.WeightedChannelState811.state v n k1 k2 k3 (coord 0 0 a b) -
    flux v (v^n) (v^2*(v^k1)^2) ((v^k2)^2) *
      (coefficient v (v^n) (v^k1) (v^k2) 0 1 *
          Holonomic.WeightedChannelState811.state v n k1 k2 k3 (coord 0 1 a b) +
        coefficient v (v^n) (v^k1) (v^k2) 1 0 *
          Holonomic.WeightedChannelState811.state v n k1 k2 k3 (coord 1 0 a b) +
        coefficient v (v^n) (v^k1) (v^k2) 1 1 *
          Holonomic.WeightedChannelState811.state v n k1 k2 k3 (coord 1 1 a b)) := by
  have hf := scalar_flux_lift v n k1 k2 k3 h1 a b
    (flux v (v^n) ((v^k1)^2) ((v^k2)^2))
    (flux v (v^n) (v^2*(v^k1)^2) ((v^k2)^2))
  rw [coefficient_zero v n k1 k2 k3 h1] at hf
  rw [actual_scalar_telescope v n k1 k2 h1 h2, hf]
  ring

#print axioms actual_moving_pole_state
end
end JonesRec.Skein.K811Color2FirstAxisState811

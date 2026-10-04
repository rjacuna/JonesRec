import JonesRec.Skein.K811Color2FirstAxisMovingPole811
import JonesRec.QSeries.RacahNewtonGeneric

namespace JonesRec.Skein.K811Color2FirstAxisMovingPoleActual811
open K811Color2FirstAxisMovingPole811 Holonomic.ChannelState811Rational
open QSeries.RacahNewton (power_minus_ne power_difference_ne)
noncomputable section
variable {K : Type*} [Field K]

/-- The original moving-pole telescope is regular only in the old strict first
box. The second index may lie on its old endpoint. -/
theorem regular_at (v : K) [Ore.QGeneric v] (n k1 k2 : ℕ)
    (h1 : k1 < n) (h2 : k2 ≤ n) :
    Regular v (v^n) ((v^k1)^2) ((v^k2)^2) := by
  refine ⟨Ore.QGeneric.ne_zero, pow_ne_zero _ Ore.QGeneric.ne_zero, ?_, ?_, ?_, ?_⟩
  · rw [← pow_mul, ← pow_mul, ← pow_add, ← pow_add]
    exact power_minus_ne v _ (by omega)
  · rw [← pow_mul, ← pow_mul, ← pow_add, ← pow_add]
    exact power_minus_ne v _ (by omega)
  · rw [← pow_mul, ← pow_mul]
    exact power_difference_ne v _ _ (by omega)
  · rw [← pow_mul, ← pow_mul, ← pow_add]
    exact power_difference_ne v _ _ (by omega)

theorem actual_scalar_telescope (v : K) [Ore.QGeneric v] (n k1 k2 : ℕ)
    (h1 : k1 < n) (h2 : k2 ≤ n) :
    colorEdge v (v^n) ((v^k1)^2) / ((v^k1)^2-1/(v^6*(v^n)^2)) =
      rho1 v (v^n) ((v^k1)^2) ((v^k2)^2) *
        flux v (v^n) (v^2*(v^k1)^2) ((v^k2)^2) -
        flux v (v^n) ((v^k1)^2) ((v^k2)^2) +
        constant v (v^n) ((v^k2)^2) +
        pole_coefficient v (v^n) ((v^k2)^2) / ((v^k1)^2-1/(v^4*(v^n)^2)) :=
  scalar_telescope _ _ _ _ (regular_at v n k1 k2 h1 h2)

/-- Literal flux factor, with no removed lower-boundary contribution. -/
theorem flux_upper_factor (v N X Y : K) :
    flux v N X Y = (X-v^2*N^2) *
      (v^6*N^2*(1-v^8*N^4)/((Y-v^4*N^2)*(1-v^4*N^2*X))) := by
  unfold flux
  simp only [div_eq_mul_inv]
  ring

/-- The actual upper flux is zero without making the singular old endpoint
X=N² an admissible interior point. -/
theorem actual_upper_flux_zero (v : K) (n k2 : ℕ) :
    flux v (v^n) ((v^(n+1))^2) ((v^k2)^2) = 0 := by
  have he : (v^(n+1))^2-v^2*(v^n)^2 = 0 := by
    rw [show v^(n+1)=v*v^n from pow_succ' v n]
    ring
  rw [flux_upper_factor, he, zero_mul]

#print axioms regular_at
#print axioms actual_scalar_telescope
#print axioms flux_upper_factor
#print axioms actual_upper_flux_zero
end
end JonesRec.Skein.K811Color2FirstAxisMovingPoleActual811

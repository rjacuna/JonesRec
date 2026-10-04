import JonesRec.Skein.K811Color2FirstAxisFactorDomain811

namespace JonesRec.Skein.K811Color2FirstAxisFactorAway811
open K811Color2FirstAxisFactorDomain811
open K811Color2FirstAxisMovingPole811
open QSeries.RacahNewton (power_minus_ne power_plus_ne)
noncomputable section
variable {K : Type*} [Field K]

private theorem regular_at_ne (v : K) [Ore.QGeneric v] (n k1 k2 : ℕ)
    (h1 : k1≠n) (h2 : k2≤n) : Regular v (v^n) ((v^k1)^2) ((v^k2)^2) := by
  refine ⟨Ore.QGeneric.ne_zero,pow_ne_zero _ Ore.QGeneric.ne_zero,?_,?_,?_,?_⟩
  · rw [← pow_mul,← pow_mul,← pow_add,← pow_add]
    exact power_minus_ne v _ (by omega)
  · rw [← pow_mul,← pow_mul,← pow_add,← pow_add]
    exact power_minus_ne v _ (by omega)
  · rw [← pow_mul,← pow_mul]
    exact QSeries.RacahNewton.power_difference_ne v _ _ (by omega)
  · rw [← pow_mul,← pow_mul,← pow_add]
    exact QSeries.RacahNewton.power_difference_ne v _ _ (by omega)

theorem actual_factor_nonzero_away (v : K) [Ore.QGeneric v] (n k1 k2 : ℕ)
    (h1 : k1≠n) (h2 : k2≤n) (r : Fin 10) :
    factorValue v (v^n) ((v^k1)^2) ((v^k2)^2) r≠0 := by
  have h := regular_at_ne v n k1 k2 h1 h2
  fin_cases r
  · exact h.retained
  · exact h.moving
  · exact sub_ne_zero.mpr (sub_ne_zero.mp h.remaining).symm
  · exact h.interior
  · change v^2*(v^k1)^2-1≠0
    rw [← pow_mul,← pow_add]
    exact power_minus_ne v _ (by omega)
  · change v^3*(v^n)^2-1≠0
    rw [← pow_mul,← pow_add]
    exact power_minus_ne v _ (by omega)
  · change v^3*(v^n)^2+1≠0
    rw [← pow_mul,← pow_add]
    exact power_plus_ne v _ (by omega)
  · change v^4*(v^n)^2+1≠0
    rw [← pow_mul,← pow_add]
    exact power_plus_ne v _ (by omega)
  · exact h.N_ne
  · exact h.v_ne

#print axioms actual_factor_nonzero_away
end
end JonesRec.Skein.K811Color2FirstAxisFactorAway811

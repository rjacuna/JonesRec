import JonesRec.Skein.K811Color2FirstAxisMovingPoleActual811

namespace JonesRec.Skein.K811Color2FirstAxisFactorDomain811
open K811Color2FirstAxisMovingPoleActual811
open QSeries.RacahNewton (power_minus_ne power_plus_ne)
noncomputable section
variable {K : Type*} [Field K]

def factorValue (v N X Y : K) : Fin 10 → K :=
  ![v^4*N^2*X-1,v^6*N^2*X-1,Y-v^4*N^2,X-N^2,
    v^2*X-1,v^3*N^2-1,v^3*N^2+1,v^4*N^2+1,N,v]

theorem actual_factor_nonzero (v : K) [Ore.QGeneric v] (n k1 k2 : ℕ)
    (h1 : k1<n) (h2 : k2≤n) (r : Fin 10) :
    factorValue v (v^n) ((v^k1)^2) ((v^k2)^2) r≠0 := by
  have h := regular_at v n k1 k2 h1 h2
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

#print axioms actual_factor_nonzero
end
end JonesRec.Skein.K811Color2FirstAxisFactorDomain811

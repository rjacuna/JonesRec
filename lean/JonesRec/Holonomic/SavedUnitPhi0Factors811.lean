import JonesRec.Holonomic.ThirdSourceGuard811
import Mathlib.Tactic.FinCases
namespace JonesRec.Holonomic.SavedUnitPhi0Factors811
noncomputable section
variable {K : Type*} [Field K] [Algebra ℚ K]
/-- The eleven distinct factors extracted from the original phi0 coefficient
and unit/residue denominators. Factorization identities are checked separately. -/
def factor (v N Z : K) : Fin 11 → K :=
  ![N,v,-N^2+Z,v^2*Z-1,v*N-1,v*N+1,v^3*N^2-1,v^3*N^2+1,
    2*Z-1,v^2*N-1,v^2*N+1]
omit [Algebra ℚ K] in
theorem factor_ne (v N Z : K) (h : ThirdSourceGuard811.TransportRegular v N Z)
    (i : Fin 11) : factor v N Z i ≠ 0 := by
  fin_cases i
  · simpa [factor] using h.N_ne
  · simpa [factor] using h.v_ne
  · simpa [factor,sub_eq_add_neg,add_comm] using h.endpoint
  · simpa [factor] using h.self
  · simpa [factor] using h.colorMinus
  · simpa [factor] using h.colorPlus
  · simpa [factor] using h.oddMinus
  · simpa [factor] using h.oddPlus
  · simpa [factor] using h.frame
  · simpa [factor] using h.color2Minus
  · simpa [factor] using h.color2Plus
theorem actual_factor_ne (v : K) (hv : Transcendental ℚ v) (n k : ℕ)
    (hk : k<n) (i : Fin 11) : factor v (v^n) ((v^k)^2) i ≠ 0 := by
  apply factor_ne
  simpa only [pow_mul,Nat.mul_comm] using ThirdSourceGuard811.transport_regular_at v hv n k hk
#print axioms factor_ne
#print axioms actual_factor_ne
end
end JonesRec.Holonomic.SavedUnitPhi0Factors811

import JonesRec.Holonomic.PhysicalThirdCreatedLiteralProducts811
import JonesRec.Holonomic.ThirdSourceGuard811
namespace JonesRec.Holonomic.PhysicalThirdCreatedLiteralGuards811
open PhysicalThirdCreatedLiteralProducts811
variable {K : Type*} [Field K] [Algebra ℚ K]
theorem factor3 (v N Y : K) : denominator3 v N Y = N^6*v^9*(v^4*N^2-1)*(v^4*N^2*Y-1) := by
  unfold denominator3
  ring

theorem factor100 (v N Y : K) : denominator100 v N Y = (1+v^4*N^2)*(v^4*N^2*Y-1)*(v^10*N^4-1)^2 := by
  unfold denominator100
  ring

theorem factor102 (v N Y : K) : denominator102 v N Y = N^12*v^22*(v^4*N^2-1)^2*(Y-v^4*N^2) := by
  unfold denominator102
  ring

theorem factor103 (v N Y : K) : denominator103 v N Y = N^6*v^13*(v^4*N^2-1)^2*(v^6*N^4-1)^2*(Y-v^4*N^2) := by
  unfold denominator103
  ring

theorem factor105 (v N Y : K) : denominator105 v N Y = (v^4*N^2-1)*(v^6*N^4-1)^2*(v^4*N^2*Y-1) := by
  unfold denominator105
  ring

theorem actual_denominators (v : K) (hv : Transcendental ℚ v)
    (n k : ℕ) (hk : k ≤ n) :
    denominator3 v (v^n) (v^(2*k)) ≠ 0 ∧
    denominator100 v (v^n) (v^(2*k)) ≠ 0 ∧
    denominator102 v (v^n) (v^(2*k)) ≠ 0 ∧
    denominator103 v (v^n) (v^(2*k)) ≠ 0 ∧
    denominator105 v (v^n) (v^(2*k)) ≠ 0 := by
  have hp := ThirdSourceGuard811.projection_regular_at v hv n k
  have h4 : v^4*(v^n)^2-1 ≠ 0 := by
    simpa [sub_eq_add_neg] using ThirdSourceGuard811.monomial_add_ne v hv 4 2 0 (by decide) (-1) n k
  have h6 : v^6*(v^n)^4-1 ≠ 0 := by
    simpa [sub_eq_add_neg] using ThirdSourceGuard811.monomial_add_ne v hv 6 4 0 (by decide) (-1) n k
  have h10 : v^10*(v^n)^4-1 ≠ 0 := by
    simpa [sub_eq_add_neg] using ThirdSourceGuard811.monomial_add_ne v hv 10 4 0 (by decide) (-1) n k
  have hplus : 1+v^4*(v^n)^2 ≠ 0 := by
    simpa [add_comm] using ThirdSourceGuard811.monomial_add_ne v hv 4 2 0 (by decide) 1 n k
  have hmix : v^4*(v^n)^2*v^(2*k)-1 ≠ 0 := by
    simpa [pow_mul, Nat.mul_comm, sub_eq_add_neg] using
      ThirdSourceGuard811.monomial_add_ne v hv 4 2 2 (by decide) (-1) n k
  have hmove : v^(2*k)-v^4*(v^n)^2 ≠ 0 := by
    have he := (ThirdSourceGuard811.transport_regular_at v hv (n+2) k (by omega)).endpoint
    convert he using 1 <;> rw [pow_add] <;> ring
  rw [factor3, factor100, factor102, factor103, factor105]
  simp [hp.N_ne, hp.v_ne, h4, h6, h10, hplus, hmix, hmove]

#print axioms actual_denominators
end JonesRec.Holonomic.PhysicalThirdCreatedLiteralGuards811

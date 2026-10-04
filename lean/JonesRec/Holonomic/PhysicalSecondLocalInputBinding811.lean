import JonesRec.Holonomic.PhysicalSecondLocal00Data811
import JonesRec.Holonomic.PhysicalCoupledColorDecomposition811
import JonesRec.Holonomic.ThirdSourceGuard811

namespace JonesRec.Holonomic.PhysicalSecondLocalInputBinding811
open PhysicalSecondLocal00Data811
variable {K : Type*} [Field K]

theorem compact_zero (v N Y Z : K) (hv : v≠0) (hn : N≠0)
    (ht : v^4*N^2-1≠0) (hy : v^4*N^2*Y-1≠0) (hz : v^4*N^2*Z-1≠0) :
    p2 v N Y Z / p3 v N Y Z =
      FirstAxisColorOne811.remainingColor v N Y Z * FirstAxisColorOne811.c0 v N := by
  have hd : p3 v N Y Z = v^6*N^6*(v^4*N^2-1)*(v^4*N^2*Y-1)*(v^4*N^2*Z-1) := by
    unfold p3
    ring
  rw [hd]
  unfold p2 FirstAxisColorOne811.remainingColor FirstAxisColorOne811.c0 ChannelState811Rational.colorEdge
  simp only [zpow_neg,zpow_ofNat]
  field_simp [hv,hn,ht,hy,hz]
  ring

theorem actual_input_zero [Algebra ℚ K] (v : K) [Ore.QGeneric v]
    (hv : Transcendental ℚ v) (n k2 k3 : ℕ) :
    p2 v (v^n) ((v^k2)^2) ((v^k3)^2) / p3 v (v^n) ((v^k2)^2) ((v^k3)^2) =
      PhysicalCoupledColorDecomposition811.originalFirstRow44 v (v^n) ((v^k2)^2) ((v^k3)^2) 0 := by
  have hn : v^n ≠ 0 := pow_ne_zero _ Ore.QGeneric.ne_zero
  have ht : v^4*(v^n)^2-1≠0 := by
    simpa [sub_eq_add_neg] using ThirdSourceGuard811.monomial_add_ne v hv 4 2 0 (by decide) (-1) n k2
  have hc : v^6*(v^n)^4-1≠0 := by
    simpa [sub_eq_add_neg] using ThirdSourceGuard811.monomial_add_ne v hv 6 4 0 (by decide) (-1) n k2
  have hy : v^4*(v^n)^2*(v^k2)^2-1≠0 := by
    simpa [sub_eq_add_neg] using ThirdSourceGuard811.monomial_add_ne v hv 4 2 2 (by decide) (-1) n k2
  have hz : v^4*(v^n)^2*(v^k3)^2-1≠0 := by
    simpa [sub_eq_add_neg] using ThirdSourceGuard811.monomial_add_ne v hv 4 2 2 (by decide) (-1) n k3
  change _ = PhysicalFirstLiteral811.original0 v (v^n) ((v^k2)^2) ((v^k3)^2)
  rw [PhysicalFirstLiteral811.original0_eq _ _ _ _ Ore.QGeneric.ne_zero hn ht hc hy hz]
  exact compact_zero _ _ _ _ Ore.QGeneric.ne_zero hn ht hy hz

#print axioms compact_zero
#print axioms actual_input_zero
end JonesRec.Holonomic.PhysicalSecondLocalInputBinding811

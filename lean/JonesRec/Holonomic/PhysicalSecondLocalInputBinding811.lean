import JonesRec.Holonomic.PhysicalSecondLocal00Data811
import JonesRec.Holonomic.PhysicalSecondLocal00Assembly811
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

/-- The two original class00 shape leaves are entries of the actual retained
moment matrix at rows0 and10, column0. -/
theorem moment_entries (v N Y Z : K) :
    p1 v N Y Z / p1 v N Y Z = ThirdSourceMoments811.selectedMatrix130 v N Y 0 0 ∧
    p11 v N Y Z / p12 v N Y Z = ThirdSourceMoments811.selectedMatrix130 v N Y 10 0 := by
  constructor
  · change (1 : K)/1 = 1/1
    rfl
  · change v^4*N^2 / (-1+v^4*N^2*Y) = v^4*N^2 / (v^4*N^2*Y-1)
    congr 1 <;> ring

/-- Class00's checked arithmetic now has the actual incoming row and actual
selected moment entries on both sides. The quotient coefficients retain
their literal original fractions. -/
theorem actual_zero_moment_balance [Algebra ℚ K] (v : K) [Ore.QGeneric v]
    (hv : Transcendental ℚ v) (n k2 k3 : ℕ) :
    PhysicalCoupledColorDecomposition811.originalFirstRow44 v (v^n) ((v^k2)^2) ((v^k3)^2) 0 =
    (p5 v (v^n) ((v^k2)^2) ((v^k3)^2) / p6 v (v^n) ((v^k2)^2) ((v^k3)^2)) *
      ThirdSourceMoments811.selectedMatrix130 v (v^n) ((v^k2)^2) 0 0 +
    (p8 v (v^n) ((v^k2)^2) ((v^k3)^2) / p9 v (v^n) ((v^k2)^2) ((v^k3)^2)) *
      ThirdSourceMoments811.selectedMatrix130 v (v^n) ((v^k2)^2) 10 0 := by
  rw [← actual_input_zero v hv n k2 k3,
    PhysicalSecondLocal00Assembly811.literal_coefficient_at]
  rw [(moment_entries v (v^n) ((v^k2)^2) ((v^k3)^2)).1,
    (moment_entries v (v^n) ((v^k2)^2) ((v^k3)^2)).2]

#print axioms moment_entries
#print axioms actual_zero_moment_balance
#print axioms compact_zero
#print axioms actual_input_zero
end JonesRec.Holonomic.PhysicalSecondLocalInputBinding811

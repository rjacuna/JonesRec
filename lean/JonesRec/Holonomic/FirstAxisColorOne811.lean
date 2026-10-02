import JonesRec.Holonomic.Component2ProfileSource811

/-! The actual first color column requires no first-axis flux: its only pole
already belongs to the retained basis. The two local partial fractions explain
the scalar constant v^-8 N^-4 in the original component-two source profile.
No finite-sum boundary or higher-color quotient correspondence is asserted. -/
namespace JonesRec.Holonomic.FirstAxisColorOne811
open ChannelState811Rational Component2ProfileSource811
noncomputable section
variable {K : Type*} [Field K]
def pole (v N : K) := (v^4*N^2)⁻¹
def c0 (v N : K) := -(v^4*N^2)⁻¹
def c1 (v N : K) := (v^2*N^2-pole v N)/(v^4*N^2)
def flux (_v _N _X : K) : K := 0

theorem edge_profile (v N X : K) (hv : v ≠ 0) (hN : N ≠ 0)
    (hp : v^4*N^2*X-1 ≠ 0) :
    colorEdge v N X = c0 v N+c1 v N/(X-pole v N) := by
  have ha : v^4*N^2 ≠ 0 := mul_ne_zero (pow_ne_zero _ hv) (pow_ne_zero _ hN)
  have hx : X-(v^4*N^2)⁻¹ ≠ 0 := by
    intro hz
    have he := sub_eq_zero.mp hz
    apply hp
    rw [he, mul_inv_cancel₀ ha, sub_self]
  unfold colorEdge c0 c1 pole
  field_simp [ha,hx,hp]
  ring

/-- The first-axis reduction has zero flux at this color, not a suppressed
correction. Its identity is evaluated only on the regular retained-pole chart. -/
theorem first_axis_reduction (v N X1 X2 : K) (hv : v ≠ 0) (hN : N ≠ 0)
    (hp : v^4*N^2*X1-1 ≠ 0) :
    colorEdge v N X1 =
      (rho1 v N X1 X2*flux v N (v^2*X1)-flux v N X1)+
      c0 v N+c1 v N/(X1-pole v N) := by
  simpa [flux] using edge_profile v N X1 hv hN hp

/-- The second-axis source coordinate zero is c0*f1; its constant is c0². -/
theorem second_axis_coordinate_zero (v N X2 : K) (hv : v ≠ 0) (hN : N ≠ 0)
    (hp : v^4*N^2*X2-1 ≠ 0) :
    c0 v N*colorEdge v N X2 = (c0 v N)^2+
      (c0 v N*c1 v N)/(X2-pole v N) := by
  rw [edge_profile v N X2 hv hN hp]
  ring

theorem scalar_constant0 (v N : K) : (c0 v N)^2 = v^(-8 : ℤ)*N^(-4 : ℤ) := by
  simp only [c0,neg_sq,mul_inv_rev,mul_pow,← inv_pow,← pow_mul,zpow_neg,zpow_ofNat]
  ring

/-- Exact rational form recorded by the original first-axis producer. -/
theorem residue_exported (v N : K) (hv : v ≠ 0) (hN : N ≠ 0) :
    c1 v N = (v^6*N^4-1)/(v^8*N^4) := by
  unfold c1 pole
  field_simp [hv,hN]

/-- The r=1 second-axis remainder's coordinate zero is exactly the profile
fixture: both pole-moving loops are empty at this color. -/
theorem remainder_coordinate_zero (v N X3 : K) :
    (c0 v N)^2*colorEdge v N X3 =
      Recon.Component2SourceProfilePilot.original (v^2) (N^2) X3 := by
  rw [scalar_constant0,original_eq_edge]

private theorem regular_at (v : K) [Ore.QGeneric v] (n k : ℕ) :
    v^4*(v^n)^2*(v^k)^2-1 ≠ 0 := by
  apply sub_ne_zero.mpr
  rw [← pow_mul, ← pow_mul, ← pow_add, ← pow_add]
  exact Ore.QGeneric.pow_ne_one _ (by omega)

def remainingColor (v N X2 X3 : K) :=
  v^(-2 : ℤ)*N^(-4 : ℤ)*(v^2*N^2-1)/(v^4*N^2-1)*
    colorEdge v N X2*colorEdge v N X3

/-- Exact row reduction of the actual color-one source, before any projection
or summation. All sixteen coordinates are retained. -/
theorem actual_color_row_reduction (v : K) [Ore.QGeneric v] (n k1 k2 k3 : ℕ)
    (c : ChannelColorTarget811.Coordinate) :
    ChannelColorTarget811.colorRow v (v^n) (v^k1) (v^k2) (v^k3) 1 c =
      remainingColor v (v^n) ((v^k2)^2) ((v^k3)^2)*
        (c0 v (v^n)+c1 v (v^n)/((v^k1)^2-pole v (v^n))) := by
  rw [colorRow_one]
  have he := edge_profile v (v^n) ((v^k1)^2) Ore.QGeneric.ne_zero
    (pow_ne_zero _ Ore.QGeneric.ne_zero) (regular_at v n k1)
  unfold rhoN remainingColor
  rw [he]
  ring

theorem actual_source_reduction (v : K) [Ore.QGeneric v] (n k1 k2 k3 : ℕ)
    (h1 : k1 ≤ n) (h2 : k2 ≤ n) (h3 : k3 ≤ n) :
    TwistedSource811.scale v (n+1)*ChannelNetwork811.term v (n+1) k1 k2 k3 =
      (remainingColor v (v^n) ((v^k2)^2) ((v^k3)^2)*
        (c0 v (v^n)+c1 v (v^n)/((v^k1)^2-pole v (v^n))))*
      ∑ c, WeightedChannelState811.state v n k1 k2 k3 c := by
  rw [ChannelColorTarget811.shifted_term v n k1 k2 k3 1 h1 h2 h3]
  simp only [dotProduct,actual_color_row_reduction]
  exact (Finset.mul_sum _ _ _).symm

/-- Zero flux remains zero at either endpoint; this does not erase color-born support. -/
theorem flux_boundary (v N x y : K) : flux v N y-flux v N x = 0 := by simp [flux]
end
end JonesRec.Holonomic.FirstAxisColorOne811

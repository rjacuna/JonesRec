import JonesRec.Skein.K811Color2MovingPoleColorReadout811

/-! The physical incoming moving-pole term is regular on the complete old box.
Its two denominators do not include the first-axis transport factor X-N².
This binds the endpoint independently of the singular flux transport. -/
namespace JonesRec.Skein.K811Color2MovingPoleIncomingEndpoint811
open K811Color2FirstAxisLiteral811
open Holonomic.FirstAxisColorOne811 Holonomic.ChannelColorTarget811
open scoped BigOperators
noncomputable section
variable {K : Type*} [Field K]

theorem literal0_alias_regular (v N X Y : K) (hv : v ≠ 0) (hN : N ≠ 0)
    (h4 : v^4*N^2*X-1 ≠ 0) (h6 : v^6*N^2*X-1 ≠ 0) :
    literal0 v N X Y =
      Holonomic.ChannelState811Rational.colorEdge v N X / (X-1/(v^6*N^2)) := by
  have ha : v^6*N^2 ≠ 0 := mul_ne_zero (pow_ne_zero _ hv) (pow_ne_zero _ hN)
  have hx : X-1/(v^6*N^2) ≠ 0 := by
    intro hz
    apply h6
    rw [sub_eq_zero.mp hz, one_div, mul_inv_cancel₀ ha, sub_self]
  have hd : denominator0 v N X Y = (v^4*N^2*X-1)*(v^6*N^2*X-1) := by
    unfold denominator0
    ring
  unfold literal0
  rw [hd]
  unfold numerator0 Holonomic.ChannelState811Rational.colorEdge
  field_simp [hv,hN,h4,h6,hx]
  ring

private theorem retained_regular (v : K) [Ore.QGeneric v] (n k : ℕ) :
    v^4*(v^n)^2*(v^k)^2-1 ≠ 0 := by
  rw [← pow_mul, ← pow_mul, ← pow_add, ← pow_add]
  exact QSeries.RacahNewton.power_minus_ne v _ (by omega)

private theorem moving_regular (v : K) [Ore.QGeneric v] (n k : ℕ) :
    v^6*(v^n)^2*(v^k)^2-1 ≠ 0 := by
  rw [← pow_mul, ← pow_mul, ← pow_add, ← pow_add]
  exact QSeries.RacahNewton.power_minus_ne v _ (by omega)

/-- All sixteen actual states, including the old endpoint k1=n. -/
theorem actual_first_color_moving_pole_le (v : K) [Ore.QGeneric v]
    (n k1 k2 k3 : ℕ) (h1 : k1≤n) (h2 : k2≤n) (h3 : k3≤n) :
    (Holonomic.TwistedSource811.scale v (n+1)*
      Holonomic.ChannelNetwork811.term v (n+1) k1 k2 k3) /
        ((v^k1)^2-1/(v^6*(v^n)^2)) =
    remainingColor v (v^n) ((v^k2)^2) ((v^k3)^2) *
      ∑ c : Coordinate, literal0 v (v^n) ((v^k1)^2) ((v^k2)^2) *
        Holonomic.WeightedChannelState811.state v n k1 k2 k3 c := by
  have hv : v ≠ 0 := Ore.QGeneric.ne_zero
  have hN : v^n ≠ 0 := pow_ne_zero _ hv
  have hc (c : Coordinate) : colorRow v (v^n) (v^k1) (v^k2) (v^k3) 1 c =
      remainingColor v (v^n) ((v^k2)^2) ((v^k3)^2) *
        Holonomic.ChannelState811Rational.colorEdge v (v^n) ((v^k1)^2) := by
    rw [actual_color_row_reduction v n k1 k2 k3 c]
    rw [← edge_profile v (v^n) ((v^k1)^2) hv hN (retained_regular v n k1)]
  rw [shifted_term v n k1 k2 k3 1 h1 h2 h3]
  simp only [dotProduct,hc]
  rw [← Finset.mul_sum, ← Finset.mul_sum,
    literal0_alias_regular _ _ _ _ hv hN (retained_regular v n k1) (moving_regular v n k1)]
  ring

/-- The physical incoming contribution over the complete old first-index box. -/
theorem actual_old_box_incoming (v : K) [Ore.QGeneric v]
    (n k2 k3 : ℕ) (h2 : k2≤n) (h3 : k3≤n) :
    (∑ k ∈ Finset.range (n+1),
      (Holonomic.TwistedSource811.scale v (n+1)*
        Holonomic.ChannelNetwork811.term v (n+1) k k2 k3) /
          ((v^k)^2-1/(v^6*(v^n)^2))) =
    remainingColor v (v^n) ((v^k2)^2) ((v^k3)^2) *
      ∑ k ∈ Finset.range (n+1), ∑ c : Coordinate,
        literal0 v (v^n) ((v^k)^2) ((v^k2)^2) *
          Holonomic.WeightedChannelState811.state v n k k2 k3 c := by
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k hk
  exact actual_first_color_moving_pole_le v n k k2 k3
    (by have h := Finset.mem_range.mp hk; omega) h2 h3

#print axioms literal0_alias_regular
#print axioms actual_first_color_moving_pole_le
#print axioms actual_old_box_incoming
end
end JonesRec.Skein.K811Color2MovingPoleIncomingEndpoint811

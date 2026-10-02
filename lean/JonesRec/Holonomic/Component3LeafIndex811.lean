import JonesRec.Holonomic.Component3LeafColor811

/-! Source meaning of the component-three leaf multiplier and cross term.
The relative chart is obtained by factoring the negative leaf's source diagonal.
This does not identify the solver's corrected quotient M0 with an actual state. -/
namespace JonesRec.Holonomic.Component3LeafIndex811
open QSeries
noncomputable section
variable {K : Type*} [Field K]
def diagonal (v N X : K) := v^2*(X-v^2*N^2)*(X-(v^4*N^2)⁻¹)
def cross (v N X : K) := -v^8*N^4*X*(X-v^2*N^2)/(v^6*N^4-1)
def scalar (v V : K) := -v/(V^2*(v^2-1)^2)
def relative (v N V : K) : Matrix (Fin 2) (Fin 2) K :=
  ChannelState811.upper 1 (cross v N (V^2)) (diagonal v N (V^2))

theorem formal_factorization (v N V : K) (hv : v ≠ 0) (hN : N ≠ 0)
    (hV : V ≠ 0) (hd : v^2-1 ≠ 0) :
    ChannelLocalRational811.leafKExpanded false v N V = scalar v V • relative v N V := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [ChannelLocalRational811.leafKExpanded,relative,ChannelState811.upper,
      scalar,cross,diagonal] <;> field_simp [hv,hN,hV,hd] <;> ring

theorem actual_factorization (v : K) [Ore.QGeneric v] (n k : ℕ) :
    ChannelState811.leafK false v n k =
      scalar v (v^k) • relative v (v^n) (v^k) := by
  rw [ChannelLocalRational811.leafK_at]
  have hv : v ≠ 0 := Ore.QGeneric.ne_zero
  apply formal_factorization _ _ _ hv (pow_ne_zero _ hv) (pow_ne_zero _ hv)
  · exact sub_ne_zero.mpr (Ore.QGeneric.pow_ne_one 2 (by omega))


/-- The removed source diagonal is nonzero on every nonnegative lattice point. -/
theorem scalar_ne_zero (v : K) [Ore.QGeneric v] (k : ℕ) : scalar v (v^k) ≠ 0 := by
  have hv : v ≠ 0 := Ore.QGeneric.ne_zero
  exact div_ne_zero (neg_ne_zero.mpr hv) (mul_ne_zero
    (pow_ne_zero _ (pow_ne_zero _ hv))
    (pow_ne_zero _ (sub_ne_zero.mpr (Ore.QGeneric.pow_ne_one 2 (by omega)))))

/-- The solver's relative diagonal/cross coefficients are genuine ratios of
actual local matrix entries; the scalar denominator was proved nonzero above. -/
theorem actual_relative_entries (v : K) [Ore.QGeneric v] (n k : ℕ) :
    ChannelState811.leafK false v n k 1 1 / ChannelState811.leafK false v n k 0 0 =
      diagonal v (v^n) ((v^k)^2) ∧
    ChannelState811.leafK false v n k 0 1 / ChannelState811.leafK false v n k 0 0 =
      cross v (v^n) ((v^k)^2) := by
  rw [actual_factorization]
  simp [relative,ChannelState811.upper,scalar_ne_zero v k]

/-- Actual two-coordinate index transport, including the cross entry and its
common scalar. This law is global in k; no pole cancellation at k=n is used. -/
theorem actual_state_transport (v : K) [Ore.QGeneric v] (n k : ℕ) :
    ChannelState811.vec (TwistedChannel.state false v n (k+1)) =
      (scalar v (v^k) • relative v (v^n) (v^k)).mulVec
        (ChannelState811.vec (TwistedChannel.state false v n k)) := by
  rw [← actual_factorization v n k, TwistedChannel.state_k]
  ext i
  fin_cases i <;> simp [ChannelState811.vec,ChannelState811.leafK,
    ChannelState811.upper,Matrix.mulVec]

/-- The top multiplier vanishes on the actual upper incident-index layer.
Its cross multiplier vanishes there as well; no denominator at X=N² occurs. -/
theorem upper_multipliers_zero (v : K) (n : ℕ) :
    diagonal v (v^n) ((v^(n+1))^2) = 0 ∧
      cross v (v^n) ((v^(n+1))^2) = 0 := by
  have he : (v^(n+1))^2 = v^2*(v^n)^2 := by rw [show v^(n+1)=v^n*v from pow_succ v n,mul_pow]; ring
  simp [diagonal,cross,he]
end
end JonesRec.Holonomic.Component3LeafIndex811

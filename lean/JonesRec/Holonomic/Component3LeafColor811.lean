import JonesRec.Holonomic.WeightedChannelRational811
import JonesRec.Holonomic.ChannelPoleRegularity

/-! The exported c11 is the negative last-leaf TOP coordinate after removing
the common scalar color weight. It is not the source/Z diagonal. The symbolic
T formula below covers all offsets, and source transport keeps its domain. -/
namespace JonesRec.Holonomic.Component3LeafColor811
open QSeries
noncomputable section
variable {K : Type*} [Field K]
def step (v N T Y : K) :=
  v^(-14 : ℤ)*T^(-6 : ℤ)*N^(-6 : ℤ)*
    (v^10*T^4*N^4-1)/(v^6*T^4*N^4-1)*
    (1-v^4*T^2*N^2*Y)/(v^4*T^2*N^2-Y)

theorem formal_top_diagonal (v N T V : K) :
    ChannelLocalRational811.leafNExpanded false v (N*T) V 1 1 = step v N T (V^2) := by
  change -(v^10*(N*T)^4-1)*(v^4*(N*T)^2*V^2-1)/
    ((N*T)^6*v^14*(v^4*(N*T)^2-V^2)*(v^6*(N*T)^4-1)) = _
  simp only [step,div_eq_mul_inv,mul_inv_rev,mul_pow,zpow_neg,zpow_ofNat]
  ring

/-- Actual source top coefficient, for every color offset r. -/
theorem actual_top_diagonal (v : K) [Ore.QGeneric v] (n r k : ℕ)
    (hk : k ≤ n+r+1) :
    ChannelState811.leafN false v (n+r) k 1 1 =
      step v (v^n) (v^r) ((v^k)^2) := by
  rw [ChannelLocalRational811.leafN_at false v (n+r) k hk, pow_add]
  exact formal_top_diagonal v (v^n) (v^r) (v^k)

theorem actual_top_shift (v : K) [Ore.QGeneric v] (n r k : ℕ)
    (hk : k ≤ n+r+1) :
    TwistedChannel.term false v k (n+r+1+1) =
      step v (v^n) (v^r) ((v^k)^2)*TwistedChannel.term false v k (n+r+1) := by
  have he := actual_top_diagonal v n r k hk
  change TwistedChannel.upperRatio false v k (n+r+1) = _ at he
  rw [TwistedChannel.top_forward false v (n+r) k hk, he]

/-- The finite product is derived from actual top-summand shifts for every r. -/
theorem actual_top_product (v : K) [Ore.QGeneric v] (n r k : ℕ)
    (hk : k ≤ n+1) :
    TwistedChannel.term false v k (n+r+1) =
      (∏ s ∈ Finset.range r, step v (v^n) (v^s) ((v^k)^2))*
        TwistedChannel.term false v k (n+1) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [show n+(r+1)+1=n+r+1+1 by omega,
      actual_top_shift v n r k (by omega), ih, Finset.prod_range_succ]
    ring

/-- Every explicit inverse in the product step is regular on this lattice domain. -/
theorem denominator_guards (v : K) [Ore.QGeneric v] (n r k : ℕ)
    (hk : k ≤ n+r+1) :
    v ≠ 0 ∧ v^r ≠ 0 ∧ v^n ≠ 0 ∧
      v^6*(v^r)^4*(v^n)^4-1 ≠ 0 ∧
      v^4*(v^r)^2*(v^n)^2-(v^k)^2 ≠ 0 := by
  have hv : v ≠ 0 := Ore.QGeneric.ne_zero
  refine ⟨hv,pow_ne_zero _ hv,pow_ne_zero _ hv,?_,?_⟩
  · have he : v^6*(v^r)^4*(v^n)^4 = v^(6+r*4+n*4) := by
      simp only [pow_add,pow_mul]
    rw [he]
    exact sub_ne_zero.mpr (Ore.QGeneric.pow_ne_one _ (by omega))
  · apply sub_ne_zero.mpr
    intro he
    have hi : v^(4+r*2+n*2) = v^(k*2) := by
      simpa only [pow_add,pow_mul] using he
    have hn := Ore.qpow_injective v hi
    omega

/-- Binary coordinate1=0001: only the last leaf is in its top coordinate. -/
def lastTop : WeightedChannelRational811.Coordinate := ![0,0,0,1]

theorem weighted_diagonal (v N T V1 V2 V3 : K) :
    WeightedChannelRational811.matrixN v (N*T) V1 V2 V3 lastTop lastTop =
      WeightedChannelRational811.colorRatio v (N*T) V1 V2 V3 *step v N T (V3^2) := by
  simp only [WeightedChannelRational811.matrixN,ChannelTensorState.tensorMatrix,
    Fin.prod_univ_succ,lastTop,Matrix.cons_val_zero,Matrix.cons_val_succ,
    Fin.prod_univ_zero]
  rw [formal_top_diagonal]
  simp [ChannelLocalRational811.leafNExpanded,ChannelLocalRational811.nodeNExpanded,
    ChannelState811.upper]
/-- Removing the common weight is justified only when that weight is nonzero. -/
theorem relative_diagonal (v N T V1 V2 V3 : K)
    (hweight : WeightedChannelRational811.colorRatio v (N*T) V1 V2 V3 ≠ 0) :
    WeightedChannelRational811.matrixN v (N*T) V1 V2 V3 lastTop lastTop /
      WeightedChannelRational811.colorRatio v (N*T) V1 V2 V3 = step v N T (V3^2) := by
  rw [weighted_diagonal, mul_div_cancel_left₀ _ hweight]

/-- Actual full-state coefficient with its common scalar weight retained. -/
theorem actual_weighted_diagonal (v : K) [Ore.QGeneric v] (n r k1 k2 k3 : ℕ)
    (h1 : k1 ≤ n+r) (h2 : k2 ≤ n+r) (h3 : k3 ≤ n+r) :
    WeightedChannelState811.matrixN v (n+r) k1 k2 k3 lastTop lastTop =
      WeightedChannelRational811.colorRatio v ((v^n)*(v^r)) (v^k1) (v^k2) (v^k3)*
        step v (v^n) (v^r) ((v^k3)^2) := by
  rw [WeightedChannelRational811.matrixN_at v (n+r) k1 k2 k3 h1 h2 h3, pow_add]
  exact weighted_diagonal v (v^n) (v^r) (v^k1) (v^k2) (v^k3)

end
end JonesRec.Holonomic.Component3LeafColor811

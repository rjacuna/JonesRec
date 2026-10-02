import JonesRec.Recon.Component2SourceProfilePilot
import JonesRec.Holonomic.ChannelColorTarget811

/-! The color-one profile fraction is the third-edge factor of the actual
color transport. This establishes a source factorization, not the additional
first/second-axis projector and remainder operations used by the solver. -/
namespace JonesRec.Holonomic.Component2ProfileSource811
open ChannelState811Rational Recon.Component2SourceProfilePilot
open scoped BigOperators
noncomputable section
variable {K : Type*} [Field K]

def firstTwo (v N X1 X2 : K) : K :=
  v^6*((v^2*N^2-1)/(v^4*N^2-1))*colorEdge v N X1*colorEdge v N X2

theorem original_eq_edge (v N Y : K) :
    original (v^2) (N^2) Y = v^(-8 : ℤ)*N^(-4 : ℤ)*colorEdge v N Y := by
  unfold original colorEdge
  have hd : (v^2)^6*(N^2)^3*Y-(v^2)^4*(N^2)^2 =
      (v^8*N^4)*(v^4*N^2*Y-1) := by ring
  rw [hd]
  simp only [div_eq_mul_inv, mul_inv_rev, zpow_neg, zpow_ofNat]
  ring

theorem rho_factor (v N X1 X2 X3 : K) (hv : v ≠ 0) :
    rhoN v N X1 X2 X3 = firstTwo v N X1 X2*original (v^2) (N^2) X3 := by
  rw [original_eq_edge]
  unfold rhoN firstTwo
  simp only [zpow_neg, zpow_ofNat, div_eq_mul_inv]
  field_simp [hv]

private theorem upper_first (a : K) (i : Fin 2) : ChannelState811.upper 1 1 a 0 i = 1 := by
  fin_cases i <;> rfl

theorem colorRow_one (v N V1 V2 V3 : K) (c : ChannelColorTarget811.Coordinate) :
    ChannelColorTarget811.colorRow v N V1 V2 V3 1 c =
      rhoN v N (V1^2) (V2^2) (V3^2) := by
  simp only [ChannelColorTarget811.colorRow,ChannelColorTarget811.transport,
    pow_zero,one_mul,WeightedChannelRational811.matrixN,
    WeightedChannelRational811.colorRatio,ChannelTensorState.tensorMatrix,Fin.prod_univ_succ,
    Matrix.cons_val_zero,Matrix.cons_val_succ,ChannelLocalRational811.leafNExpanded,
    ChannelLocalRational811.nodeNExpanded,upper_first,Fin.prod_univ_zero,mul_one]

/-- Full actual color-one source transport; the summation retains all sixteen
state coordinates, rather than falsely treating a diagonal as a scalar recurrence. -/
theorem source_one_factor (v : K) [Ore.QGeneric v] (n k1 k2 k3 : ℕ)
    (h1 : k1 ≤ n) (h2 : k2 ≤ n) (h3 : k3 ≤ n) :
    TwistedSource811.scale v (n+1)*ChannelNetwork811.term v (n+1) k1 k2 k3 =
      (firstTwo v (v^n) ((v^k1)^2) ((v^k2)^2)*
        original (v^2) ((v^n)^2) ((v^k3)^2))*
      ∑ c, WeightedChannelState811.state v n k1 k2 k3 c := by
  rw [ChannelColorTarget811.shifted_term v n k1 k2 k3 1 h1 h2 h3]
  simp only [dotProduct,colorRow_one]
  rw [← Finset.mul_sum,rho_factor v (v^n) _ _ _ Ore.QGeneric.ne_zero]

/-- Actual source-to-profile step. First/second-axis factors and the full state
sum stay explicit, and no projector/remainder or finite-boundary identity is assumed. -/
theorem source_one_profile (v : K) [Ore.QGeneric v] (n k1 k2 k3 : ℕ)
    (h1 : k1 ≤ n) (h2 : k2 ≤ n) (h3 : k3 ≤ n) :
    TwistedSource811.scale v (n+1)*ChannelNetwork811.term v (n+1) k1 k2 k3 =
      (firstTwo v (v^n) ((v^k1)^2) ((v^k2)^2)*
        (constant (v^2) ((v^n)^2)+residue (v^2) ((v^n)^2)/
          ((v^k3)^2-root (v^2) ((v^n)^2))))*
      ∑ c, WeightedChannelState811.state v n k1 k2 k3 c := by
  rw [source_one_factor v n k1 k2 k3 h1 h2 h3]
  have he := lattice_profile v n k3
  rw [show v^(2*k3)=(v^k3)^2 by rw [mul_comm, pow_mul]] at he
  rw [he]
end
end JonesRec.Holonomic.Component2ProfileSource811

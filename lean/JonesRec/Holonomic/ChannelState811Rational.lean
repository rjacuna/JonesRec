import JonesRec.Holonomic.WeightedChannelState811

/-! Formal rational diagonal coefficients of the actual weighted state. These
identify matrix entries only: an upper-triangular first row need not act as a
scalar recurrence on the all-zero coordinate. -/
namespace JonesRec.Holonomic.ChannelState811Rational
open QSeries QSeries.RacahNewton
variable {K : Type*} [Field K]
set_option maxHeartbeats 4000000

def rho1 (v N X1 X2 : K) : K :=
  v^2*N^2*X1*(v^2*X1*X2-1)/((X1-N^2)*(v^4*N^2*X1-1))

private theorem scalar_k1 (v N V W : K)
    (hv : v ≠ 0) (hN : N ≠ 0) (hV : V ≠ 0)
    (hd : v^2-1 ≠ 0) (hNV : V^2-N^2 ≠ 0)
    (hplus : v^4*N^2*V^2-1 ≠ 0) (hvV : v^2*V^2-1 ≠ 0) :
    (-1/(Q v (v*V)^2*Q v (N/V)*Q v (v^2*N*V)))*
      (-TwistedChannel.b0 true v V/TwistedChannel.b1 true v V)*
      (-TwoIndexChannel.b0 false v V W/TwoIndexChannel.b1 false v V W) =
      rho1 v N (V^2) (W^2) := by
  have hb : V^2+V^2*v^4*N^4-V^4*v^4*N^2-N^2 ≠ 0 := by
    have hh := neg_ne_zero.mpr (mul_ne_zero hNV hplus)
    convert hh using 1 <;> ring
  have hp : -1+V^2*v^4*N^2 ≠ 0 := by
    convert hplus using 1 <;> ring
  simp only [TwistedChannel.b0,TwistedChannel.b1,TwoIndexChannel.b0,
    TwoIndexChannel.b1,Bool.false_eq_true,↓reduceIte,rho1,Q]
  field_simp [hv,hN,hV,hd,hNV,hplus,hvV]
  ring_nf
  field_simp [hd,hNV,hplus,hvV,hb,hp]
  ring_nf
  ring_nf at hb hp
  field_simp [hb,hp]
  linear_combination (V^2*v^2*W^2-1)*(mul_inv_cancel₀ hb)

/-- Exact solver rho1 at N=v^n and Xi=(v^ki)^2, on its regular interior.
The equality concerns the diagonal matrix entry, not the entire state action. -/
theorem matrixK1_zero (v : K) [Ore.QGeneric v] (n k1 k2 k3 : ℕ) (hk : k1 < n) :
    WeightedChannelState811.matrixK1 v n k1 k2 k3 (fun _ => 0) (fun _ => 0) =
      rho1 v (v^n) ((v^k1)^2) ((v^k2)^2) := by
  have hv := Ore.QGeneric.ne_zero (q := v)
  have hdiff : (v^k1)^2-(v^n)^2 ≠ 0 := by
    rw [← pow_mul,← pow_mul]
    exact power_difference_ne v _ _ (by omega)
  have hplus : v^4*(v^n)^2*(v^k1)^2-1 ≠ 0 := by
    rw [← pow_mul,← pow_mul,← pow_add,← pow_add]
    exact power_minus_ne v _ (by omega)
  have hvV : v^2*(v^k1)^2-1 ≠ 0 := by
    rw [← pow_mul,← pow_add]
    exact power_minus_ne v _ (by omega)
  have hq1 : qn v ((k1 : ℤ)+1)=Q v (v*v^k1) := by
    simpa using TwistedChannel.qn_sum_nat v hv k1 0 1
  have hqm : qn v ((n : ℤ)-k1)=Q v (v^n/v^k1) := by
    simpa using TwistedChannel.qn_difference_nat v hv n k1 0
  have hqp : qn v ((n : ℤ)+k1+2)=Q v (v^2*v^n*v^k1) := by
    simpa only [zpow_ofNat] using TwistedChannel.qn_sum_nat v hv n k1 2
  simp [WeightedChannelState811.matrixK1,ChannelTensorState.tensorMatrix,
    ChannelState811.matricesK1,Fin.prod_univ_succ,Matrix.cons_val_zero,
    Matrix.cons_val_succ,ChannelState811.leafK,ChannelState811.nodeK,
    ChannelState811.upper,Matrix.one_apply_eq,mul_one,Fin.prod_univ_zero]
  unfold WeightedChannelState811.indexRatio
  rw [hq1,hqm,hqp]
  convert scalar_k1 v (v^n) (v^k1) (v^k2) hv (pow_ne_zero _ hv)
    (pow_ne_zero _ hv) (power_minus_ne v 2 (by omega)) hdiff hplus hvV using 1 <;> ring


def rho2 (v N X1 X2 X3 : K) : K :=
  rho1 v N X2 X1*((v^2*X2*X3-1)/(X3*(v^2*X2-1)))
def rho3 (v N X2 X3 : K) : K :=
  rho1 v N X3 X2/(X2*(v^2*X3-1)^2)
theorem matrixK2_zero (v : K) [Ore.QGeneric v] (n k1 k2 k3 : ℕ) (hk : k2 < n) :
    WeightedChannelState811.matrixK2 v n k1 k2 k3 (fun _ => 0) (fun _ => 0) =
      rho2 v (v^n) ((v^k1)^2) ((v^k2)^2) ((v^k3)^2) := by
  have hv := Ore.QGeneric.ne_zero (q := v)
  have hd := power_minus_ne v 2 (by omega)
  have hV := pow_ne_zero k2 hv
  have hW := pow_ne_zero k3 hv
  have hp : v^2*(v^k2)^2-1 ≠ 0 := by
    rw [← pow_mul,← pow_add]
    exact power_minus_ne v _ (by omega)
  have he : WeightedChannelState811.matrixK2 v n k1 k2 k3 (fun _ => 0) (fun _ => 0) =
      WeightedChannelState811.matrixK1 v n k2 k1 k3 (fun _ => 0) (fun _ => 0)*((v^2*(v^k2)^2*(v^k3)^2-1)/((v^k3)^2*(v^2*(v^k2)^2-1))) := by
    simp [WeightedChannelState811.matrixK2,WeightedChannelState811.matrixK1,
      ChannelTensorState.tensorMatrix,ChannelState811.matricesK2,ChannelState811.matricesK1,
      Fin.prod_univ_succ,ChannelState811.leafK,ChannelState811.nodeK,ChannelState811.upper,
      TwistedChannel.b0,TwistedChannel.b1,TwoIndexChannel.b0,TwoIndexChannel.b1]
    field_simp [hv,hd,hV,hW,hp]
  rw [he,matrixK1_zero v n k2 k1 k3 hk]
  simp only [rho2,div_eq_mul_inv]
theorem matrixK3_zero (v : K) [Ore.QGeneric v] (n k1 k2 k3 : ℕ) (hk : k3 < n) :
    WeightedChannelState811.matrixK3 v n k1 k2 k3 (fun _ => 0) (fun _ => 0) =
      rho3 v (v^n) ((v^k2)^2) ((v^k3)^2) := by
  have hv := Ore.QGeneric.ne_zero (q := v)
  have hd := power_minus_ne v 2 (by omega)
  have hV := pow_ne_zero k3 hv
  have hW := pow_ne_zero k2 hv
  have hp : v^2*(v^k3)^2-1 ≠ 0 := by
    rw [← pow_mul,← pow_add]
    exact power_minus_ne v _ (by omega)
  have he : WeightedChannelState811.matrixK3 v n k1 k2 k3 (fun _ => 0) (fun _ => 0) =
      WeightedChannelState811.matrixK1 v n k3 k2 k1 (fun _ => 0) (fun _ => 0)*(((v^k2)^2*(v^2*(v^k3)^2-1)^2)⁻¹) := by
    simp [WeightedChannelState811.matrixK3,WeightedChannelState811.matrixK1,
      ChannelTensorState.tensorMatrix,ChannelState811.matricesK3,ChannelState811.matricesK1,
      Fin.prod_univ_succ,ChannelState811.leafK,ChannelState811.nodeK,ChannelState811.upper,
      TwistedChannel.b0,TwistedChannel.b1,TwoIndexChannel.b0,TwoIndexChannel.b1]
    field_simp [hv,hd,hV,hW,hp]
  rw [he,matrixK1_zero v n k3 k2 k1 hk]
  simp only [rho3,div_eq_mul_inv]

private theorem qratio (v N V : K) (hv : v ≠ 0) (hN : N ≠ 0)
    (hV : V ≠ 0) (hd : v^2-1 ≠ 0) (hp : v^4*N^2*V^2-1 ≠ 0) :
    Q v (v*N/V)/Q v (v^2*N*V) =
      v*(v^2*N^2-V^2)/(v^4*N^2*V^2-1) := by
  unfold Q
  field_simp [hv,hN,hV,hd,hp]

def colorEdge (v N X : K) : K := (v^2*N^2-X)/(v^4*N^2*X-1)
def rhoN (v N X1 X2 X3 : K) : K :=
  v^(-2 : ℤ)*N^(-4 : ℤ)*(v^2*N^2-1)/(v^4*N^2-1)*
    colorEdge v N X1*colorEdge v N X2*colorEdge v N X3

private theorem edge_ratio (v : K) [Ore.QGeneric v] (n k : ℕ) :
    WeightedChannelState811.edgeColorRatio v n k = v*colorEdge v (v^n) ((v^k)^2) := by
  have hv := Ore.QGeneric.ne_zero (q := v)
  have hp : v^4*(v^n)^2*(v^k)^2-1 ≠ 0 := by
    rw [← pow_mul,← pow_mul,← pow_add,← pow_add]
    exact power_minus_ne v _ (by omega)
  have hm := TwistedChannel.qn_difference_nat v hv n k 1
  have hpq := TwistedChannel.qn_sum_nat v hv n k 2
  simp only [zpow_one,zpow_ofNat] at hm hpq
  unfold WeightedChannelState811.edgeColorRatio colorEdge
  rw [show (n : ℤ)+1-k=(n : ℤ)-k+1 by ring,hm,hpq]
  convert qratio v (v^n) (v^k) hv (pow_ne_zero _ hv) (pow_ne_zero _ hv)
    (power_minus_ne v 2 (by omega)) hp using 1 <;> ring

/-- The color diagonal matches the formal solver ratio. This entry identity
holds independently of the interior conditions required by state transport. -/
theorem matrixN_zero (v : K) [Ore.QGeneric v] (n k1 k2 k3 : ℕ) :
    WeightedChannelState811.matrixN v n k1 k2 k3 (fun _ => 0) (fun _ => 0) =
      rhoN v (v^n) ((v^k1)^2) ((v^k2)^2) ((v^k3)^2) := by
  have hv := Ore.QGeneric.ne_zero (q := v)
  have hs : qn v ((n : ℤ)+1)/qn v ((n : ℤ)+2) =
      v*(v^2*(v^n)^2-1)/(v^4*(v^n)^2-1) := by
    have hh := edge_ratio v n 0
    simpa [WeightedChannelState811.edgeColorRatio,colorEdge,mul_div_assoc] using hh
  simp [WeightedChannelState811.matrixN,ChannelTensorState.tensorMatrix,
    ChannelState811.matricesN,Fin.prod_univ_succ,ChannelState811.leafN,
    ChannelState811.nodeN,ChannelState811.upper]
  unfold WeightedChannelState811.colorRatio
  rw [edge_ratio,edge_ratio,edge_ratio]
  rw [show v^(-((4 : ℤ)*n+6))*qn v ((n : ℤ)+1)/qn v ((n : ℤ)+2) =
    v^(-((4 : ℤ)*n+6))*(qn v ((n : ℤ)+1)/qn v ((n : ℤ)+2)) by ring,hs]
  rw [show -((4 : ℤ)*n+6)=(-4 : ℤ)*n+(-6) by ring,
    TwistedChannel.power_affine v hv]
  unfold rhoN
  simp only [zpow_neg,zpow_ofNat]
  field_simp [hv,pow_ne_zero n hv]

theorem rho2_formula (v N X1 X2 X3 : K) :
    rho2 v N X1 X2 X3 =
      v^2*N^2*X2*(v^2*X1*X2-1)*(v^2*X2*X3-1)/
        (X3*(X2-N^2)*(v^2*X2-1)*(v^4*N^2*X2-1)) := by
  simp only [rho2,rho1,div_eq_mul_inv,mul_inv_rev]
  ring

theorem rho3_formula (v N X2 X3 : K) :
    rho3 v N X2 X3 = v^2*N^2*X3*(v^2*X2*X3-1)/
      (X2*(X3-N^2)*(v^2*X3-1)^2*(v^4*N^2*X3-1)) := by
  simp only [rho3,rho1,div_eq_mul_inv,mul_inv_rev]
  ring

end JonesRec.Holonomic.ChannelState811Rational

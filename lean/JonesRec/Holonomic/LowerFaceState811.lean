import JonesRec.Holonomic.NegativeFace811

/-! Actual lower-face eight-state embedding. The negative source can be used
as a scalar gauge only on k₂ ≤ n; its top coordinate is not discarded. -/
namespace JonesRec.Holonomic.LowerFaceState811
open QSeries QSeries.RacahNewton
open scoped BigOperators Matrix
noncomputable section
variable {K : Type*} [Field K]
abbrev Coordinate := Fin 4 → Fin 2
abbrev ReducedCoordinate := Fin 2 × (Fin 2 × Fin 2)

def zeta (v : K) (n : ℕ) : K := v^((2 : ℤ)*((n : ℤ)+1)^2-1)
def negativeClosed (v : K) (n k : ℕ) : K :=
  (-1)^n*v^((k : ℤ)+1-((n : ℤ)+1)^2)*qfac v (n+k+1)*rf v ((n : ℤ)-k)
def negativeRatio (v N V : K) : K :=
  -v^(-2 : ℤ)/(N*V)*Q v (v^3*N^2)/Q v (v*N/V)

theorem negative_top_ratio_qn (v : K) [Ore.QGeneric v] (n k : ℕ) (hk : k ≤ n) :
    NegativeFace811.leafTerm v k (n+1) =
      (-v^(-(n : ℤ)-k-2)*qn v (2*(n : ℤ)+3)/qn v ((n : ℤ)+1-k))*
        negativeClosed v n k := by
  have hv : v ≠ 0 := Ore.QGeneric.ne_zero
  have hq : qn v ((n : ℤ)+1-k) ≠ 0 := by
    have h := quantum_generic v (n+1) (n+1-k) (by omega) (by omega)
    convert h using 1 <;> congr 1 <;> omega
  have hr := TwistedChannel.rf_prev v ((n : ℤ)+1-k)
  rw [show (n : ℤ)+1-k-1=(n : ℤ)-k by ring] at hr
  unfold NegativeFace811.leafTerm negativeClosed
  simp only [Nat.cast_add,Nat.cast_one]
  rw [pow_succ (-1 : K) n,hr,
    show n+1+k=n+k+1 by omega,
    show (2 : ℤ)*(n+1)+1=2*(n : ℤ)+3 by ring]
  have he : v^(-(n : ℤ)-k-2)*v^((k : ℤ)+1-((n : ℤ)+1)^2) =
      v^(-(((n : ℤ)+1)*(n+1+1))) := by
    rw [← zpow_add₀ hv]
    congr 1
    ring
  field_simp [hq]
  linear_combination qfac v (n+k+1)*
    rf v ((n : ℤ)+1-k)*qn v (2*(n : ℤ)+3)*he

theorem negativeRatio_at (v : K) [Ore.QGeneric v] (n k : ℕ) :
    negativeRatio v (v^n) (v^k) =
      -v^(-(n : ℤ)-k-2)*qn v (2*(n : ℤ)+3)/qn v ((n : ℤ)+1-k) := by
  have hv : v ≠ 0 := Ore.QGeneric.ne_zero
  have htop : qn v (2*(n : ℤ)+3) = Q v (v^3*(v^n)^2) := by
    rw [show (2 : ℤ)*n+3=(n : ℤ)+n+3 by ring,TwistedChannel.qn_sum_nat v hv]
    norm_num only [zpow_ofNat]
    congr 1
    ring
  have hbot := TwistedChannel.qn_difference_nat v hv n k 1
  simp only [zpow_one] at hbot
  rw [show (n : ℤ)-k+1=(n : ℤ)+1-k by ring] at hbot
  rw [htop,hbot]
  unfold negativeRatio
  have hp : v^(-(n : ℤ)-k-2) = v^(-2 : ℤ)/(v^n*v^k) := by
    rw [show -(n : ℤ)-k-2=(-2 : ℤ)-((n : ℤ)+k) by ring,
      zpow_sub₀ hv,zpow_add₀ hv]
    simp only [zpow_natCast]
  rw [hp]
  ring

theorem negative_state (v : K) [Ore.QGeneric v] (n k : ℕ) (hk : k ≤ n) :
    ChannelState811.vec (TwoIndexChannel.state false v n 0 k) =
      fun i => negativeClosed v n k * (![1,negativeRatio v (v^n) (v^k)] : Fin 2 → K) i := by
  rw [NegativeFace811.state_lower_face,negative_top_ratio_qn v n k hk,← negativeRatio_at]
  ext i
  fin_cases i <;> simp [ChannelState811.vec,negativeClosed,mul_comm]

def positiveBasis (v : K) (n : ℕ) : Fin 2 → K := ![zeta v n,1]
def positiveMatrix (v N : K) : Matrix (Fin 2) (Fin 2) K :=
  !![1/(v-v⁻¹),-v⁻¹/(v-v⁻¹);(v^6*N^4-1)/(v-v⁻¹),0]

theorem positive_top (v : K) [Ore.QGeneric v] (n : ℕ) :
    TwistedChannel.term true v 0 (n+1) =
      (v^6*(v^n)^4-1)/(v-v⁻¹)*zeta v n := by
  have hv : v ≠ 0 := Ore.QGeneric.ne_zero
  rw [ChannelBoundary811.positive_term_zero]
  unfold ChannelBoundary811.positivePrimitive zeta
  simp only [Nat.cast_add,Nat.cast_one]
  rw [show (2 : ℤ)*(n+1+1)^2-1 = (2*(n+1)^2-1)+(4*n+6) by ring,
    zpow_add₀ hv,TwistedChannel.power_affine v hv 4 6 n]
  norm_num only [zpow_ofNat]
  ring

theorem positive_state (v : K) [Ore.QGeneric v] (n : ℕ) :
    ChannelState811.vec (TwistedChannel.state true v n 0) =
      (positiveMatrix v (v^n)).mulVec (positiveBasis v n) := by
  ext i
  fin_cases i
  · change TwistedChannel.source true v n 0 = _
    rw [ChannelBoundary811.positive_source_zero_formula]
    simp [positiveMatrix,positiveBasis,zeta,Matrix.mulVec,Fin.sum_univ_succ,zpow_neg_one]
    ring
  · change TwistedChannel.term true v 0 (n+1) = _
    rw [positive_top]
    simp [positiveMatrix,positiveBasis,Matrix.mulVec,Fin.sum_univ_succ]

def tail (v : K) (n k2 k3 : ℕ) (bc : Fin 2 × Fin 2) : K :=
  ChannelState811.vec (TwoIndexChannel.state true v n k2 k3) bc.1 *
    ChannelState811.vec (TwistedChannel.state false v n k3) bc.2

def reduced (v : K) (n k2 k3 : ℕ) (a : ReducedCoordinate) : K :=
  WeightedChannelState811.scalar v n 0 k2 k3 * negativeClosed v n k2 *
    positiveBasis v n a.1 * tail v n k2 k3 a.2

def embedding (v N V2 : K) : Matrix Coordinate ReducedCoordinate K := fun c a =>
  positiveMatrix v N (c 0) a.1 * (![1,negativeRatio v N V2] : Fin 2 → K) (c 1) *
    if a.2 = (c 2,c 3) then 1 else 0

theorem embedding_action (v : K) (n k2 k3 : ℕ) (c : Coordinate) :
    (embedding v (v^n) (v^k2)).mulVec (reduced v n k2 k3) c =
      WeightedChannelState811.scalar v n 0 k2 k3 * negativeClosed v n k2 *
      ((positiveMatrix v (v^n)).mulVec (positiveBasis v n) (c 0)) *
      (![1,negativeRatio v (v^n) (v^k2)] : Fin 2 → K) (c 1) * tail v n k2 k3 (c 2,c 3) := by
  simp only [Matrix.mulVec,dotProduct]
  rw [Fintype.sum_prod_type]
  simp only [embedding,reduced]
  simp only [mul_ite,ite_mul,mul_one,mul_zero,zero_mul]
  simp only [Finset.sum_ite_eq',Finset.mem_univ,if_true]
  simp only [Fin.sum_univ_succ,Finset.sum_const_zero,add_zero]
  ring

/-- Exact actual weighted sixteen-state embedding on the common source box. -/
theorem actual_embedding (v : K) [Ore.QGeneric v] (n k2 k3 : ℕ) (hk : k2 ≤ n) :
    WeightedChannelState811.state v n 0 k2 k3 =
      (embedding v (v^n) (v^k2)).mulVec (reduced v n k2 k3) := by
  ext c
  rw [embedding_action]
  simp only [WeightedChannelState811.state,ChannelState811.tensor,
    ChannelTensorState.tensorState,ChannelState811.vertices,Fin.prod_univ_succ,
    Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_succ,
    Fin.prod_univ_zero,mul_one]
  rw [positive_state v n,negative_state v n k2 hk]
  unfold tail
  norm_num only [Fin.succ]
  ring_nf
  rfl

/-- The excluded creation cell has zero source, but a nonzero actual top
coordinate. In particular a source-times-ratio embedding cannot cover it. -/
theorem creation_face (v : K) [Ore.QGeneric v] (n : ℕ) :
    TwoIndexChannel.source false v n 0 (n+1) = 0 ∧
      TwoIndexChannel.term false v 0 (n+1) (n+1) ≠ 0 := by
  constructor
  · exact NegativeFace811.actual_lower_face_outside v n (n+1) (by omega)
  · rw [TwoIndexChannel.term_symm,NegativeFace811.term_face]
    unfold NegativeFace811.leafTerm
    have hv : v ≠ 0 := Ore.QGeneric.ne_zero
    have hq : qn v (2*((n+1 : ℕ) : ℤ)+1) ≠ 0 := by
      have h := quantum_generic v (2*(n+1)+1) (2*(n+1)+1) (by omega) le_rfl
      simpa only [Nat.cast_add,Nat.cast_mul,Nat.cast_one,Nat.cast_ofNat] using h
    have hf : qfac v (n+1+(n+1)) ≠ 0 :=
      qfac_ne_zero (quantum_generic v _) _ le_rfl
    have hr : rf v (0 : ℤ) = 1 := by simp [rf]
    rw [sub_self,hr,mul_one]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))
      (zpow_ne_zero _ hv)) hf) hq

#print axioms negative_top_ratio_qn
#print axioms negative_state
#print axioms positive_state
#print axioms actual_embedding
#print axioms creation_face
end
end JonesRec.Holonomic.LowerFaceState811

import JonesRec.Holonomic.LowerFaceState811

/-! Direct lower-face source transports, retaining the original common-box
conditions. The reduced states are the proved actual states, not independent
formal coordinates inferred from a recurrence. -/
namespace JonesRec.Holonomic.LowerFaceTransport811
open QSeries QSeries.RacahNewton LowerFaceState811
open scoped BigOperators Matrix
noncomputable section
variable {K : Type*} [Field K]

def negativeIndexRatio (v : K) (n k : ℕ) : K :=
  v*qn v ((n : ℤ)+k+2)*qn v ((n : ℤ)-k)

theorem negative_index (v : K) [Ore.QGeneric v] (n k : ℕ) :
    negativeClosed v n (k+1) = negativeIndexRatio v n k*negativeClosed v n k := by
  have hv : v ≠ 0 := Ore.QGeneric.ne_zero
  unfold negativeClosed negativeIndexRatio
  simp only [Nat.cast_add,Nat.cast_one]
  rw [show n+(k+1)+1=(n+k+1)+1 by omega,qfac_succ,
    show (n : ℤ)-(k+1)=((n : ℤ)-k)-1 by ring,TwistedChannel.rf_prev]
  rw [show (k : ℤ)+1+1-((n : ℤ)+1)^2=((k : ℤ)+1-((n : ℤ)+1)^2)+1 by ring,
    zpow_add₀ hv,zpow_one]
  push_cast
  ring

theorem negative_color (v : K) [Ore.QGeneric v] (n k : ℕ) (hk : k ≤ n) :
    negativeClosed v (n+1) k =
      (1+negativeRatio v (v^n) (v^k))*negativeClosed v n k := by
  have hs := TwoIndexChannel.source_n_succ false v n 0 k
  rw [NegativeFace811.actual_lower_face,NegativeFace811.actual_lower_face,
    TwoIndexChannel.term_symm,NegativeFace811.term_face,
    negative_top_ratio_qn v n k hk,← negativeRatio_at] at hs
  change negativeClosed v (n+1) k = negativeClosed v n k +
    negativeRatio v (v^n) (v^k)*negativeClosed v n k at hs
  rw [hs]
  ring

theorem zeta_color (v : K) [Ore.QGeneric v] (n : ℕ) :
    zeta v (n+1) = v^6*(v^n)^4*zeta v n := by
  have hv : v ≠ 0 := Ore.QGeneric.ne_zero
  unfold zeta
  push_cast
  rw [show (2 : ℤ)*(n+1+1)^2-1=(4*n+6)+(2*(n+1)^2-1) by ring,
    zpow_add₀ hv,TwistedChannel.power_affine v hv 4 6 n]
  norm_num only [zpow_ofNat]

private theorem qn_pos (v : K) [Ore.QGeneric v] (m : ℤ) (hm : 0 < m) : qn v m ≠ 0 := by
  have h := quantum_generic v m.toNat m.toNat (by omega) le_rfl
  simpa only [Int.toNat_of_nonneg (by omega : 0 ≤ m)] using h

theorem index_ratio_cancel (v : K) [Ore.QGeneric v] (n k : ℕ) (hk : k < n) :
    WeightedChannelState811.indexRatio v n k * negativeIndexRatio v n k =
      -v/(qn v ((k : ℤ)+1))^2 := by
  have ha := qn_pos v ((n : ℤ)-k) (by omega)
  have hb := qn_pos v ((n : ℤ)+k+2) (by omega)
  unfold WeightedChannelState811.indexRatio negativeIndexRatio
  field_simp [ha,hb]


def productState (x y z : Fin 2 → K) (c : ReducedCoordinate) : K :=
  x c.1*y c.2.1*z c.2.2

def productMatrix (A B C : Matrix (Fin 2) (Fin 2) K) :
    Matrix ReducedCoordinate ReducedCoordinate K := fun c d =>
  A c.1 d.1*B c.2.1 d.2.1*C c.2.2 d.2.2

private theorem product_action (A B C : Matrix (Fin 2) (Fin 2) K) (x y z : Fin 2 → K) :
    productState (A.mulVec x) (B.mulVec y) (C.mulVec z) =
      (productMatrix A B C).mulVec (productState x y z) := by
  ext c
  simp only [productState,productMatrix,Matrix.mulVec,dotProduct,Fintype.sum_prod_type]
  simp only [Fin.sum_univ_succ,Finset.sum_empty,add_zero]
  ring

private theorem weighted_product (A B C : Matrix (Fin 2) (Fin 2) K)
    (x y z : Fin 2 → K) (w r : K) :
    (fun c => (r*w)*productState (A.mulVec x) (B.mulVec y) (C.mulVec z) c) =
      Matrix.mulVec (fun c d => r*productMatrix A B C c d) (fun d => w*productState x y z d) := by
  rw [product_action]
  ext c
  simp only [Matrix.mulVec,dotProduct,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro d _
  ring

private theorem node_k (v : K) [Ore.QGeneric v] (n k l : ℕ) :
    ChannelState811.vec (TwoIndexChannel.state true v n (k+1) l) =
      (ChannelState811.nodeK true v n k l).mulVec
        (ChannelState811.vec (TwoIndexChannel.state true v n k l)) := by
  rw [TwoIndexChannel.state_k]
  ext i
  fin_cases i <;> simp [ChannelState811.vec,ChannelState811.nodeK,ChannelState811.upper,Matrix.mulVec]

private theorem node_l (v : K) [Ore.QGeneric v] (n k l : ℕ) :
    ChannelState811.vec (TwoIndexChannel.state true v n k (l+1)) =
      (ChannelState811.nodeK true v n l k).mulVec
        (ChannelState811.vec (TwoIndexChannel.state true v n k l)) := by
  rw [TwoIndexChannel.state_l]
  ext i
  fin_cases i <;> simp [ChannelState811.vec,ChannelState811.nodeK,ChannelState811.upper,Matrix.mulVec]

private theorem leaf_k (v : K) [Ore.QGeneric v] (n k : ℕ) :
    ChannelState811.vec (TwistedChannel.state false v n (k+1)) =
      (ChannelState811.leafK false v n k).mulVec
        (ChannelState811.vec (TwistedChannel.state false v n k)) := by
  rw [TwistedChannel.state_k]
  ext i
  fin_cases i <;> simp [ChannelState811.vec,ChannelState811.leafK,ChannelState811.upper,Matrix.mulVec]

private theorem node_n (v : K) [Ore.QGeneric v] (n k l : ℕ) (hk : k ≤ n+1) (hl : l ≤ n+1) :
    ChannelState811.vec (TwoIndexChannel.state true v (n+1) k l) =
      (ChannelState811.nodeN true v n k l).mulVec
        (ChannelState811.vec (TwoIndexChannel.state true v n k l)) := by
  rw [TwoIndexChannel.state_n true v n k l hk hl]
  ext i
  fin_cases i <;> simp [ChannelState811.vec,ChannelState811.nodeN,ChannelState811.upper,Matrix.mulVec]

private theorem leaf_n (v : K) [Ore.QGeneric v] (n k : ℕ) (hk : k ≤ n+1) :
    ChannelState811.vec (TwistedChannel.state false v (n+1) k) =
      (ChannelState811.leafN false v n k).mulVec
        (ChannelState811.vec (TwistedChannel.state false v n k)) := by
  rw [TwistedChannel.state_n false v n k hk]
  ext i
  fin_cases i <;> simp [ChannelState811.vec,ChannelState811.leafN,ChannelState811.upper,Matrix.mulVec]

def basisColor (v : K) (n : ℕ) : Matrix (Fin 2) (Fin 2) K := !![v^6*(v^n)^4,0;0,1]
private theorem basis_n (v : K) [Ore.QGeneric v] (n : ℕ) :
    positiveBasis v (n+1) = (basisColor v n).mulVec (positiveBasis v n) := by
  ext i
  fin_cases i <;> simp [positiveBasis,basisColor,Matrix.mulVec,zeta_color]

def matrixK2 (v : K) (n k2 k3 : ℕ) : Matrix ReducedCoordinate ReducedCoordinate K :=
  fun c d => (-v/(qn v ((k2 : ℤ)+1))^2)*
    productMatrix 1 (ChannelState811.nodeK true v n k2 k3) 1 c d

def matrixK3 (v : K) (n k2 k3 : ℕ) : Matrix ReducedCoordinate ReducedCoordinate K :=
  fun c d => WeightedChannelState811.indexRatio v n k3 *
    productMatrix 1 (ChannelState811.nodeK true v n k3 k2) (ChannelState811.leafK false v n k3) c d

def colorScalar (v : K) (n k2 k3 : ℕ) : K :=
  WeightedChannelState811.colorRatio v n 0 k2 k3*(1+negativeRatio v (v^n) (v^k2))

def matrixN (v : K) (n k2 k3 : ℕ) : Matrix ReducedCoordinate ReducedCoordinate K :=
  fun c d => colorScalar v n k2 k3 *
    productMatrix (basisColor v n) (ChannelState811.nodeN true v n k2 k3)
      (ChannelState811.leafN false v n k3) c d

private theorem reduced_product (v : K) (n k2 k3 : ℕ) :
    reduced v n k2 k3 = fun c =>
      (WeightedChannelState811.scalar v n 0 k2 k3*negativeClosed v n k2)*
        productState (positiveBasis v n)
          (ChannelState811.vec (TwoIndexChannel.state true v n k2 k3))
          (ChannelState811.vec (TwistedChannel.state false v n k3)) c := by
  ext c
  simp [reduced,tail,productState,mul_assoc]

theorem state_k2 (v : K) [Ore.QGeneric v] (n k2 k3 : ℕ) (hk : k2 < n) :
    reduced v n (k2+1) k3 = (matrixK2 v n k2 k3).mulVec (reduced v n k2 k3) := by
  simp only [reduced_product]
  rw [WeightedChannelState811.scalar_k2 v n 0 k2 k3 hk,negative_index,node_k]
  have hw : (WeightedChannelState811.indexRatio v n k2*WeightedChannelState811.scalar v n 0 k2 k3)*
      (negativeIndexRatio v n k2*negativeClosed v n k2) =
      (-v/(qn v ((k2 : ℤ)+1))^2)*
        (WeightedChannelState811.scalar v n 0 k2 k3*negativeClosed v n k2) := by
    rw [← index_ratio_cancel v n k2 hk]
    ring
  rw [hw]
  unfold matrixK2
  simpa only [Matrix.one_mulVec] using weighted_product
    (1 : Matrix (Fin 2) (Fin 2) K) (ChannelState811.nodeK true v n k2 k3) 1
    (positiveBasis v n) (ChannelState811.vec (TwoIndexChannel.state true v n k2 k3))
    (ChannelState811.vec (TwistedChannel.state false v n k3))
    (WeightedChannelState811.scalar v n 0 k2 k3*negativeClosed v n k2)
    (-v/(qn v ((k2 : ℤ)+1))^2)

theorem state_k3 (v : K) [Ore.QGeneric v] (n k2 k3 : ℕ) (hk : k3 < n) :
    reduced v n k2 (k3+1) = (matrixK3 v n k2 k3).mulVec (reduced v n k2 k3) := by
  simp only [reduced_product]
  rw [WeightedChannelState811.scalar_k3 v n 0 k2 k3 hk,node_l,leaf_k,mul_assoc]
  unfold matrixK3
  simpa only [Matrix.one_mulVec] using weighted_product
    (1 : Matrix (Fin 2) (Fin 2) K) (ChannelState811.nodeK true v n k3 k2)
    (ChannelState811.leafK false v n k3)
    (positiveBasis v n) (ChannelState811.vec (TwoIndexChannel.state true v n k2 k3))
    (ChannelState811.vec (TwistedChannel.state false v n k3))
    (WeightedChannelState811.scalar v n 0 k2 k3*negativeClosed v n k2)
    (WeightedChannelState811.indexRatio v n k3)

theorem state_n (v : K) [Ore.QGeneric v] (n k2 k3 : ℕ) (h2 : k2 ≤ n) (h3 : k3 ≤ n) :
    reduced v (n+1) k2 k3 = (matrixN v n k2 k3).mulVec (reduced v n k2 k3) := by
  simp only [reduced_product]
  rw [WeightedChannelState811.scalar_n v n 0 k2 k3 (by omega) h2 h3,
    negative_color v n k2 h2,basis_n,node_n v n k2 k3 (by omega) (by omega),
    leaf_n v n k3 (by omega)]
  have hw : (WeightedChannelState811.colorRatio v n 0 k2 k3*WeightedChannelState811.scalar v n 0 k2 k3)*
      ((1+negativeRatio v (v^n) (v^k2))*negativeClosed v n k2) =
      colorScalar v n k2 k3*(WeightedChannelState811.scalar v n 0 k2 k3*negativeClosed v n k2) := by
    unfold colorScalar
    ring
  rw [hw]
  exact weighted_product (basisColor v n) (ChannelState811.nodeN true v n k2 k3)
    (ChannelState811.leafN false v n k3)
    (positiveBasis v n) (ChannelState811.vec (TwoIndexChannel.state true v n k2 k3))
    (ChannelState811.vec (TwistedChannel.state false v n k3))
    (WeightedChannelState811.scalar v n 0 k2 k3*negativeClosed v n k2)
    (colorScalar v n k2 k3)

theorem negative_color_divided (v : K) [Ore.QGeneric v] (n k : ℕ) (hk : k ≤ n) :
    negativeClosed v (n+1) k =
      (-v^(-2*(n : ℤ)-3)*qn v ((n : ℤ)+k+2)/qn v ((n : ℤ)+1-k))*
        negativeClosed v n k := by
  have hv : v ≠ 0 := Ore.QGeneric.ne_zero
  have hq := qn_pos v ((n : ℤ)+1-k) (by omega)
  have hr := TwistedChannel.rf_prev v ((n : ℤ)+1-k)
  rw [show (n : ℤ)+1-k-1=(n : ℤ)-k by ring] at hr
  unfold negativeClosed
  simp only [Nat.cast_add,Nat.cast_one]
  rw [pow_succ (-1 : K) n,hr,
    show n+1+k+1=(n+k+1)+1 by omega,qfac_succ]
  push_cast
  rw [show (n : ℤ)+k+1+1=(n : ℤ)+k+2 by ring]
  have he : v^(-2*(n : ℤ)-3)*v^((k : ℤ)+1-((n : ℤ)+1)^2) =
      v^((k : ℤ)+1-((n : ℤ)+1+1)^2) := by
    rw [← zpow_add₀ hv]
    congr 1
    ring
  field_simp [hq]
  linear_combination qfac v (n+k+1)*rf v ((n : ℤ)+1-k)*qn v ((n : ℤ)+k+2)*he

theorem negativeClosed_ne (v : K) [Ore.QGeneric v] (n k : ℕ) (hk : k ≤ n) :
    negativeClosed v n k ≠ 0 := by
  have hv : v ≠ 0 := Ore.QGeneric.ne_zero
  have hf (m : ℕ) : qfac v m ≠ 0 := qfac_ne_zero (quantum_generic v m) m le_rfl
  have hr : rf v ((n : ℤ)-k) ≠ 0 := by
    rw [rf_of_nonneg v (by omega)]
    exact inv_ne_zero (hf _)
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero
    (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) (zpow_ne_zero _ hv)) (hf _)) hr

theorem colorScalar_closed (v : K) [Ore.QGeneric v] (n k2 k3 : ℕ) (hk : k2 ≤ n) :
    colorScalar v n k2 k3 =
      -v^(-6*(n : ℤ)-9)*qn v ((n : ℤ)+1)^2/qn v ((n : ℤ)+2)^2 *
        WeightedChannelState811.edgeColorRatio v n k3 := by
  have hv : v ≠ 0 := Ore.QGeneric.ne_zero
  have hratio : 1+negativeRatio v (v^n) (v^k2) =
      -v^(-2*(n : ℤ)-3)*qn v ((n : ℤ)+k2+2)/qn v ((n : ℤ)+1-k2) :=
    mul_right_cancel₀ (negativeClosed_ne v n k2 hk)
      ((negative_color v n k2 hk).symm.trans (negative_color_divided v n k2 hk))
  unfold colorScalar
  rw [hratio]
  have ha := qn_pos v ((n : ℤ)+1-k2) (by omega)
  have hb := qn_pos v ((n : ℤ)+k2+2) (by omega)
  have hc := qn_pos v ((n : ℤ)+2) (by omega)
  change (v^(-((4 : ℤ)*n+6))*qn v ((n : ℤ)+1)/qn v ((n : ℤ)+2))*
    (qn v ((n : ℤ)+1)/qn v ((n : ℤ)+2))*
    (qn v ((n : ℤ)+1-k2)/qn v ((n : ℤ)+k2+2))*
    WeightedChannelState811.edgeColorRatio v n k3 * _ = _
  calc
    _ = -(v^(-((4 : ℤ)*n+6))*v^(-2*(n : ℤ)-3))*
        qn v ((n : ℤ)+1)^2/qn v ((n : ℤ)+2)^2*
        WeightedChannelState811.edgeColorRatio v n k3 := by
      field_simp [ha,hb,hc]
    _ = _ := by
      rw [← zpow_add₀ hv,show -((4 : ℤ)*n+6)+(-2*n-3)= -6*n-9 by ring]

#print axioms negative_index
#print axioms negative_color
#print axioms index_ratio_cancel
#print axioms state_k2
#print axioms state_k3
#print axioms state_n
#print axioms colorScalar_closed
end
end JonesRec.Holonomic.LowerFaceTransport811

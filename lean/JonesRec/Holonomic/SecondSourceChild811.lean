import JonesRec.Holonomic.ThirdSourceIndex811

/-! The genuine four-coordinate birth1 child carries an actual second-index
law. Its negative incident factor is the defining top summand, including its
zero extension; its index denominator is used only for k2<n. -/
namespace JonesRec.Holonomic.SecondSourceChild811
open QSeries RankFourPrimitive811 ThirdEndpointSource811
open scoped Matrix BigOperators
noncomputable section
variable {K : Type*} [Field K]
set_option maxHeartbeats 2000000

theorem negative_top_index (v : K) [Ore.QGeneric v] (k j : ℕ) :
    NegativeFace811.leafTerm v (k+1) j=
      qn v ((j : ℤ)+k+1)*qn v ((j : ℤ)-k)*NegativeFace811.leafTerm v k j := by
  rw [← NegativeFace811.term_face,← NegativeFace811.term_face,
    TwoIndexChannel.term_k_succ]
  ring

theorem negative_top_at (v : K) [Ore.QGeneric v] (n k : ℕ) :
    NegativeFace811.leafTerm v (k+1) (n+1)=
      topMultiplier v (v^n) ((v^k)^2)*NegativeFace811.leafTerm v k (n+1) := by
  rw [negative_top_index,← topMultiplier_at]
  simp only [Nat.cast_add,Nat.cast_one]
  congr 2; congr 1; ring

theorem node_vec_k2 (v : K) [Ore.QGeneric v] (n k2 k3 : ℕ) :
    ChannelState811.vec (TwoIndexChannel.state true v n (k2+1) k3)=
      (ChannelLocalRational811.nodeKExpanded true v (v^n) (v^k2) (v^k3)).mulVec
        (ChannelState811.vec (TwoIndexChannel.state true v n k2 k3)) := by
  rw [← ChannelLocalRational811.nodeK_at true v n k2 k3,TwoIndexChannel.state_k]
  ext i
  fin_cases i <;> simp [ChannelState811.vec,ChannelState811.nodeK,
    ChannelState811.upper,Matrix.mulVec]

def childMatrix (v N V2 V3 : K) : Matrix (Fin 4) (Fin 4) K := fun t d =>
  WeightedChannelRational811.indexRatio v N V2*topMultiplier v N (V2^2)*
    ChannelLocalRational811.nodeKExpanded true v N V2 V3
      (Boundary13State811.tailBits t).1 (Boundary13State811.tailBits d).1*
    (if (Boundary13State811.tailBits t).2=(Boundary13State811.tailBits d).2 then 1 else 0)

def weightedChild (v W : K) (n k2 k3 : ℕ) (t : Fin 4) : K :=
  W*NewtonSource811.edgeWeight v n k2*NegativeFace811.leafTerm v k2 (n+1)*
    LowerFaceState811.tail v n k2 k3 (Boundary13State811.tailBits t)

theorem weighted_child_k2 (v W : K) [Ore.QGeneric v] (n k2 k3 : ℕ) (hk : k2 < n) :
    weightedChild v W n (k2+1) k3=
      (childMatrix v (v^n) (v^k2) (v^k3)).mulVec (weightedChild v W n k2 k3) := by
  have he : NewtonSource811.edgeWeight v n (k2+1)=
      WeightedChannelRational811.indexRatio v (v^n) (v^k2)*NewtonSource811.edgeWeight v n k2 := by
    rw [ChannelNetwork811.edge_index_interior v n k2 hk,
      ← WeightedChannelRational811.indexRatio_at]
    unfold WeightedChannelState811.indexRatio
    ring
  have hn := node_vec_k2 v n k2 k3
  ext t
  unfold weightedChild LowerFaceState811.tail
  rw [he,negative_top_at,hn]
  fin_cases t <;>
    simp [childMatrix,Boundary13State811.tailBits,Matrix.mulVec,dotProduct,
      Fin.sum_univ_succ] <;> ring

theorem actual_child_k2 (v : K) [Ore.QGeneric v] (n k2 k3 : ℕ) (hk : k2 < n) :
    (fun t => birth1 v n (k2+1) k3 (Boundary13State811.tailBits t))=
      (childMatrix v (v^n) (v^k2) (v^k3)).mulVec
        (fun t => birth1 v n k2 k3 (Boundary13State811.tailBits t)) := by
  let W := TwistedSource811.scale v n*bornWeight v n*NewtonSource811.edgeWeight v n k3*
    TwistedChannel.term true v 0 (n+1)
  have hb (k : ℕ) (d : Fin 4) :
      birth1 v n k k3 (Boundary13State811.tailBits d)=weightedChild v W n k k3 d := by
    unfold birth1 weightedChild W
    ring
  simp_rw [hb]
  exact weighted_child_k2 v W n k2 k3 hk

def childScalar (v N Y : K) : K :=
  -Y*(v^2-1)^2*(v^2*N^2-Y)/(v*(v^2*Y-1)^2*(N^2-Y))

theorem child_scalar_binding (v N Y : K)
    (h : ThirdSourceIndex811.Regular v N 1 Y) :
    ThirdSourceIndex811.indexFactor v N Y*topMultiplier v N Y=childScalar v N Y := by
  unfold ThirdSourceIndex811.indexFactor topMultiplier childScalar
  rw [div_mul_div_comm]
  apply (div_eq_div_iff
    (mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero _ h.self) h.interior) h.mixed)
      (mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero _ h.N_ne) h.x3_ne) h.v_ne)
        (pow_ne_zero _ h.quantum)))
    (mul_ne_zero (mul_ne_zero h.v_ne (pow_ne_zero _ h.self)) h.interior)).2
  ring

def flatChildMatrix (v N Y Z : K) : Matrix (Fin 4) (Fin 4) K := fun t d =>
  childScalar v N Y*ThirdSourceIndex811.nodeFlat v N Z Y
    (Boundary13State811.tailBits t).1 (Boundary13State811.tailBits d).1*
    (if (Boundary13State811.tailBits t).2=(Boundary13State811.tailBits d).2 then 1 else 0)

theorem child_matrix_binding (v N V2 V3 : K)
    (h : ThirdSourceIndex811.Regular v N 1 (V2^2)) :
    childMatrix v N V2 V3=flatChildMatrix v N (V2^2) (V3^2) := by
  have hV2 : V2 ≠ 0 := by intro hz; apply h.x3_ne; simp [hz]
  ext t d
  unfold childMatrix flatChildMatrix
  rw [ThirdSourceIndex811.index_ratio_binding v N V2 h.v_ne h.N_ne hV2
    h.quantum h.self h.interior,child_scalar_binding v N (V2^2) h]
  rfl

theorem actual_flat_child_k2 (v : K) [Ore.QGeneric v] (n k2 k3 : ℕ) (hk : k2 < n) :
    (fun t => birth1 v n (k2+1) k3 (Boundary13State811.tailBits t))=
      (flatChildMatrix v (v^n) ((v^k2)^2) ((v^k3)^2)).mulVec
        (fun t => birth1 v n k2 k3 (Boundary13State811.tailBits t)) := by
  rw [← child_matrix_binding v (v^n) (v^k2) (v^k3)
    (by simpa only [pow_zero,one_pow] using ThirdSourceIndex811.regular_at v n 0 k2 hk)]
  exact actual_child_k2 v n k2 k3 hk

theorem actual_serialized_child_k2 (v : K) [Ore.QGeneric v] (n k2 k3 : ℕ)
    (hk : k2 < n) (t : Fin 4) :
    serializedSource44 v n (k2+1) k3 (finProdFinEquiv ((10 : Fin 11),t))=
      ∑ d : Fin 4, flatChildMatrix v (v^n) ((v^k2)^2) ((v^k3)^2) t d*
        serializedSource44 v n k2 k3 (finProdFinEquiv ((10 : Fin 11),d)) := by
  simpa [serializedSource44,source44,Matrix.mulVec,dotProduct] using
    congrFun (actual_flat_child_k2 v n k2 k3 hk) t

#print axioms negative_top_index
#print axioms negative_top_at
#print axioms node_vec_k2
#print axioms weighted_child_k2
#print axioms actual_child_k2
#print axioms child_scalar_binding
#print axioms child_matrix_binding
#print axioms actual_flat_child_k2
#print axioms actual_serialized_child_k2
end
end JonesRec.Holonomic.SecondSourceChild811

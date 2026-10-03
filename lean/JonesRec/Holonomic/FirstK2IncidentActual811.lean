import JonesRec.Holonomic.FirstK2IncidentModel811
import JonesRec.Holonomic.FirstK2SourceAction811

/-! Original scalar incident law on the actual first prefix. All natural
first indices are permitted; the scalar weight requires k2<n. -/
namespace JonesRec.Holonomic.FirstK2IncidentActual811
open QSeries FirstK2IncidentModel811 FirstK2PairAction811 FirstK2SourceAction811
open FirstK2CoefficientRecipes811 FirstK2Flux811
open scoped Matrix BigOperators
noncomputable section
variable {K : Type*} [Field K]
set_option maxHeartbeats 3000000

theorem first_matrix_pair (v N Y X : K) (x y : Fin 2 → K) :
    (firstMatrix v N Y X).mulVec (pairVector x y)=
      pairVector ((leaf v N Y X).mulVec x) ((nodeFirst v N Y X).mulVec y) := by
  funext c
  fin_cases c <;>
    simp [firstMatrix,pairVector,finProdFinEquiv,Fin.divNat,Fin.modNat,
      Matrix.mulVec,dotProduct,Fin.sum_univ_succ] <;> ring

private theorem leaf_vec_k (v : K) [Ore.QGeneric v] (n k : ℕ) :
    ChannelState811.vec (TwistedChannel.state true v n (k+1))=
      (ChannelState811.leafK true v n k).mulVec
        (ChannelState811.vec (TwistedChannel.state true v n k)) := by
  rw [TwistedChannel.state_k true v n k]
  ext i
  fin_cases i <;> simp [ChannelState811.vec,ChannelState811.leafK,ChannelState811.upper,Matrix.mulVec]

private theorem node_vec_k (v : K) [Ore.QGeneric v] (n k1 k2 : ℕ) :
    ChannelState811.vec (TwoIndexChannel.state false v n (k1+1) k2)=
      (ChannelState811.nodeK false v n k1 k2).mulVec
        (ChannelState811.vec (TwoIndexChannel.state false v n k1 k2)) := by
  rw [TwoIndexChannel.state_k false v n k1 k2]
  ext i
  fin_cases i <;> simp [ChannelState811.vec,ChannelState811.nodeK,ChannelState811.upper,Matrix.mulVec]

theorem actual_pair_k1 (v : K) [Ore.QGeneric v] (n k1 k2 : ℕ) :
    actualPair v n (k1+1) k2=
      (firstMatrix v (v^n) ((v^k2)^2) ((v^k1)^2)).mulVec (actualPair v n k1 k2) := by
  unfold actualPair
  rw [leaf_vec_k,node_vec_k,ChannelLocalRational811.leafK_at,ChannelLocalRational811.nodeK_at,
    ← leaf_binding v (v^n) (v^k1) (v^k2),← node_first_binding v (v^n) (v^k1) (v^k2)]
  exact (first_matrix_pair _ _ _ _ _ _).symm

theorem source_row_at (v : K) [Ore.QGeneric v] (n k1 k2 : ℕ) :
    sourceRow v (v^n) ((v^k2)^2) ((v^k1)^2)=actualSecondRow v n k1 k2 := by
  funext r c
  unfold sourceRow actualSecondRow bits
  rw [index_binding,node_second_binding,← ChannelLocalRational811.nodeK_at false v n k2 k1]

theorem basis_sum_dot (v N X : K) (a : Fin 13 → K) (x : Fin 4 → K) :
    dotProduct (fun c => ∑ i : Fin 13, a i*basis13 v N X i c) x=
      ∑ i : Fin 13, a i*dotProduct (basis13 v N X i) x := by
  simp only [dotProduct,Finset.sum_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro c _
  ring

theorem actual_prefix_point (v : K) [Ore.QGeneric v] (n k1 k2 : ℕ) (h2 : k2 < n) (r : Fin 2) :
    dotProduct (actualSecondRow v n k1 k2 r) (actualPair v n k1 k2)=
      (∑ i : Fin 13, coefficientMatrix v (v^n) ((v^k2)^2) r i*
        dotProduct (basis13 v (v^n) ((v^k1)^2) i) (actualPair v n k1 k2))-
      dotProduct (incidentDividedFlux v (v^n) ((v^k1)^2) ((v^k2)^2) r) (actualPair v n (k1+1) k2)-
      dotProduct (incidentFlux v (v^n) ((v^k1)^2) ((v^k2)^2) r) (actualPair v n k1 k2) := by
  have h : FirstK2ScalarGuards811.Regular v (v^n) ((v^k2)^2) ((v^k1)^2) := by
    simpa only [← pow_mul,Nat.mul_comm] using FirstK2ScalarGuards811.regular_at v n k1 k2 h2
  have he := funext (original_local_row v (v^n) ((v^k2)^2) ((v^k1)^2) h r)
  change sourceRow v (v^n) ((v^k2)^2) ((v^k1)^2) r=
    (fun c => ∑ i : Fin 13, coefficientMatrix v (v^n) ((v^k2)^2) r i*basis13 v (v^n) ((v^k1)^2) i c)+
    ((-incidentDividedFlux v (v^n) ((v^k1)^2) ((v^k2)^2) r) ᵥ*
      firstMatrix v (v^n) ((v^k2)^2) ((v^k1)^2)-incidentFlux v (v^n) ((v^k1)^2) ((v^k2)^2) r) at he
  have hd := congrArg (fun f : Fin 4 → K => dotProduct f (actualPair v n k1 k2)) he
  rw [source_row_at,add_dotProduct,sub_dotProduct,← Matrix.dotProduct_mulVec,
    neg_dotProduct,← actual_pair_k1,basis_sum_dot] at hd
  linear_combination hd

#print axioms first_matrix_pair
#print axioms actual_pair_k1
#print axioms source_row_at
#print axioms basis_sum_dot
#print axioms actual_prefix_point
end
end JonesRec.Holonomic.FirstK2IncidentActual811

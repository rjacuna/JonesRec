import JonesRec.Holonomic.FirstK2PairAction811
import JonesRec.Holonomic.FirstK2RankFour811

/-! Actual source and basis contractions for the two original first-K2
incident rows. Every thirteen-basis coordinate is a true finite integrand. -/
namespace JonesRec.Holonomic.FirstK2SourceAction811
open QSeries FirstK2PairAction811 FirstK2CoefficientRecipes811 FirstK2Lower811
open scoped Matrix BigOperators
noncomputable section
variable {K : Type*} [Field K]
set_option maxHeartbeats 2000000

abbrev bits := (finProdFinEquiv : Fin 2 × Fin 2 ≃ Fin 4).symm

def actualSecondRow (v : K) (n k1 k2 : ℕ) (r : Fin 2) (c : Fin 4) : K :=
  if (bits c).1=r then ThirdSourceIndex811.indexFactor v (v^n) ((v^k2)^2)*
    ChannelState811.nodeK false v n k2 k1 0 (bits c).2 else 0

theorem index_at (v : K) [Ore.QGeneric v] (n k2 : ℕ) (h2 : k2 < n) :
    WeightedChannelState811.indexRatio v n k2=ThirdSourceIndex811.indexFactor v (v^n) ((v^k2)^2) := by
  have h := ThirdSourceIndex811.regular_at v n 0 k2 h2
  rw [WeightedChannelRational811.indexRatio_at,
    ThirdSourceIndex811.index_ratio_binding v (v^n) (v^k2) h.v_ne h.N_ne
      (pow_ne_zero _ h.v_ne) h.quantum h.self h.interior]

theorem tail_action_at (v : K) [Ore.QGeneric v] (n k2 k3 : ℕ) (t : Fin 4) :
    tailAction v n k2 k3 t=LowerFaceState811.tail v n (k2+1) k3 (Boundary13State811.tailBits t) := by
  unfold tailAction LowerFaceState811.tail
  rw [SecondSourceChild811.node_vec_k2]
  rfl

theorem prefix_state (v : K) (n k1 k2 k3 : ℕ) (i : Fin 13) (t : Fin 4) :
    WeightedChannelState811.state v n k1 k2 k3 (Boundary13State811.coordinate i t)=
      WeightedChannelState811.scalar v n k1 k2 k3*
        actualPair v n k1 k2 (finProdFinEquiv (Boundary13State811.incident i))*
        LowerFaceState811.tail v n k2 k3 (Boundary13State811.tailBits t) := by
  simp [WeightedChannelState811.state,ChannelState811.tensor,ChannelTensorState.tensorState,
    ChannelState811.vertices,Boundary13State811.coordinate,actualPair,pairVector,
    LowerFaceState811.tail,Fin.prod_univ_succ,mul_assoc]

theorem basis_dot_pair (v N X : K) (i : Fin 13) (x : Fin 4 → K) :
    dotProduct (basis13 v N X i) x=shape13 v N X i*x (finProdFinEquiv (Boundary13State811.incident i)) := by
  classical
  simp [basis13,dotProduct,ite_mul]

theorem basis_integrand_contraction (v : K) (n k1 k2 k3 : ℕ) (i : Fin 13) (t : Fin 4) :
    WeightedChannelState811.scalar v n k1 k2 k3*
      dotProduct (basis13 v (v^n) ((v^k1)^2) i) (actualPair v n k1 k2)*tailAction v n k2 k3 t=
    ∑ d : Fin 4, tailMatrix v n k2 k3 t d*
      (shape13 v (v^n) ((v^k1)^2) i*
        WeightedChannelState811.state v n k1 k2 k3 (Boundary13State811.coordinate i d)) := by
  rw [basis_dot_pair]
  have ht : tailAction v n k2 k3 t=∑ d : Fin 4, tailMatrix v n k2 k3 t d*
      LowerFaceState811.tail v n k2 k3 (Boundary13State811.tailBits d) :=
    lower_tail_action v n k2 k3 t
  rw [ht,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro d _
  rw [prefix_state]
  ring

theorem source_dot_pair (v : K) [Ore.QGeneric v] (n k1 k2 : ℕ) (r : Fin 2) :
    dotProduct (actualSecondRow v n k1 k2 r) (actualPair v n k1 k2)=
      ThirdSourceIndex811.indexFactor v (v^n) ((v^k2)^2)*
        ChannelState811.vec (TwistedChannel.state true v n k1) r*
        ChannelState811.vec (TwoIndexChannel.state false v n k1 (k2+1)) 0 := by
  rw [TwoIndexChannel.state_l false v n k1 k2]
  fin_cases r <;>
    simp [actualSecondRow,actualPair,pairVector,bits,finProdFinEquiv,Fin.divNat,Fin.modNat,
      dotProduct,Matrix.mulVec,Fin.sum_univ_succ,ChannelState811.vec,ChannelState811.nodeK,ChannelState811.upper] <;> ring

theorem actual_source_integrand (v : K) [Ore.QGeneric v] (n k1 k2 k3 : ℕ) (h2 : k2 < n)
    (r : Fin 2) (t : Fin 4) :
    WeightedChannelState811.state v n k1 (k2+1) k3
      (Boundary13State811.coordinate (selectedOriginalIncident r) t)=
    WeightedChannelState811.scalar v n k1 k2 k3*
      dotProduct (actualSecondRow v n k1 k2 r) (actualPair v n k1 k2)*tailAction v n k2 k3 t := by
  rw [prefix_state,WeightedChannelState811.scalar_k2 v n k1 k2 k3 h2,index_at v n k2 h2,
    source_dot_pair,tail_action_at]
  fin_cases r <;>
    simp [actualPair,pairVector,selectedOriginalIncident,Boundary13State811.incident,mul_assoc] <;> ring

#print axioms index_at
#print axioms tail_action_at
#print axioms prefix_state
#print axioms basis_dot_pair
#print axioms basis_integrand_contraction
#print axioms source_dot_pair
#print axioms actual_source_integrand
end
end JonesRec.Holonomic.FirstK2SourceAction811

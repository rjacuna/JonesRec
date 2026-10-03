import JonesRec.Holonomic.FirstK2TensorFlux811

/-! Actual four-coordinate first incident state and its contraction against
both literal flux rows. The first transport includes its actual endpoint. -/
namespace JonesRec.Holonomic.FirstK2PairAction811
open QSeries FirstK2Flux811 FirstK2TensorFlux811
open scoped Matrix BigOperators
noncomputable section
variable {K : Type*} [Field K]
set_option maxHeartbeats 2000000

def pairVector (x y : Fin 2 → K) : Fin 4 → K :=
  fun c => x ((finProdFinEquiv : Fin 2 × Fin 2 ≃ Fin 4).symm c).1*y ((finProdFinEquiv : Fin 2 × Fin 2 ≃ Fin 4).symm c).2

def actualPair (v : K) (n k1 k2 : ℕ) : Fin 4 → K :=
  pairVector (ChannelState811.vec (TwistedChannel.state true v n k1))
    (ChannelState811.vec (TwoIndexChannel.state false v n k1 k2))

def tailAction (v : K) (n k2 k3 : ℕ) (t : Fin 4) : K :=
  dotProduct (ThirdSourceIndex811.nodeFlat v (v^n) ((v^k3)^2) ((v^k2)^2)
    (Boundary13State811.tailBits t).1)
    (ChannelState811.vec (TwoIndexChannel.state true v n k2 k3))*
    ChannelState811.vec (TwistedChannel.state false v n k3) (Boundary13State811.tailBits t).2

theorem flux_dot_pair (v N X Y : K) (r : Fin 2) (x y : Fin 2 → K) :
    dotProduct (incidentFlux v N X Y r) (pairVector x y)=
      x r*dotProduct (nodeFlux v N X Y r) y := by
  fin_cases r <;>
    simp [incidentFlux,nodeFlux,pairVector,dotProduct,Fin.sum_univ_succ,finProdFinEquiv,Fin.divNat,Fin.modNat] <;> ring

theorem divided_dot_pair (v N X Y : K) (r : Fin 2) (x y : Fin 2 → K) :
    dotProduct (incidentDividedFlux v N X Y r) (pairVector x y)=
      x r*dotProduct (nodeDividedFlux v N X Y r) y := by
  fin_cases r <;>
    simp [incidentDividedFlux,nodeDividedFlux,pairVector,dotProduct,Fin.sum_univ_succ,finProdFinEquiv,Fin.divNat,Fin.modNat] <;> ring

theorem actual_flux_pair (v : K) (n k1 k2 k3 : ℕ) (r : Fin 2) (t : Fin 4) :
    actualFlux v n k1 k2 k3 r t=
      WeightedChannelState811.scalar v n k1 k2 k3*
        dotProduct (incidentFlux v (v^n) ((v^k1)^2) ((v^k2)^2) r) (actualPair v n k1 k2)*
        tailAction v n k2 k3 t := by
  rw [actual_flux_factor]
  unfold actualPair tailAction
  rw [flux_dot_pair]
  ring

theorem actual_divided_pair (v : K) (n k1 l k2 k3 : ℕ) (w : K) (r : Fin 2) (t : Fin 4) :
    dotProduct (physicalDividedFlux v (v^n) ((v^k1)^2) ((v^k2)^2) ((v^k3)^2) r t)
      (fun c => w*ChannelState811.tensor v n l k2 k3 c)=
      w*dotProduct (incidentDividedFlux v (v^n) ((v^k1)^2) ((v^k2)^2) r)
        (actualPair v n l k2)*tailAction v n k2 k3 t := by
  rw [divided_paired]
  unfold actualPair tailAction
  rw [divided_dot_pair]
  have hh := paired_dot_factor
    (ChannelState811.vec (TwistedChannel.state true v n l))
    (ChannelState811.vec (TwoIndexChannel.state false v n l k2))
    (ChannelState811.vec (TwoIndexChannel.state true v n k2 k3))
    (ChannelState811.vec (TwistedChannel.state false v n k3)) w r
    (nodeDividedFlux v (v^n) ((v^k1)^2) ((v^k2)^2) r)
    (ThirdSourceIndex811.nodeFlat v (v^n) ((v^k3)^2) ((v^k2)^2)) t
  simpa only [ChannelState811.tensor,ChannelState811.vertices,mul_assoc] using hh

theorem weighted_unweighted_k1 (v : K) [Ore.QGeneric v] (n k1 k2 k3 : ℕ) :
    (ChannelTensorState.tensorMatrix (ChannelState811.matricesK1 v n k1 k2 k3)).mulVec
      (WeightedChannelState811.state v n k1 k2 k3)=
      fun c => WeightedChannelState811.scalar v n k1 k2 k3*
        ChannelState811.tensor v n (k1+1) k2 k3 c := by
  funext c
  rw [ChannelState811.tensor_k1]
  simp only [Matrix.mulVec,dotProduct,WeightedChannelState811.state,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro d _
  ring

theorem actual_difference_pair (v : K) [Ore.QGeneric v] (n k1 k2 k3 : ℕ)
    (r : Fin 2) (t : Fin 4) :
    dotProduct (actualDifferenceRow v n k1 k2 k3 r t) (WeightedChannelState811.state v n k1 k2 k3)=
      WeightedChannelState811.scalar v n k1 k2 k3*
        (-dotProduct (incidentDividedFlux v (v^n) ((v^k1)^2) ((v^k2)^2) r)
          (actualPair v n (k1+1) k2)-
         dotProduct (incidentFlux v (v^n) ((v^k1)^2) ((v^k2)^2) r) (actualPair v n k1 k2))*
        tailAction v n k2 k3 t := by
  unfold actualDifferenceRow
  rw [sub_dotProduct,← Matrix.dotProduct_mulVec,weighted_unweighted_k1,neg_dotProduct,
    actual_divided_pair]
  change -(_*_*_)-actualFlux v n k1 k2 k3 r t= _
  rw [actual_flux_pair]
  ring

#print axioms flux_dot_pair
#print axioms divided_dot_pair
#print axioms actual_flux_pair
#print axioms actual_divided_pair
#print axioms weighted_unweighted_k1
#print axioms actual_difference_pair
end
end JonesRec.Holonomic.FirstK2PairAction811

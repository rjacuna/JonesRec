import JonesRec.Holonomic.ChannelNetwork811Support
import JonesRec.Holonomic.ChannelTensorState
import JonesRec.QSeries.TwistedChannelForward

/-! Actual sixteen-coordinate vertex source and local transports. -/
namespace JonesRec.Holonomic.ChannelState811
open QSeries
open scoped Matrix
noncomputable section
variable {K : Type*} [Field K]
set_option maxHeartbeats 2000000
def vec (p : K × K) : Fin 2 → K := ![p.1,p.2]
def upper (a b c : K) : Matrix (Fin 2) (Fin 2) K := !![a,b;0,c]
private theorem vec_upper (p : K × K) (a b c : K) :
    vec (a*p.1+b*p.2,c*p.2) = (upper a b c).mulVec (vec p) := by
  ext i
  fin_cases i <;> simp [vec,upper,Matrix.mulVec]
def leafK (positive : Bool) (v : K) (n k : ℕ) : Matrix (Fin 2) (Fin 2) K :=
  upper (-TwistedChannel.b0 positive v (v^k)/TwistedChannel.b1 positive v (v^k))
    (TwistedChannel.chartTop positive v k (n+1)/TwistedChannel.b1 positive v (v^k))
    (qn v ((n : ℤ)+1+k+1)*qn v ((n : ℤ)+1-k))
def leafN (positive : Bool) (v : K) (n k : ℕ) : Matrix (Fin 2) (Fin 2) K :=
  upper 1 1 (TwistedChannel.upperRatio positive v k (n+1))
private theorem leaf_k (p : Bool) (v : K) [Ore.QGeneric v] (n k : ℕ)  :
    vec (TwistedChannel.state p v n (k+1)) =
      (leafK p v n k).mulVec (vec (TwistedChannel.state p v n k)) := by
  rw [TwistedChannel.state_k p v n k ]
  exact vec_upper _ _ _ _
private theorem leaf_n (p : Bool) (v : K) [Ore.QGeneric v] (n k : ℕ) (hk : k ≤ n+1) :
    vec (TwistedChannel.state p v (n+1) k) =
      (leafN p v n k).mulVec (vec (TwistedChannel.state p v n k)) := by
  rw [TwistedChannel.state_n p v n k hk]
  simpa only [one_mul,leafN] using vec_upper (TwistedChannel.state p v n k) 1 1 _
def nodeK (positive : Bool) (v : K) (n k l : ℕ) : Matrix (Fin 2) (Fin 2) K :=
  upper (-TwoIndexChannel.b0 positive v (v^k) (v^l)/TwoIndexChannel.b1 positive v (v^k) (v^l))
    (TwoIndexChannel.chartTop positive v k l (n+1)/TwoIndexChannel.b1 positive v (v^k) (v^l))
    (qn v ((n : ℤ)+1+k+1)*qn v ((n : ℤ)+1-k))
def nodeN (positive : Bool) (v : K) (n k l : ℕ) : Matrix (Fin 2) (Fin 2) K :=
  upper 1 1 (TwoIndexChannel.upperRatio positive v k l (n+1))
private theorem node_k (p : Bool) (v : K) [Ore.QGeneric v] (n k l : ℕ)  :
    vec (TwoIndexChannel.state p v n (k+1) l) =
      (nodeK p v n k l).mulVec (vec (TwoIndexChannel.state p v n k l)) := by
  rw [TwoIndexChannel.state_k p v n k l ]
  exact vec_upper _ _ _ _
private theorem node_l (p : Bool) (v : K) [Ore.QGeneric v] (n k l : ℕ)  :
    vec (TwoIndexChannel.state p v n k (l+1)) =
      (nodeK p v n l k).mulVec (vec (TwoIndexChannel.state p v n k l)) := by
  rw [TwoIndexChannel.state_l p v n k l ]
  exact vec_upper _ _ _ _
private theorem node_n (p : Bool) (v : K) [Ore.QGeneric v] (n k l : ℕ) (hk : k ≤ n+1) (hl : l ≤ n+1) :
    vec (TwoIndexChannel.state p v (n+1) k l) =
      (nodeN p v n k l).mulVec (vec (TwoIndexChannel.state p v n k l)) := by
  rw [TwoIndexChannel.state_n p v n k l hk hl]
  simpa only [one_mul,nodeN] using vec_upper (TwoIndexChannel.state p v n k l) 1 1 _
def vertices (v : K) (n k1 k2 k3 : ℕ) : Fin 4 → Fin 2 → K :=
  ![vec (TwistedChannel.state true v n k1),
    vec (TwoIndexChannel.state false v n k1 k2),
    vec (TwoIndexChannel.state true v n k2 k3),
    vec (TwistedChannel.state false v n k3)]
def tensor (v : K) (n k1 k2 k3 : ℕ) : (Fin 4 → Fin 2) → K :=
  ChannelTensorState.tensorState (vertices v n k1 k2 k3)
def matricesK1 (v : K) (n k1 k2 _k3 : ℕ) : Fin 4 → Matrix (Fin 2) (Fin 2) K :=
  ![leafK true v n k1,nodeK false v n k1 k2,1,1]
theorem tensor_k1 (v : K) [Ore.QGeneric v] (n k1 k2 k3 : ℕ)  :
    tensor v n (k1+1) k2 k3 =
      (ChannelTensorState.tensorMatrix (matricesK1 v n k1 k2 k3)).mulVec (tensor v n k1 k2 k3) := by
  funext c
  apply ChannelTensorState.four_binary_transport (matricesK1 v n k1 k2 k3)
    (vertices v n k1 k2 k3) (vertices v n (k1+1) k2 k3) _ c
  intro i d
  change _ = ((matricesK1 v n k1 k2 k3 i).mulVec (vertices v n k1 k2 k3 i)) d
  fin_cases i <;> simp [vertices,matricesK1,leaf_k,node_k]
def matricesK2 (v : K) (n k1 k2 k3 : ℕ) : Fin 4 → Matrix (Fin 2) (Fin 2) K :=
  ![1,nodeK false v n k2 k1,nodeK true v n k2 k3,1]
theorem tensor_k2 (v : K) [Ore.QGeneric v] (n k1 k2 k3 : ℕ)  :
    tensor v n k1 (k2+1) k3 =
      (ChannelTensorState.tensorMatrix (matricesK2 v n k1 k2 k3)).mulVec (tensor v n k1 k2 k3) := by
  funext c
  apply ChannelTensorState.four_binary_transport (matricesK2 v n k1 k2 k3)
    (vertices v n k1 k2 k3) (vertices v n k1 (k2+1) k3) _ c
  intro i d
  change _ = ((matricesK2 v n k1 k2 k3 i).mulVec (vertices v n k1 k2 k3 i)) d
  fin_cases i <;> simp [vertices,matricesK2,node_k,node_l]
def matricesK3 (v : K) (n _k1 k2 k3 : ℕ) : Fin 4 → Matrix (Fin 2) (Fin 2) K :=
  ![1,1,nodeK true v n k3 k2,leafK false v n k3]
theorem tensor_k3 (v : K) [Ore.QGeneric v] (n k1 k2 k3 : ℕ)  :
    tensor v n k1 k2 (k3+1) =
      (ChannelTensorState.tensorMatrix (matricesK3 v n k1 k2 k3)).mulVec (tensor v n k1 k2 k3) := by
  funext c
  apply ChannelTensorState.four_binary_transport (matricesK3 v n k1 k2 k3)
    (vertices v n k1 k2 k3) (vertices v n k1 k2 (k3+1)) _ c
  intro i d
  change _ = ((matricesK3 v n k1 k2 k3 i).mulVec (vertices v n k1 k2 k3 i)) d
  fin_cases i <;> simp [vertices,matricesK3,leaf_k,node_l]
def matricesN (v : K) (n k1 k2 k3 : ℕ) : Fin 4 → Matrix (Fin 2) (Fin 2) K :=
  ![leafN true v n k1,nodeN false v n k1 k2,nodeN true v n k2 k3,leafN false v n k3]
theorem tensor_n (v : K) [Ore.QGeneric v] (n k1 k2 k3 : ℕ) (h1 : k1 ≤ n+1) (h2 : k2 ≤ n+1) (h3 : k3 ≤ n+1) :
    tensor v (n+1) k1 k2 k3 =
      (ChannelTensorState.tensorMatrix (matricesN v n k1 k2 k3)).mulVec (tensor v n k1 k2 k3) := by
  funext c
  apply ChannelTensorState.four_binary_transport (matricesN v n k1 k2 k3)
    (vertices v n k1 k2 k3) (vertices v (n+1) k1 k2 k3) _ c
  intro i d
  change _ = ((matricesN v n k1 k2 k3 i).mulVec (vertices v n k1 k2 k3 i)) d
  fin_cases i <;> simp [vertices,matricesN,leaf_n,node_n,h1,h2,h3]
theorem readout (v : K) (n k1 k2 k3 : ℕ) :
    NewtonSource811.edgeWeight v n k1*NewtonSource811.edgeWeight v n k2*
      NewtonSource811.edgeWeight v n k3*tensor v n k1 k2 k3 (fun _ => 0) =
      ChannelNetwork811.term v n k1 k2 k3 := by
  simp [tensor,ChannelTensorState.tensorState,vertices,Fin.prod_univ_succ,
    vec,TwistedChannel.state,TwoIndexChannel.state,ChannelNetwork811.term]
  ring
end
#print axioms tensor_k1
#print axioms tensor_k2
#print axioms tensor_k3
#print axioms tensor_n
#print axioms readout
end JonesRec.Holonomic.ChannelState811

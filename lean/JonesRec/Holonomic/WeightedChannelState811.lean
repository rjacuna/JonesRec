import JonesRec.Holonomic.ChannelEdge811
import JonesRec.Holonomic.ChannelState811

/-! Scalar-weighted actual vertex-state transports. Incident-index shifts retain
strict interior bounds; color shifts retain the common source box. -/
namespace JonesRec.Holonomic.WeightedChannelState811
open QSeries
noncomputable section
variable {K : Type*} [Field K]
set_option maxHeartbeats 2000000
abbrev Coordinate := Fin 4 → Fin 2

def scalar (v : K) (n k1 k2 k3 : ℕ) : K :=
  TwistedSource811.scale v n*NewtonSource811.edgeWeight v n k1*
    NewtonSource811.edgeWeight v n k2*NewtonSource811.edgeWeight v n k3

def state (v : K) (n k1 k2 k3 : ℕ) (c : Coordinate) : K :=
  scalar v n k1 k2 k3*ChannelState811.tensor v n k1 k2 k3 c

def indexRatio (v : K) (n k : ℕ) : K :=
  -1/(qn v ((k : ℤ)+1)^2*qn v ((n : ℤ)-k)*qn v ((n : ℤ)+k+2))
def edgeColorRatio (v : K) (n k : ℕ) : K :=
  qn v ((n : ℤ)+1-k)/qn v ((n : ℤ)+k+2)
def colorRatio (v : K) (n k1 k2 k3 : ℕ) : K :=
  (v^(-((4 : ℤ)*n+6))*qn v ((n : ℤ)+1)/qn v ((n : ℤ)+2))*
    edgeColorRatio v n k1*edgeColorRatio v n k2*edgeColorRatio v n k3

private theorem weighted_transport {ι : Type*} [Fintype ι]
    (M : Matrix ι ι K) (s t : ι → K) (w w' r : K)
    (ht : t=M.mulVec s) (hw : w'=r*w) :
    (fun c => w'*t c) = Matrix.mulVec (fun c d => r*M c d) (fun d => w*s d) := by
  subst t w'
  funext c
  simp only [Matrix.mulVec,dotProduct,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro d _
  ring
def matrixK1 (v : K) (n k1 k2 k3 : ℕ) : Matrix Coordinate Coordinate K :=
  fun c d => indexRatio v n k1*ChannelTensorState.tensorMatrix (ChannelState811.matricesK1 v n k1 k2 k3) c d

theorem scalar_k1 (v : K) [Ore.QGeneric v] (n k1 k2 k3 : ℕ) (h : k1 < n) :
    scalar v n (k1+1) k2 k3 = indexRatio v n k1*scalar v n k1 k2 k3 := by
  unfold scalar
  rw [ChannelNetwork811.edge_index_interior v n k1 h]
  unfold indexRatio
  ring
theorem state_k1 (v : K) [Ore.QGeneric v] (n k1 k2 k3 : ℕ) (h : k1 < n) :
    state v n (k1+1) k2 k3 = (matrixK1 v n k1 k2 k3).mulVec (state v n k1 k2 k3) := by
  apply weighted_transport (ChannelTensorState.tensorMatrix (ChannelState811.matricesK1 v n k1 k2 k3))
    (ChannelState811.tensor v n k1 k2 k3) (ChannelState811.tensor v n (k1+1) k2 k3)
    (scalar v n k1 k2 k3) (scalar v n (k1+1) k2 k3) (indexRatio v n k1)
  · exact ChannelState811.tensor_k1 v n k1 k2 k3
  · exact scalar_k1 v n k1 k2 k3 h
def matrixK2 (v : K) (n k1 k2 k3 : ℕ) : Matrix Coordinate Coordinate K :=
  fun c d => indexRatio v n k2*ChannelTensorState.tensorMatrix (ChannelState811.matricesK2 v n k1 k2 k3) c d

theorem scalar_k2 (v : K) [Ore.QGeneric v] (n k1 k2 k3 : ℕ) (h : k2 < n) :
    scalar v n k1 (k2+1) k3 = indexRatio v n k2*scalar v n k1 k2 k3 := by
  unfold scalar
  rw [ChannelNetwork811.edge_index_interior v n k2 h]
  unfold indexRatio
  ring
theorem state_k2 (v : K) [Ore.QGeneric v] (n k1 k2 k3 : ℕ) (h : k2 < n) :
    state v n k1 (k2+1) k3 = (matrixK2 v n k1 k2 k3).mulVec (state v n k1 k2 k3) := by
  apply weighted_transport (ChannelTensorState.tensorMatrix (ChannelState811.matricesK2 v n k1 k2 k3))
    (ChannelState811.tensor v n k1 k2 k3) (ChannelState811.tensor v n k1 (k2+1) k3)
    (scalar v n k1 k2 k3) (scalar v n k1 (k2+1) k3) (indexRatio v n k2)
  · exact ChannelState811.tensor_k2 v n k1 k2 k3
  · exact scalar_k2 v n k1 k2 k3 h
def matrixK3 (v : K) (n k1 k2 k3 : ℕ) : Matrix Coordinate Coordinate K :=
  fun c d => indexRatio v n k3*ChannelTensorState.tensorMatrix (ChannelState811.matricesK3 v n k1 k2 k3) c d

theorem scalar_k3 (v : K) [Ore.QGeneric v] (n k1 k2 k3 : ℕ) (h : k3 < n) :
    scalar v n k1 k2 (k3+1) = indexRatio v n k3*scalar v n k1 k2 k3 := by
  unfold scalar
  rw [ChannelNetwork811.edge_index_interior v n k3 h]
  unfold indexRatio
  ring
theorem state_k3 (v : K) [Ore.QGeneric v] (n k1 k2 k3 : ℕ) (h : k3 < n) :
    state v n k1 k2 (k3+1) = (matrixK3 v n k1 k2 k3).mulVec (state v n k1 k2 k3) := by
  apply weighted_transport (ChannelTensorState.tensorMatrix (ChannelState811.matricesK3 v n k1 k2 k3))
    (ChannelState811.tensor v n k1 k2 k3) (ChannelState811.tensor v n k1 k2 (k3+1))
    (scalar v n k1 k2 k3) (scalar v n k1 k2 (k3+1)) (indexRatio v n k3)
  · exact ChannelState811.tensor_k3 v n k1 k2 k3
  · exact scalar_k3 v n k1 k2 k3 h
def matrixN (v : K) (n k1 k2 k3 : ℕ) : Matrix Coordinate Coordinate K :=
  fun c d => colorRatio v n k1 k2 k3*ChannelTensorState.tensorMatrix (ChannelState811.matricesN v n k1 k2 k3) c d

theorem scalar_n (v : K) [Ore.QGeneric v] (n k1 k2 k3 : ℕ) (h1 : k1 ≤ n) (h2 : k2 ≤ n) (h3 : k3 ≤ n) :
    scalar v (n+1) k1 k2 k3 = colorRatio v n k1 k2 k3*scalar v n k1 k2 k3 := by
  unfold scalar
  rw [ChannelNetwork811.scale_color,
    ChannelNetwork811.edge_color v n k1 h1,ChannelNetwork811.edge_color v n k2 h2,
    ChannelNetwork811.edge_color v n k3 h3]
  unfold colorRatio edgeColorRatio
  ring
theorem state_n (v : K) [Ore.QGeneric v] (n k1 k2 k3 : ℕ) (h1 : k1 ≤ n) (h2 : k2 ≤ n) (h3 : k3 ≤ n) :
    state v (n+1) k1 k2 k3 = (matrixN v n k1 k2 k3).mulVec (state v n k1 k2 k3) := by
  apply weighted_transport (ChannelTensorState.tensorMatrix (ChannelState811.matricesN v n k1 k2 k3))
    (ChannelState811.tensor v n k1 k2 k3) (ChannelState811.tensor v (n+1) k1 k2 k3)
    (scalar v n k1 k2 k3) (scalar v (n+1) k1 k2 k3) (colorRatio v n k1 k2 k3)
  · exact ChannelState811.tensor_n v n k1 k2 k3 (by omega) (by omega) (by omega)
  · exact scalar_n v n k1 k2 k3 h1 h2 h3
theorem readout (v : K) (n k1 k2 k3 : ℕ) :
    state v n k1 k2 k3 (fun _ => 0) =
      TwistedSource811.scale v n*ChannelNetwork811.term v n k1 k2 k3 := by
  rw [← ChannelState811.readout v n k1 k2 k3]
  unfold state scalar
  ring
end
#print axioms state_k1
#print axioms state_k2
#print axioms state_k3
#print axioms state_n
#print axioms readout
end JonesRec.Holonomic.WeightedChannelState811

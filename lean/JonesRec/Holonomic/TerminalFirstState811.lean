import JonesRec.Holonomic.SelectedThirdRow3Faces811
import JonesRec.Holonomic.FirstK2PairAction811

/-! Actual first-axis sources for the two terminal constraints. The retained
terminal16 is the true finite first source8 tensored with both last-channel
states. The eighth coordinate is the genuine born1 child. The unweighted
first-pair transport is proved at every natural index, including the old
upper endpoint; no weighted connection at its scalar pole is evaluated. -/
namespace JonesRec.Holonomic.TerminalFirstState811
open QSeries QSeries.RacahNewton ThirdEndpointSource811
open FirstK2PairAction811 FirstK2SourceAction811 SecondSourceDirectVolume811
open SecondSourceTerminalPoint811 SecondSourceTerminalSource811
open scoped Matrix BigOperators
noncomputable section
variable {K : Type*} [Field K]
set_option maxHeartbeats 2000000

abbrev pairBits := (finProdFinEquiv : Fin 2 × Fin 2 ≃ Fin 4).symm

def unweightedMatrix4 (v : K) (n k : ℕ) : Matrix (Fin 4) (Fin 4) K := fun c d =>
  ChannelState811.leafK true v n k (pairBits c).1 (pairBits d).1*
    ChannelState811.nodeK false v n k n (pairBits c).2 (pairBits d).2

private theorem pair_matrix_action (A B : Matrix (Fin 2) (Fin 2) K) (x y : Fin 2 → K) :
    pairVector (A.mulVec x) (B.mulVec y)=
      Matrix.mulVec (fun c d => A (pairBits c).1 (pairBits d).1*B (pairBits c).2 (pairBits d).2)
        (pairVector x y) := by
  ext c
  fin_cases c <;> simp [pairVector,pairBits,finProdFinEquiv,Fin.divNat,Fin.modNat,
    Matrix.mulVec,dotProduct,Fin.sum_univ_succ] <;> ring

private theorem leaf_vec_k (v : K) [Ore.QGeneric v] (n k : ℕ) :
    ChannelState811.vec (TwistedChannel.state true v n (k+1))=
      (ChannelState811.leafK true v n k).mulVec (ChannelState811.vec (TwistedChannel.state true v n k)) := by
  rw [TwistedChannel.state_k true v n k]
  ext a
  fin_cases a <;> simp [ChannelState811.vec,ChannelState811.leafK,
    ChannelState811.upper,Matrix.mulVec,Fin.sum_univ_succ]

private theorem node_vec_k (v : K) [Ore.QGeneric v] (n k : ℕ) :
    ChannelState811.vec (TwoIndexChannel.state false v n (k+1) n)=
      (ChannelState811.nodeK false v n k n).mulVec
        (ChannelState811.vec (TwoIndexChannel.state false v n k n)) := by
  rw [TwoIndexChannel.state_k false v n k n]
  ext a
  fin_cases a <;> simp [ChannelState811.vec,ChannelState811.nodeK,
    ChannelState811.upper,Matrix.mulVec,Fin.sum_univ_succ]

theorem actual_pair_k1 (v : K) [Ore.QGeneric v] (n k : ℕ) :
    actualPair v n (k+1) n=(unweightedMatrix4 v n k).mulVec (actualPair v n k n) := by
  unfold actualPair
  rw [leaf_vec_k,node_vec_k]
  exact pair_matrix_action _ _ _ _

def firstState2 (v : K) (n k : ℕ) (a : Fin 2) : K :=
  NewtonSource811.edgeWeight v n k*ChannelState811.vec (TwistedChannel.state true v n k) a*
    TwoIndexChannel.source false v n k n

def negativeEmbedding (v N X : K) : Matrix (Fin 4) (Fin 2) K := fun c a =>
  if (pairBits c).1=a then (![1,negativeRatio v N X] : Fin 2 → K) (pairBits c).2 else 0

theorem actual_negative_embedding (v : K) [Ore.QGeneric v] (n k : ℕ) (hk : k≤n) :
    (fun c => NewtonSource811.edgeWeight v n k*actualPair v n k n c)=
      (negativeEmbedding v (v^n) ((v^k)^2)).mulVec (firstState2 v n k) := by
  unfold actualPair
  rw [actual_negative_terminal v n k hk]
  ext c
  fin_cases c <;> simp [negativeEmbedding,firstState2,pairVector,pairBits,
    finProdFinEquiv,Fin.divNat,Fin.modNat,Matrix.mulVec,dotProduct,Fin.sum_univ_succ] <;> ring

def retainedVolume : Fin 7 → Fin 10 := ![0,1,2,4,5,6,7]
def firstVolume (v : K) (n : ℕ) (a : Fin 7) : K :=
  ∑ k ∈ Finset.range (n+1), NewtonSource811.edgeWeight v n k*
    actualIncident v n k n (retainedVolume a)
def firstChild (v : K) (n : ℕ) : K := BirthStratumPrimitive811.child v 1 n n
def firstSource8 (v : K) (n : ℕ) (a : Fin 8) : K :=
  if h : a.val < 7 then firstVolume v n ⟨a.val,h⟩ else firstChild v n

def outside (v : K) (n k3 : ℕ) (d : Fin 2) : K :=
  TwistedSource811.scale v n*NewtonSource811.edgeWeight v n n*NewtonSource811.edgeWeight v n k3*
    LowerFaceState811.tail v n n k3 (0,d)

theorem actual_terminal_summand (v : K) (n k k3 : ℕ) (i : Fin 10) (d : Fin 2) :
    originalShape v (v^n) ((v^k)^2) i*
      WeightedChannelState811.state v n k n k3
        (Boundary13State811.coordinate (originalIncident i) (closedTail d))=
    outside v n k3 d*(NewtonSource811.edgeWeight v n k*actualIncident v n k n i) := by
  rw [prefix_state]
  unfold outside WeightedChannelState811.scalar actualIncident incidentValues
  simp only [actualPair,pairVector,Equiv.symm_apply_apply]
  fin_cases d <;> simp [closedTail,Boundary13State811.tailBits] <;> ring

theorem actual_terminal_volume (v : K) (n k3 : ℕ) (a : Fin 7) (d : Fin 2) :
    source44Volume v n n k3 (retainedVolume a) (closedTail d)=
      outside v n k3 d*firstVolume v n a := by
  unfold source44Volume firstVolume
  simp only [actual_terminal_summand,Finset.mul_sum]

theorem actual_terminal_child (v : K) (n k3 : ℕ) (d : Fin 2) :
    RankFourPrimitive811.birth1 v n n k3 (Boundary13State811.tailBits (closedTail d))=
      outside v n k3 d*firstChild v n := by
  unfold RankFourPrimitive811.birth1 outside firstChild BirthStratumPrimitive811.child
  fin_cases d <;> simp [closedTail,Boundary13State811.tailBits] <;> ring

theorem actual_terminal_source16 (v : K) (n k3 : ℕ) (a : Fin 8) (d : Fin 2) :
    terminalSource16 v n k3 (a,d)=outside v n k3 d*firstSource8 v n a := by
  fin_cases a
  · exact actual_terminal_volume v n k3 0 d
  · exact actual_terminal_volume v n k3 1 d
  · exact actual_terminal_volume v n k3 2 d
  · exact actual_terminal_volume v n k3 3 d
  · exact actual_terminal_volume v n k3 4 d
  · exact actual_terminal_volume v n k3 5 d
  · exact actual_terminal_volume v n k3 6 d
  · exact actual_terminal_child v n k3 d

theorem actual_serialized_terminal_source16 (v : K) (n k3 : ℕ) (a : Fin 16) :
    serializedTerminalSource16 v n k3 a=
      outside v n k3 ((finProdFinEquiv : Fin 8 × Fin 2 ≃ Fin 16).symm a).2*
        firstSource8 v n ((finProdFinEquiv : Fin 8 × Fin 2 ≃ Fin 16).symm a).1 :=
  actual_terminal_source16 v n k3 _ _

#print axioms actual_pair_k1
#print axioms actual_negative_embedding
#print axioms actual_terminal_summand
#print axioms actual_terminal_volume
#print axioms actual_terminal_child
#print axioms actual_terminal_source16
#print axioms actual_serialized_terminal_source16
end
end JonesRec.Holonomic.TerminalFirstState811

import JonesRec.Holonomic.ThirdEndpointSource811

/-! Independent source proof for lower-face double-box swap relations.
At k3=0 the two positive channels agree, and the negative two-index
channel is symmetric. Real equal finite boxes, including both endpoints,
therefore give the symmetry; no sampled zero or Ann premise is used. -/
namespace JonesRec.Holonomic.LowerDoubleBoxSymmetry811
open QSeries
open scoped Matrix BigOperators
noncomputable section
variable {K : Type*} [Field K]

theorem node_state_symm (positive : Bool) (v : K) (n k l : ℕ) :
    TwoIndexChannel.state positive v n k l = TwoIndexChannel.state positive v n l k := by
  apply Prod.ext
  · exact TwoIndexChannel.source_symm positive v n k l
  · exact TwoIndexChannel.term_symm positive v k l (n+1)

/-- Exchange the two actual incident indices and their positive-channel
bits. This keeps the negative bit and last-channel bit unchanged. -/
theorem actual_state_swap (v : K) [Ore.QGeneric v] (n k1 k2 : ℕ)
    (a b c d : Fin 2) :
    WeightedChannelState811.state v n k1 k2 0 ![a,b,c,d]=
      WeightedChannelState811.state v n k2 k1 0 ![c,b,a,d] := by
  unfold WeightedChannelState811.state WeightedChannelState811.scalar
    ChannelState811.tensor ChannelTensorState.tensorState ChannelState811.vertices
  simp only [Fin.prod_univ_succ,Matrix.cons_val_zero,
    Matrix.cons_val_succ,Fin.prod_univ_zero,mul_one]
  rw [ChannelBoundary811.positive_state_face v n k2,
    ChannelBoundary811.positive_state_face v n k1,node_state_symm false v n k1 k2]
  ring

def doubleMoment (v : K) (n : ℕ) (w1 w2 : ℕ → K) (a b c d : Fin 2) : K :=
  ∑ k2 ∈ Finset.range (n+1), ∑ k1 ∈ Finset.range (n+1),
    w1 k1*w2 k2*WeightedChannelState811.state v n k1 k2 0 ![a,b,c,d]

/-- Arbitrary coefficient weights may be swapped with their incident index.
All endpoint terms are retained by finite-sum commutation. -/
theorem actual_double_moment_swap (v : K) [Ore.QGeneric v] (n : ℕ)
    (w1 w2 : ℕ → K) (a b c d : Fin 2) :
    doubleMoment v n w1 w2 a b c d=doubleMoment v n w2 w1 c b a d := by
  unfold doubleMoment
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k1 _
  apply Finset.sum_congr rfl
  intro k2 _
  rw [actual_state_swap]
  ring

/-- Bind the double moment to the genuine original source44 volume.
The true child coordinates are not treated as volume terms. -/
theorem actual_volume_moment (v : K) (n : ℕ) (w : ℕ → K)
    (i : Fin 10) (t : Fin 4) :
    (∑ k2 ∈ Finset.range (n+1), w k2*
      ThirdEndpointSource811.source44Volume v n k2 0 i t)=
      doubleMoment v n
        (fun k1 => ThirdEndpointSource811.originalShape v (v^n) ((v^k1)^2) i) w
        (Boundary13State811.incident (ThirdEndpointSource811.originalIncident i)).1
        (Boundary13State811.incident (ThirdEndpointSource811.originalIncident i)).2
        (Boundary13State811.tailBits t).1 (Boundary13State811.tailBits t).2 := by
  unfold ThirdEndpointSource811.source44Volume doubleMoment Boundary13State811.coordinate
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k2 _
  apply Finset.sum_congr rfl
  intro k1 _
  ring

#print axioms node_state_symm
#print axioms actual_state_swap
#print axioms actual_double_moment_swap
#print axioms actual_volume_moment
end
end JonesRec.Holonomic.LowerDoubleBoxSymmetry811

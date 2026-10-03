import JonesRec.Holonomic.LowerSymmetryFutureTransport811
import JonesRec.Holonomic.TerminalOriginalBinding811

/-! Actual canonical second-primitive future source. Closed middle channels
vanish outside the old box, while both surviving top summands gain a proved
quantum factor. The exact future edge regularization is retained. This does
not evaluate the old singular weighted M2 or identify the new-color face.
Original primitive coefficient comparisons are separate from this geometry. -/
namespace JonesRec.Holonomic.PhysicalSecondPrimitiveTop811
open QSeries QSeries.RacahNewton LowerSymmetryFutureSource811
open LowerSymmetryFutureTransport811 ThirdEndpointSource811
open scoped Matrix BigOperators Classical
noncomputable section
variable {K : Type*} [Field K]
set_option maxHeartbeats 2000000

private theorem quantum_ne (v : K) [Ore.QGeneric v] (m : ℕ) (hm : 0 < m) :
    qn v (m : ℤ)≠0 := quantum_generic v m m hm le_rfl

private theorem quantum_one (v : K) [Ore.QGeneric v] : qn v 1=1 := by
  have hd : v-v⁻¹≠0 := by
    intro hz
    have h := quantum_ne v 1 (by omega)
    simp [qn,hz] at h
  simp [qn,hd]

theorem middle_top_forward (p : Bool) (v : K) [Ore.QGeneric v] (n k : ℕ) :
    TwoIndexChannel.term p v (n+1) k (n+1)=
      qn v (2*(n : ℤ)+2)*TwoIndexChannel.term p v n k (n+1) := by
  rw [TwoIndexChannel.term_k_succ]
  simp only [Nat.cast_add,Nat.cast_one]
  rw [show (n : ℤ)+1+n+1=2*n+2 by ring,
    show (n : ℤ)+1-n=1 by ring,quantum_one,mul_one]
  ring

theorem negative_middle_top_forward (v : K) [Ore.QGeneric v] (n k : ℕ) :
    TwoIndexChannel.term false v k (n+1) (n+1)=
      qn v (2*(n : ℤ)+2)*TwoIndexChannel.term false v k n (n+1) := by
  calc
    _=TwoIndexChannel.term false v (n+1) k (n+1) := TwoIndexChannel.term_symm _ _ _ _ _
    _=qn v (2*(n : ℤ)+2)*TwoIndexChannel.term false v n k (n+1) := middle_top_forward _ _ _ _
    _=_ := by rw [TwoIndexChannel.term_symm false v n k]

theorem child_negative_top_forward (v : K) [Ore.QGeneric v] (n : ℕ) :
    NegativeFace811.leafTerm v (n+1) (n+1)=
      qn v (2*(n : ℤ)+2)*NegativeFace811.leafTerm v n (n+1) := by
  rw [SecondSourceChild811.negative_top_index]
  simp only [Nat.cast_add,Nat.cast_one]
  rw [show (n : ℤ)+1+n+1=2*n+2 by ring,
    show (n : ℤ)+1-n=1 by ring,quantum_one,mul_one]

theorem actual_future_middle_tensor (v : K) [Ore.QGeneric v] (n k1 k3 : ℕ)
    (a b c d : Fin 2) :
    ChannelState811.tensor v n k1 (n+1) k3 ![a,b,c,d]=
      if b=1 ∧ c=1 then qn v (2*(n : ℤ)+2)^2*
        ChannelState811.tensor v n k1 n k3 ![a,b,c,d] else 0 := by
  have hn := TwoIndexChannel.source_support_right false v n k1 (n+1) (by omega)
  have hp := TwoIndexChannel.source_support true v n (n+1) k3 (by omega)
  fin_cases b <;> fin_cases c <;>
    simp [ChannelState811.tensor,ChannelTensorState.tensorState,ChannelState811.vertices,
      Fin.prod_univ_succ,ChannelState811.vec,TwoIndexChannel.state,hn,hp,
      negative_middle_top_forward,middle_top_forward] <;> ring

def volumeActive (i : Fin 10) (t : Fin 4) : Prop :=
  (Boundary13State811.incident (originalIncident i)).2=1 ∧ (Boundary13State811.tailBits t).1=1

theorem actual_future_volume (v : K) [Ore.QGeneric v] (n k3 : ℕ) (i : Fin 10) (t : Fin 4) :
    edgeFreeVolume v n (n+1) k3 i t=
      if volumeActive i t then qn v (2*(n : ℤ)+2)^2*edgeFreeVolume v n n k3 i t else 0 := by
  unfold edgeFreeVolume edgeFreeState Boundary13State811.coordinate
  simp_rw [actual_future_middle_tensor]
  unfold volumeActive
  by_cases h : (Boundary13State811.incident (originalIncident i)).2=1 ∧
      (Boundary13State811.tailBits t).1=1
  · simp only [if_pos h]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    ring
  · simp only [if_neg h,mul_zero,Finset.sum_const_zero]

theorem actual_future_child (v : K) [Ore.QGeneric v] (n k3 : ℕ) (t : Fin 4) :
    edgeFreeBirth v n (n+1) k3 t=
      if (Boundary13State811.tailBits t).1=1 then
        qn v (2*(n : ℤ)+2)^2*edgeFreeBirth v n n k3 t else 0 := by
  have hp := TwoIndexChannel.source_support true v n (n+1) k3 (by omega)
  fin_cases t <;>
    simp [edgeFreeBirth,LowerFaceState811.tail,Boundary13State811.tailBits,
      ChannelState811.vec,TwoIndexChannel.state,hp,child_negative_top_forward,middle_top_forward] <;> ring

def active (it : Fin 11 × Fin 4) : Prop :=
  if hi : it.1.val<10 then volumeActive ⟨it.1.val,hi⟩ it.2
  else (Boundary13State811.tailBits it.2).1=1

def maskedRow (a : Fin 44 → K) (c : Fin 44) : K :=
  if active ((finProdFinEquiv : Fin 11 × Fin 4 ≃ Fin 44).symm c) then a c else 0

theorem actual_future_edge_free (v : K) [Ore.QGeneric v] (n k3 : ℕ) (it : Fin 11 × Fin 4) :
    edgeFreeSource44 v n (n+1) k3 it=
      if active it then qn v (2*(n : ℤ)+2)^2*edgeFreeSource44 v n n k3 it else 0 := by
  by_cases hi : it.1.val<10
  · simpa [edgeFreeSource44,active,hi] using actual_future_volume v n k3 ⟨it.1.val,hi⟩ it.2
  · simpa [edgeFreeSource44,active,hi] using actual_future_child v n k3 it.2

def topFactor (v : K) (n : ℕ) : K :=
  -regularizedGauge v n (n+1)*qn v (2*(n : ℤ)+2)/qn v ((n : ℤ)+1)^2

theorem top_factor_ne (v : K) [Ore.QGeneric v] (n : ℕ) : topFactor v n≠0 := by
  have h1 : qn v ((n : ℤ)+1)≠0 := by
    simpa only [Nat.cast_add,Nat.cast_one] using quantum_ne v (n+1) (by omega)
  have h2 : qn v (2*(n : ℤ)+2)≠0 := by
    simpa only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] using quantum_ne v (2*n+2) (by omega)
  exact div_ne_zero (mul_ne_zero (neg_ne_zero.mpr (future_gauge_ne v n)) h2) (pow_ne_zero _ h1)

theorem actual_future_scalar (v : K) [Ore.QGeneric v] (n : ℕ) :
    (regularizedGauge v n (n+1)*futureEdgeWeight v n (n+1))*qn v (2*(n : ℤ)+2)^2=
      topFactor v n*NewtonSource811.edgeWeight v n n := by
  have h1 : qn v ((n : ℤ)+1)≠0 := by
    simpa only [Nat.cast_add,Nat.cast_one] using quantum_ne v (n+1) (by omega)
  have h2 : qn v (2*(n : ℤ)+2)≠0 := by
    simpa only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] using quantum_ne v (2*n+2) (by omega)
  rw [future_edge_shift v n n le_rfl,future_edge_in_box v n n le_rfl]
  rw [show (n : ℤ)+1-n=1 by ring,show (n : ℤ)+n+2=2*n+2 by ring,quantum_one]
  unfold topFactor
  field_simp [h1,h2]

theorem actual_regularized_future (v : K) [Ore.QGeneric v] (n k3 : ℕ) (c : Fin 44) :
    regularizedSource44 v n (n+1) k3 c=
      if active ((finProdFinEquiv : Fin 11 × Fin 4 ≃ Fin 44).symm c) then
        topFactor v n*serializedSource44 v n n k3 c else 0 := by
  unfold regularizedSource44 serializedEdgeFree44
  rw [actual_future_edge_free]
  split_ifs with ha
  · rw [actual_serialized_factor]
    unfold serializedEdgeFree44
    linear_combination edgeFreeSource44 v n n k3
      ((finProdFinEquiv : Fin 11 × Fin 4 ≃ Fin 44).symm c)*actual_future_scalar v n
  · ring

theorem actual_future_contraction (v : K) [Ore.QGeneric v] (n k3 : ℕ) (a : Fin 44 → K) :
    dotProduct a (regularizedSource44 v n (n+1) k3)=
      topFactor v n*dotProduct (maskedRow a) (serializedSource44 v n n k3) := by
  simp only [dotProduct,actual_regularized_future,maskedRow,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro c _
  split_ifs <;> ring

/-- Contract the actual regularized primitive future through the unchanged
original Et image. The row is arbitrary; no row/source-zero premise enters.
Binding a literal original primitive quotient to this row remains a separate
pure coefficient obligation. -/
theorem actual_terminal_contraction (v : K) [Ore.QGeneric v] [Algebra ℚ K]
    (hv : Transcendental ℚ v) (n k3 : ℕ) (h3 : k3≤n) (a : Fin 44 → K) :
    dotProduct a (regularizedSource44 v n (n+1) k3)=
      topFactor v n*dotProduct (fun j : Fin 12 => ∑ c : Fin 44,
        maskedRow a c*TerminalOriginalTensor811.Data.originalMatrix v (v^n) ((v^n)^2) ((v^k3)^2) c j)
        (ThirdCoupledSource811.actualTerminalFamily12 v n k3) := by
  rw [actual_future_contraction,TerminalOriginalBinding811.actual_original_contraction v hv n k3 h3]

#print axioms middle_top_forward
#print axioms negative_middle_top_forward
#print axioms child_negative_top_forward
#print axioms actual_future_middle_tensor
#print axioms actual_future_volume
#print axioms actual_future_child
#print axioms actual_future_edge_free
#print axioms top_factor_ne
#print axioms actual_future_scalar
#print axioms actual_regularized_future
#print axioms actual_future_contraction
#print axioms actual_terminal_contraction
end
end JonesRec.Holonomic.PhysicalSecondPrimitiveTop811

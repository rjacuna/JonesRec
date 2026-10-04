import JonesRec.Holonomic.FirstAxisSourceRow811

namespace JonesRec.Skein.K811Color2FirstAxisVectorTransport811
open Holonomic Holonomic.FirstAxisSourceRow811
open scoped BigOperators
noncomputable section
variable {K : Type*} [Field K]
set_option maxHeartbeats 2000000

private theorem tensor_row (A B : Matrix (Fin 2) (Fin 2) K) (i j a b : Fin 2) :
    ChannelTensorState.tensorMatrix ![A,B,1,1] (coord i j a b) =
      fun d => (if d = coord 0 0 a b then A i 0*B j 0 else 0) +
        (if d = coord 0 1 a b then A i 0*B j 1 else 0) +
        (if d = coord 1 0 a b then A i 1*B j 0 else 0) +
        (if d = coord 1 1 a b then A i 1*B j 1 else 0) := by
  classical
  ext d
  have hd : d = ![d 0,d 1,d 2,d 3] := by
    ext i; fin_cases i <;> rfl
  rw [hd]
  generalize d 0 = p, d 1 = q, d 2 = c, d 3 = e
  fin_cases a <;> fin_cases b <;> fin_cases p <;> fin_cases q <;>
    fin_cases c <;> fin_cases e <;>
    simp [ChannelTensorState.tensorMatrix,coord,Fin.prod_univ_succ,
      funext_iff,Fin.forall_fin_succ]

theorem tensor_action (A B : Matrix (Fin 2) (Fin 2) K) (s : Coordinate → K)
    (i j a b : Fin 2) :
    (ChannelTensorState.tensorMatrix ![A,B,1,1]).mulVec s (coord i j a b) =
      A i 0*B j 0*s (coord 0 0 a b) +
      A i 0*B j 1*s (coord 0 1 a b) +
      A i 1*B j 0*s (coord 1 0 a b) +
      A i 1*B j 1*s (coord 1 1 a b) := by
  classical
  simp only [Matrix.mulVec,dotProduct,tensor_row,add_mul,Finset.sum_add_distrib]
  simp only [ite_mul,zero_mul,Finset.sum_ite_eq',Finset.mem_univ,ite_true]


/-- The actual complete first-incident matrix, with unchanged tail coordinates. -/
def incident (v N V1 V2 : K) (i j p q : Fin 2) : K :=
  Holonomic.WeightedChannelRational811.indexRatio v N V1 *
    Holonomic.ChannelLocalRational811.leafKExpanded true v N V1 i p *
    Holonomic.ChannelLocalRational811.nodeKExpanded false v N V1 V2 j q

theorem actual_pair_row (v : K) [Ore.QGeneric v] (n k1 k2 k3 : ℕ)
    (hk : k1<n) (i j a b : Fin 2) :
    Holonomic.WeightedChannelState811.state v n (k1+1) k2 k3 (coord i j a b) =
      incident v (v^n) (v^k1) (v^k2) i j 0 0 *
        Holonomic.WeightedChannelState811.state v n k1 k2 k3 (coord 0 0 a b) +
      incident v (v^n) (v^k1) (v^k2) i j 0 1 *
        Holonomic.WeightedChannelState811.state v n k1 k2 k3 (coord 0 1 a b) +
      incident v (v^n) (v^k1) (v^k2) i j 1 0 *
        Holonomic.WeightedChannelState811.state v n k1 k2 k3 (coord 1 0 a b) +
      incident v (v^n) (v^k1) (v^k2) i j 1 1 *
        Holonomic.WeightedChannelState811.state v n k1 k2 k3 (coord 1 1 a b) := by
  rw [Holonomic.WeightedChannelRational811.state_k1 v n k1 k2 k3 hk]
  change (∑ d, (Holonomic.WeightedChannelRational811.indexRatio v (v^n) (v^k1) *
    Holonomic.ChannelTensorState.tensorMatrix _ (coord i j a b) d) * _) = _
  simp only [mul_assoc,← Finset.mul_sum]
  rw [show (∑ d, Holonomic.ChannelTensorState.tensorMatrix
      ![Holonomic.ChannelLocalRational811.leafKExpanded true v (v^n) (v^k1),
        Holonomic.ChannelLocalRational811.nodeKExpanded false v (v^n) (v^k1) (v^k2),1,1]
        (coord i j a b) d * Holonomic.WeightedChannelState811.state v n k1 k2 k3 d) = _
      from tensor_action _ _ _ i j a b]
  simp only [incident]
  ring

/-- Actual four-coordinate state contraction; no higher coordinate is removed. -/
def fluxState (v : K) (n k1 k2 k3 : ℕ) (a b : Fin 2)
    (f : Fin 2 → Fin 2 → K) : K :=
  ∑ i, ∑ j, f i j *
    Holonomic.WeightedChannelState811.state v n k1 k2 k3 (coord i j a b)

def transported (v N V1 V2 : K) (f : Fin 2 → Fin 2 → K)
    (p q : Fin 2) : K := ∑ i, ∑ j, f i j * incident v N V1 V2 i j p q

theorem actual_flux_transport (v : K) [Ore.QGeneric v] (n k1 k2 k3 : ℕ)
    (hk : k1<n) (a b : Fin 2) (f : Fin 2 → Fin 2 → K) :
    fluxState v n (k1+1) k2 k3 a b f =
      fluxState v n k1 k2 k3 a b (transported v (v^n) (v^k1) (v^k2) f) := by
  simp only [fluxState,Fin.sum_univ_two,transported,
    actual_pair_row v n k1 k2 k3 hk]
  ring

/-- Complete vector flux difference, before any candidate coefficient rewrite. -/
theorem actual_flux_difference (v : K) [Ore.QGeneric v] (n k1 k2 k3 : ℕ)
    (hk : k1<n) (a b : Fin 2) (f g : Fin 2 → Fin 2 → K) :
    fluxState v n (k1+1) k2 k3 a b g - fluxState v n k1 k2 k3 a b f =
      fluxState v n k1 k2 k3 a b
        (fun p q => transported v (v^n) (v^k1) (v^k2) g p q-f p q) := by
  rw [actual_flux_transport v n k1 k2 k3 hk]
  simp only [fluxState,Fin.sum_univ_two]
  ring

/-- The finite strict old box retains the genuine top and bottom flux states. -/
theorem actual_finite_flux (v : K) [Ore.QGeneric v] (n k2 k3 : ℕ)
    (a b : Fin 2) (f : ℕ → Fin 2 → Fin 2 → K) :
    (∑ k ∈ Finset.range n, fluxState v n k k2 k3 a b
      (fun p q => transported v (v^n) (v^k) (v^k2) (f (k+1)) p q-f k p q)) =
    fluxState v n n k2 k3 a b (f n)-fluxState v n 0 k2 k3 a b (f 0) := by
  calc
    _ = ∑ k ∈ Finset.range n,
        (fluxState v n (k+1) k2 k3 a b (f (k+1))-
          fluxState v n k k2 k3 a b (f k)) := by
      apply Finset.sum_congr rfl
      intro k hk
      exact (actual_flux_difference v n k k2 k3 (Finset.mem_range.mp hk)
        a b (f k) (f (k+1))).symm
    _ = _ := Finset.sum_range_sub (fun k => fluxState v n k k2 k3 a b (f k)) n

#print axioms actual_pair_row
#print axioms actual_flux_transport
#print axioms actual_flux_difference
#print axioms actual_finite_flux
end
end JonesRec.Skein.K811Color2FirstAxisVectorTransport811

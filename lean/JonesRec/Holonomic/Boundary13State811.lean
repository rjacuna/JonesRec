import JonesRec.Holonomic.WeightedChannelRational811
import JonesRec.Holonomic.ChannelPoleRegularity

/-! Physical meaning of the boundary13 basis and its full52 third-index
transport. The first incident coordinates are never projected away. -/
namespace JonesRec.Holonomic.Boundary13State811
noncomputable section
open scoped BigOperators
variable {K : Type*} [Field K]
set_option maxHeartbeats 2000000
abbrev Coordinate := Fin 4 → Fin 2
abbrev LiftedCoordinate := Fin 13 × Fin 4

def tailBits (t : Fin 4) : Fin 2 × Fin 2 := ![(0,0),(0,1),(1,0),(1,1)] t
def incident (i : Fin 13) : Fin 2 × Fin 2 :=
  ![(0,0),(0,0),(0,1),(0,1),(0,1),(1,0),(1,0),(1,0),
    (1,1),(1,1),(1,1),(1,1),(1,1)] i

def coordinate (i : Fin 13) (t : Fin 4) : Coordinate :=
  ![(incident i).1,(incident i).2,(tailBits t).1,(tailBits t).2]

def shape (v N X : K) : Fin 13 → K :=
  ![1,1/(X-1/(v^4*N^2)),1,X,1/(X-1/(v^4*N^2)),
    1,1/(X-1/(v^4*N^2)),1/(X-1/v^2),
    1,X,1/(X-1/(v^4*N^2)),1/(X-1/v^2),1/(X-1/v^2)^2]

/-- The serialized physical basis S13⊗I4, applied to the original source. -/
def state (v : K) (n k1 k2 k3 : ℕ) (it : LiftedCoordinate) : K :=
  shape v (v^n) ((v^k1)^2) it.1 *
    WeightedChannelState811.state v n k1 k2 k3 (coordinate it.1 it.2)

def physicalBasis (v N X : K) : Matrix LiftedCoordinate Coordinate K :=
  fun it c => if c = coordinate it.1 it.2 then shape v N X it.1 else 0

theorem physical_state (v : K) (n k1 k2 k3 : ℕ) :
    state v n k1 k2 k3 =
      (physicalBasis v (v^n) ((v^k1)^2)).mulVec
        (WeightedChannelState811.state v n k1 k2 k3) := by
  classical
  ext it
  simp [state,physicalBasis,Matrix.mulVec,dotProduct,ite_mul]

def tailMatrix (v N V2 V3 : K) : Matrix (Fin 4) (Fin 4) K := fun c d =>
  WeightedChannelRational811.indexRatio v N V3 *
    ChannelLocalRational811.nodeKExpanded true v N V3 V2 (tailBits c).1 (tailBits d).1 *
    ChannelLocalRational811.leafKExpanded false v N V3 (tailBits c).2 (tailBits d).2

/-- Literally I13 tensor tailMatrix, with the serialized index 4*i+tail. -/
def matrixK3 (v N V2 V3 : K) : Matrix LiftedCoordinate LiftedCoordinate K :=
  fun c d => if c.1 = d.1 then tailMatrix v N V2 V3 c.2 d.2 else 0

private theorem tensor_row (A B : Matrix (Fin 2) (Fin 2) K)
    (a b u w : Fin 2) :
    ChannelTensorState.tensorMatrix ![1,1,A,B] ![a,b,u,w] =
      fun d => (if d = ![a,b,0,0] then A u 0*B w 0 else 0) +
        (if d = ![a,b,0,1] then A u 0*B w 1 else 0) +
        (if d = ![a,b,1,0] then A u 1*B w 0 else 0) +
        (if d = ![a,b,1,1] then A u 1*B w 1 else 0) := by
  classical
  ext d
  have hd : d = ![d 0,d 1,d 2,d 3] := by ext i; fin_cases i <;> rfl
  rw [hd]
  generalize d 0 = i, d 1 = j, d 2 = c, d 3 = e
  fin_cases a <;> fin_cases b <;> fin_cases i <;> fin_cases j <;>
    fin_cases c <;> fin_cases e <;>
    simp [ChannelTensorState.tensorMatrix,Fin.prod_univ_succ,funext_iff,Fin.forall_fin_succ]

private theorem fixed_prefix_action (A B : Matrix (Fin 2) (Fin 2) K)
    (s : Coordinate → K) (a b : Fin 2) (t : Fin 4) :
    (ChannelTensorState.tensorMatrix ![1,1,A,B]).mulVec s
        ![a,b,(tailBits t).1,(tailBits t).2] =
      ∑ d : Fin 4, A (tailBits t).1 (tailBits d).1 *
        B (tailBits t).2 (tailBits d).2 * s ![a,b,(tailBits d).1,(tailBits d).2] := by
  classical
  simp only [Matrix.mulVec,dotProduct,tensor_row,add_mul,Finset.sum_add_distrib]
  simp only [ite_mul,zero_mul,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  simp [Fin.sum_univ_succ,tailBits,add_assoc]

/-- Actual physical source transport for every one of the thirteen basis rows.
Only the shifted third index needs a strict interior assumption. -/
theorem state_k3_fiber (v : K) [Ore.QGeneric v] (n k1 k2 k3 : ℕ)
    (hk : k3 < n) (i : Fin 13) (t : Fin 4) :
    state v n k1 k2 (k3+1) (i,t) =
      ∑ d : Fin 4, tailMatrix v (v^n) (v^k2) (v^k3) t d * state v n k1 k2 k3 (i,d) := by
  unfold state
  rw [WeightedChannelRational811.state_k3 v n k1 k2 k3 hk]
  change _ * (∑ d, (WeightedChannelRational811.indexRatio v (v^n) (v^k3) *
    ChannelTensorState.tensorMatrix _ (coordinate i t) d) * _) = _
  simp only [mul_assoc,← Finset.mul_sum]
  rw [show (∑ d, ChannelTensorState.tensorMatrix
    ![1,1,ChannelLocalRational811.nodeKExpanded true v (v^n) (v^k3) (v^k2),
      ChannelLocalRational811.leafKExpanded false v (v^n) (v^k3)] (coordinate i t) d *
      WeightedChannelState811.state v n k1 k2 k3 d) = _ from
        fixed_prefix_action _ _ _ (incident i).1 (incident i).2 t]
  simp only [Finset.mul_sum,tailMatrix,coordinate]
  apply Finset.sum_congr rfl
  intro d _
  ring

/-- Full52 matrix law, derived from actual source transport, not an assumed
quotient connection. -/
theorem state_k3 (v : K) [Ore.QGeneric v] (n k1 k2 k3 : ℕ) (hk : k3 < n) :
    state v n k1 k2 (k3+1) =
      (matrixK3 v (v^n) (v^k2) (v^k3)).mulVec (state v n k1 k2 k3) := by
  classical
  ext it
  rw [state_k3_fiber v n k1 k2 k3 hk it.1 it.2]
  simp [Matrix.mulVec,dotProduct,matrixK3,Fintype.sum_prod_type,ite_mul]

/-- The two poles used by all thirteen shapes are absent on every nonnegative
lattice index; the squared self-pole introduces no additional exceptional set. -/
theorem shape_regular (v : K) [Ore.QGeneric v] (n k1 : ℕ) :
    (v^k1)^2 - 1/(v^4*(v^n)^2) ≠ 0 ∧ (v^k1)^2 - 1/v^2 ≠ 0 := by
  have he : (v^k1)^2 = v^(2*k1) := by rw [← pow_mul,Nat.mul_comm]
  rw [he]
  constructor
  · simpa using ChannelPoleRegularity.negative_denominator_ne v n k1 2 (by omega)
  · simpa using ChannelPoleRegularity.negative_denominator_ne v 0 k1 1 (by omega)

#print axioms physical_state
#print axioms state_k3_fiber
#print axioms state_k3
#print axioms shape_regular
end
end JonesRec.Holonomic.Boundary13State811

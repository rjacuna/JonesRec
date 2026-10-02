import JonesRec.Holonomic.Component3LeafIndex811
import JonesRec.Holonomic.WeightedChannelRational811

/-! The actual third-index source row before quotient reduction. The two
higher-coordinate forcings are retained; no projected connection is identified
with the full source matrix. -/
namespace JonesRec.Holonomic.Component2SourceRow811
noncomputable section
open scoped BigOperators
variable {K : Type*} [Field K]
abbrev Coordinate := Fin 4 → Fin 2
def coord (a b : Fin 2) : Coordinate := ![0,0,a,b]

private theorem tensor_row (A B : Matrix (Fin 2) (Fin 2) K) :
    ChannelTensorState.tensorMatrix ![1,1,A,B] (coord 0 0) =
      fun d => (if d = coord 0 0 then A 0 0*B 0 0 else 0) +
        (if d = coord 0 1 then A 0 0*B 0 1 else 0) +
        (if d = coord 1 0 then A 0 1*B 0 0 else 0) +
        (if d = coord 1 1 then A 0 1*B 0 1 else 0) := by
  classical
  ext d
  have hd : d = ![d 0,d 1,d 2,d 3] := by
    ext i; fin_cases i <;> rfl
  rw [hd]
  generalize d 0 = a, d 1 = b, d 2 = c, d 3 = e
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases e <;>
    simp [ChannelTensorState.tensorMatrix,coord,Fin.prod_univ_succ,
      funext_iff,Fin.forall_fin_succ]

/-- Four actual coordinates survive the original tensor row. -/
theorem tensor_action (A B : Matrix (Fin 2) (Fin 2) K) (s : Coordinate → K) :
    (ChannelTensorState.tensorMatrix ![1,1,A,B]).mulVec s (coord 0 0) =
      A 0 0*(B 0 0*s (coord 0 0)+B 0 1*s (coord 0 1)) +
      A 0 1*(B 0 0*s (coord 1 0)+B 0 1*s (coord 1 1)) := by
  classical
  simp only [Matrix.mulVec,dotProduct,tensor_row,add_mul,Finset.sum_add_distrib]
  simp only [ite_mul,zero_mul,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  ring

/-- Explicit source coefficients before either axis quotient. -/
def coefficient (v N V2 V3 : K) (i : Fin 2) : K :=
  WeightedChannelRational811.indexRatio v N V3 *
    ChannelLocalRational811.nodeKExpanded true v N V3 V2 0 i *
      Component3LeafIndex811.scalar v V3

/-- Source-level row for ψ00, with coordinates 1 and 3 retained. -/
theorem actual_source_row (v : K) [Ore.QGeneric v] (n k1 k2 k3 : ℕ)
    (hk : k3 < n) :
    WeightedChannelState811.state v n k1 k2 (k3+1) (coord 0 0) =
      coefficient v (v^n) (v^k2) (v^k3) 0 *
        (WeightedChannelState811.state v n k1 k2 k3 (coord 0 0) +
          Component3LeafIndex811.cross v (v^n) ((v^k3)^2) *
            WeightedChannelState811.state v n k1 k2 k3 (coord 0 1)) +
      coefficient v (v^n) (v^k2) (v^k3) 1 *
        (WeightedChannelState811.state v n k1 k2 k3 (coord 1 0) +
          Component3LeafIndex811.cross v (v^n) ((v^k3)^2) *
            WeightedChannelState811.state v n k1 k2 k3 (coord 1 1)) := by
  rw [WeightedChannelRational811.state_k3 v n k1 k2 k3 hk]
  have hv : v ≠ 0 := Ore.QGeneric.ne_zero
  have hf := Component3LeafIndex811.formal_factorization v (v^n) (v^k3)
    hv (pow_ne_zero _ hv) (pow_ne_zero _ hv)
    (sub_ne_zero.mpr (Ore.QGeneric.pow_ne_one 2 (by omega)))
  change (∑ d, (WeightedChannelRational811.indexRatio v (v^n) (v^k3) *
    ChannelTensorState.tensorMatrix _ (coord 0 0) d) * _) = _
  simp only [mul_assoc,← Finset.mul_sum]
  rw [show (∑ d, ChannelTensorState.tensorMatrix
      ![1,1,ChannelLocalRational811.nodeKExpanded true v (v^n) (v^k3) (v^k2),
        ChannelLocalRational811.leafKExpanded false v (v^n) (v^k3)] (coord 0 0) d *
        WeightedChannelState811.state v n k1 k2 k3 d) = _ from tensor_action _ _ _]
  rw [hf]
  simp [Component3LeafIndex811.relative,ChannelState811.upper,coefficient]
  ring
/-- The exact forcing omitted by retaining only coordinates zero and two. -/
theorem projected_row_defect (v : K) [Ore.QGeneric v] (n k1 k2 k3 : ℕ)
    (hk : k3 < n) :
    WeightedChannelState811.state v n k1 k2 (k3+1) (coord 0 0) -
      (coefficient v (v^n) (v^k2) (v^k3) 0 *
        WeightedChannelState811.state v n k1 k2 k3 (coord 0 0) +
       coefficient v (v^n) (v^k2) (v^k3) 1 *
        WeightedChannelState811.state v n k1 k2 k3 (coord 1 0)) =
      Component3LeafIndex811.cross v (v^n) ((v^k3)^2) *
        (coefficient v (v^n) (v^k2) (v^k3) 0 *
          WeightedChannelState811.state v n k1 k2 k3 (coord 0 1) +
         coefficient v (v^n) (v^k2) (v^k3) 1 *
          WeightedChannelState811.state v n k1 k2 k3 (coord 1 1)) := by
  rw [actual_source_row v n k1 k2 k3 hk]
  ring

/-- A tensor-row regression: the omitted coordinate can contribute even when
both retained coordinates are zero. -/
theorem higher_coordinate_not_discardable :
    (ChannelTensorState.tensorMatrix
      ![(1 : Matrix (Fin 2) (Fin 2) ℚ),1,1,ChannelState811.upper 1 1 1]).mulVec
        (fun d => if d = coord 0 1 then 1 else 0) (coord 0 0) = 1 := by
  rw [tensor_action]
  norm_num [coord,ChannelState811.upper,funext_iff,Fin.forall_fin_succ]

#print axioms actual_source_row
#print axioms projected_row_defect
#print axioms higher_coordinate_not_discardable

end
end JonesRec.Holonomic.Component2SourceRow811

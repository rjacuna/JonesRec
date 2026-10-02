import JonesRec.Holonomic.WeightedChannelRational811

/-! Actual first-axis source rows, before the scalar quotient. The last two
vertex coordinates are fixed; all four first-pair coordinates are retained.
Consequently a scalar quotient flux has an explicit higher-coordinate defect. -/
namespace JonesRec.Holonomic.FirstAxisSourceRow811
noncomputable section
open scoped BigOperators
variable {K : Type*} [Field K]
abbrev Coordinate := Fin 4 → Fin 2
def coord (i j a b : Fin 2) : Coordinate := ![i,j,a,b]

private theorem tensor_row (A B : Matrix (Fin 2) (Fin 2) K) (a b : Fin 2) :
    ChannelTensorState.tensorMatrix ![A,B,1,1] (coord 0 0 a b) =
      fun d => (if d = coord 0 0 a b then A 0 0*B 0 0 else 0) +
        (if d = coord 0 1 a b then A 0 0*B 0 1 else 0) +
        (if d = coord 1 0 a b then A 0 1*B 0 0 else 0) +
        (if d = coord 1 1 a b then A 0 1*B 0 1 else 0) := by
  classical
  ext d
  have hd : d = ![d 0,d 1,d 2,d 3] := by
    ext i; fin_cases i <;> rfl
  rw [hd]
  generalize d 0 = i, d 1 = j, d 2 = c, d 3 = e
  fin_cases a <;> fin_cases b <;> fin_cases i <;> fin_cases j <;>
    fin_cases c <;> fin_cases e <;>
    simp [ChannelTensorState.tensorMatrix,coord,Fin.prod_univ_succ,
      funext_iff,Fin.forall_fin_succ]

theorem tensor_action (A B : Matrix (Fin 2) (Fin 2) K) (s : Coordinate → K)
    (a b : Fin 2) :
    (ChannelTensorState.tensorMatrix ![A,B,1,1]).mulVec s (coord 0 0 a b) =
      A 0 0*B 0 0*s (coord 0 0 a b) +
      A 0 0*B 0 1*s (coord 0 1 a b) +
      A 0 1*B 0 0*s (coord 1 0 a b) +
      A 0 1*B 0 1*s (coord 1 1 a b) := by
  classical
  simp only [Matrix.mulVec,dotProduct,tensor_row,add_mul,Finset.sum_add_distrib]
  simp only [ite_mul,zero_mul,Finset.sum_ite_eq',Finset.mem_univ,ite_true]

/-- Literal coefficients of the actual rational local charts; no quotient is
used in this definition. -/
def coefficient (v N V1 V2 : K) (i j : Fin 2) : K :=
  WeightedChannelRational811.indexRatio v N V1 *
    ChannelLocalRational811.leafKExpanded true v N V1 0 i *
    ChannelLocalRational811.nodeKExpanded false v N V1 V2 0 j

/-- The diagonal in the lifted flux is exactly the solver's scalar rho1. -/
theorem coefficient_zero (v : K) [Ore.QGeneric v] (n k1 k2 k3 : ℕ)
    (hk : k1 < n) :
    coefficient v (v^n) (v^k1) (v^k2) 0 0 =
      ChannelState811Rational.rho1 v (v^n) ((v^k1)^2) ((v^k2)^2) := by
  have h := ChannelState811Rational.matrixK1_zero v n k1 k2 k3 hk
  rw [WeightedChannelRational811.matrixK1_at v n k1 k2 k3 hk] at h
  simpa [WeightedChannelRational811.matrixK1,ChannelTensorState.tensorMatrix,
    Fin.prod_univ_succ,coefficient,mul_assoc] using h

/-- For a=b=0 the contributing binary coordinates are 0,4,8,12.
For a=1,b=0 they are 2,6,10,14. Both quotient source sectors are covered. -/
theorem actual_source_row (v : K) [Ore.QGeneric v] (n k1 k2 k3 : ℕ)
    (hk : k1 < n) (a b : Fin 2) :
    WeightedChannelState811.state v n (k1+1) k2 k3 (coord 0 0 a b) =
      coefficient v (v^n) (v^k1) (v^k2) 0 0 *
        WeightedChannelState811.state v n k1 k2 k3 (coord 0 0 a b) +
      coefficient v (v^n) (v^k1) (v^k2) 0 1 *
        WeightedChannelState811.state v n k1 k2 k3 (coord 0 1 a b) +
      coefficient v (v^n) (v^k1) (v^k2) 1 0 *
        WeightedChannelState811.state v n k1 k2 k3 (coord 1 0 a b) +
      coefficient v (v^n) (v^k1) (v^k2) 1 1 *
        WeightedChannelState811.state v n k1 k2 k3 (coord 1 1 a b) := by
  rw [WeightedChannelRational811.state_k1 v n k1 k2 k3 hk]
  change (∑ d, (WeightedChannelRational811.indexRatio v (v^n) (v^k1) *
    ChannelTensorState.tensorMatrix _ (coord 0 0 a b) d) * _) = _
  simp only [mul_assoc,← Finset.mul_sum]
  rw [show (∑ d, ChannelTensorState.tensorMatrix
      ![ChannelLocalRational811.leafKExpanded true v (v^n) (v^k1),
        ChannelLocalRational811.nodeKExpanded false v (v^n) (v^k1) (v^k2),1,1]
        (coord 0 0 a b) d * WeightedChannelState811.state v n k1 k2 k3 d) = _
      from tensor_action _ _ _ a b]
  simp only [coefficient]
  ring

/-- The actual flux difference includes the three off-diagonal forcings.
Here f and fnext are evaluated flux coefficients, so no rational cancellation
or hidden regularity premise enters. Their rational producers must separately
justify their evaluation domains. -/
theorem scalar_flux_lift (v : K) [Ore.QGeneric v] (n k1 k2 k3 : ℕ)
    (hk : k1 < n) (a b : Fin 2) (f fnext : K) :
    fnext * WeightedChannelState811.state v n (k1+1) k2 k3 (coord 0 0 a b) -
      f * WeightedChannelState811.state v n k1 k2 k3 (coord 0 0 a b) =
    (coefficient v (v^n) (v^k1) (v^k2) 0 0 * fnext - f) *
      WeightedChannelState811.state v n k1 k2 k3 (coord 0 0 a b) +
    fnext * (
      coefficient v (v^n) (v^k1) (v^k2) 0 1 *
        WeightedChannelState811.state v n k1 k2 k3 (coord 0 1 a b) +
      coefficient v (v^n) (v^k1) (v^k2) 1 0 *
        WeightedChannelState811.state v n k1 k2 k3 (coord 1 0 a b) +
      coefficient v (v^n) (v^k1) (v^k2) 1 1 *
        WeightedChannelState811.state v n k1 k2 k3 (coord 1 1 a b)) := by
  rw [actual_source_row v n k1 k2 k3 hk a b]
  ring

/-- A nonzero higher source coordinate is not a scalar flux zero. -/
theorem higher_coordinate_regression :
    (ChannelTensorState.tensorMatrix
      ![(1 : Matrix (Fin 2) (Fin 2) ℚ),ChannelState811.upper 1 1 1,1,1]).mulVec
        (fun d => if d = coord 0 1 0 0 then 1 else 0) (coord 0 0 0 0) = 1 := by
  rw [tensor_action]
  norm_num [coord,ChannelState811.upper,funext_iff,Fin.forall_fin_succ]

#print axioms coefficient_zero
#print axioms higher_coordinate_regression
#print axioms actual_source_row
#print axioms scalar_flux_lift
end
end JonesRec.Holonomic.FirstAxisSourceRow811

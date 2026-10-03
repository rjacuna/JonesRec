import JonesRec.Holonomic.LowerFirstSource811

/-! Lift the independently proved lower-face self/child identity through
arbitrary finite weights. The six ordinary moment banks therefore inherit
these relations without a source-zero or annihilation assumption. -/
namespace JonesRec.Holonomic.LowerFirstMomentRelations811
open scoped Matrix BigOperators
noncomputable section
variable {K : Type*} [Field K]
set_option maxHeartbeats 1000000

def lowerSlot (a : Fin 8) (t : Fin 4) : Fin 174 :=
  Fin.natAdd 130 (Fin.castAdd 12 ((finProdFinEquiv : Fin 8 × Fin 4 ≃ Fin 32) (a,t)))

theorem coupled_lower_readout (v : K) (n k3 : ℕ) (a : Fin 8) (t : Fin 4) :
    ThirdCoupledSource811.actualCoupled174 v n k3 (lowerSlot a t)=
      ThirdCoupledSource811.actualLowerFamily32 v n k3
        ((finProdFinEquiv : Fin 8 × Fin 4 ≃ Fin 32) (a,t)) := by
  simp only [ThirdCoupledSource811.actualCoupled174,lowerSlot,Fin.append_right,Fin.append_left]

theorem actual_coupled_self_child (v : K) [Ore.QGeneric v] (n k3 : ℕ) (t : Fin 4) :
    ThirdCoupledSource811.actualCoupled174 v n k3 (lowerSlot 5 t)=
      LowerFirstSource811.childCoefficient v (v^n)*
        ThirdCoupledSource811.actualCoupled174 v n k3 (lowerSlot 7 t) := by
  rw [coupled_lower_readout,coupled_lower_readout]
  exact LowerFirstSource811.actual_lower_family_self_child v n k3 t

def weightedCoupledMoments (v : K) (n : ℕ) (w : ℕ → K) (r : Fin 174) : K :=
  ∑ k3 ∈ Finset.range (n+1), w k3*ThirdCoupledSource811.actualCoupled174 v n k3 r

/-- Every finite third-axis weight preserves the genuine pointwise source
relation; denominator and pole choices in a weight add no proof hypothesis. -/
theorem actual_weighted_self_child (v : K) [Ore.QGeneric v] (n : ℕ)
    (w : ℕ → K) (t : Fin 4) :
    weightedCoupledMoments v n w (lowerSlot 5 t)=
      LowerFirstSource811.childCoefficient v (v^n)*
        weightedCoupledMoments v n w (lowerSlot 7 t) := by
  unfold weightedCoupledMoments
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k3 _
  rw [actual_coupled_self_child]
  ring

def sixMomentBanks (v : K) (n : ℕ) (weights : Fin 6 → ℕ → K) (r : Fin 1044) : K :=
  let bi : Fin 6 × Fin 174 := finProdFinEquiv.symm r
  weightedCoupledMoments v n (weights bi.1) bi.2

/-- All twenty-four ordinary-bank rows (six banks times four genuine tails)
follow from the all-index finite-source identity. -/
theorem actual_six_bank_self_child (v : K) [Ore.QGeneric v] (n : ℕ)
    (weights : Fin 6 → ℕ → K) (b : Fin 6) (t : Fin 4) :
    sixMomentBanks v n weights
        ((finProdFinEquiv : Fin 6 × Fin 174 ≃ Fin 1044) (b,lowerSlot 5 t))=
      LowerFirstSource811.childCoefficient v (v^n)*sixMomentBanks v n weights
        ((finProdFinEquiv : Fin 6 × Fin 174 ≃ Fin 1044) (b,lowerSlot 7 t)) := by
  simp only [sixMomentBanks,Equiv.symm_apply_apply]
  exact actual_weighted_self_child v n (weights b) t

theorem actual_lower_zero_self_child (v : K) [Ore.QGeneric v] (n : ℕ) (t : Fin 4) :
    ThirdCoupledSource811.actualCoupled174 v n 0 (lowerSlot 5 t)=
      LowerFirstSource811.childCoefficient v (v^n)*
        ThirdCoupledSource811.actualCoupled174 v n 0 (lowerSlot 7 t) :=
  actual_coupled_self_child v n 0 t

#print axioms coupled_lower_readout
#print axioms actual_coupled_self_child
#print axioms actual_weighted_self_child
#print axioms actual_six_bank_self_child
#print axioms actual_lower_zero_self_child
end
end JonesRec.Holonomic.LowerFirstMomentRelations811

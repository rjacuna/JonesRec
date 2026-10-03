import JonesRec.Holonomic.LowerFirstMomentRelations811
import JonesRec.Holonomic.TerminalFirstFormalSource811

/-! Genuine lower-face relations at the formal parameter of the actual
8_11 braid sequence, with the original six ordinary moment weights.
These are independent source identities, not a claim that Ahat annihilates J.
-/
namespace JonesRec.Holonomic.LowerFirstFormalMoments811
open JonesRec.Ore.Check.Ann
open scoped Matrix BigOperators
noncomputable section

abbrev v : RatFunc ℚ := A811StoredBraidAction.formalV

/-- Original ordinary moment weights in their retained order. -/
def momentWeights (n : ℕ) (b : Fin 6) (k3 : ℕ) : RatFunc ℚ :=
  let N := v^n
  let Z := (v^k3)^2
  let p := 1/(v^4*N^2)
  let s := 1/v^2
  let u : RatFunc ℚ := 1/2
  ![1,1/(Z-p),1/(Z-s),1/(Z-s)^2,1/(Z-u),1/Z] b

def ordinaryMoments1044 (n : ℕ) : Fin 1044 → RatFunc ℚ :=
  LowerFirstMomentRelations811.sixMomentBanks v n (momentWeights n)

/-- Exactly the physical finite sum, without any transport or zero premise. -/
theorem physical_readout (n : ℕ) :
    ordinaryMoments1044 n 0 =
      ∑ k3 ∈ Finset.range (n+1),
        ThirdCoupledSource811.actualCoupled174 v n k3 0 := by
  change (∑ k3 ∈ Finset.range (n+1),
    (1 : RatFunc ℚ)*ThirdCoupledSource811.actualCoupled174 v n k3 0)=_
  simp only [one_mul]

/-- Twenty-four actual ordinary-moment relations at every natural color. -/
theorem actual_ordinary_self_child (n : ℕ) (b : Fin 6) (t : Fin 4) :
    ordinaryMoments1044 n
      ((finProdFinEquiv : Fin 6 × Fin 174 ≃ Fin 1044)
        (b,LowerFirstMomentRelations811.lowerSlot 5 t))=
      LowerFirstSource811.childCoefficient v (v^n)*ordinaryMoments1044 n
        ((finProdFinEquiv : Fin 6 × Fin 174 ≃ Fin 1044)
          (b,LowerFirstMomentRelations811.lowerSlot 7 t)) := by
  letI := TerminalFirstFormalSource811.parameter_generic
  exact LowerFirstMomentRelations811.actual_six_bank_self_child
    v n (momentWeights n) b t

/-- Four actual lower-block relations, including color zero. -/
theorem actual_lower_self_child (n : ℕ) (t : Fin 4) :
    ThirdCoupledSource811.actualCoupled174 v n 0
      (LowerFirstMomentRelations811.lowerSlot 5 t)=
      LowerFirstSource811.childCoefficient v (v^n)*
        ThirdCoupledSource811.actualCoupled174 v n 0
          (LowerFirstMomentRelations811.lowerSlot 7 t) := by
  letI := TerminalFirstFormalSource811.parameter_generic
  exact LowerFirstMomentRelations811.actual_lower_zero_self_child v n t

#print axioms physical_readout
#print axioms actual_ordinary_self_child
#print axioms actual_lower_self_child
end
end JonesRec.Holonomic.LowerFirstFormalMoments811

import JonesRec.Holonomic.ThirdSourceTensorTopFamilySupport811

/-! A structural singleton-row law for all six actual odd incident rows,
shared by both primitive kinds. No rational cancellation or source guards. -/
namespace JonesRec.Holonomic.ThirdSourceTensorTopOddSupport811
open ThirdSourceTensorCanonicalBinding811 ThirdSourceTensorTopDiagonalReuse811
open ThirdSourceTensorR2C5Actual811 ThirdSourceTensorTopFamilySupport811
noncomputable section
variable {K : Type*} [Field K]
set_option autoImplicit false

theorem odd_pair (family : Fin 6) :
    oddColumn family = diagonalCore family 1 := by fin_cases family <;> rfl

theorem actual_odd_off (kind : Fin 2) (family : Fin 6) (s : Fin 22)
    (v N Y Z : K) (hs : s ≠ oddColumn family) :
    coreWeight kind v N Y Z (oddColumn family) s = 0 := by
  have hr : coreBits (oddColumn family) = (diagonalNode family,1) := by
    fin_cases family <;> rfl
  by_cases hnode : (coreBits s).1 = diagonalNode family
  · have hnot : (coreBits s).2 ≠ 1 := by
      intro h1
      apply hs
      apply (finProdFinEquiv : Fin 11 × Fin 2 ≃ Fin 22).symm.injective
      exact (Prod.ext hnode h1).trans hr.symm
    have h0 : (coreBits s).2 = 0 := by
      apply Fin.ext
      have hlt := (coreBits s).2.isLt
      have hn : (coreBits s).2.val ≠ 1 := by
        intro he
        exact hnot (Fin.ext he)
      omega
    exact ThirdSourceTensorCanonicalBinding811.coreWeight_lower_leaf_zero kind v N Y Z
      (oddColumn family) s (by rw [hr]) h0
  · rw [odd_pair]
    exact actual_core_family_off kind family 1 s v N Y Z hnode

theorem actual_odd_row (kind : Fin 2) (family : Fin 6) (v N Y Z : K) :
    coreWeight kind v N Y Z (oddColumn family) = fun s =>
      if s=oddColumn family then coreWeight kind v N Y Z (oddColumn family) (oddColumn family) else 0 := by
  funext s
  by_cases hs : s=oddColumn family
  · simp [hs]
  · simp [hs,actual_odd_off kind family s v N Y Z hs]

#print axioms actual_odd_row
end
end JonesRec.Holonomic.ThirdSourceTensorTopOddSupport811

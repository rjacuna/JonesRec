import JonesRec.Holonomic.ThirdSourceTensorR2C5Actual811
import JonesRec.Holonomic.ThirdSourceTensorCanonicalSupport811

namespace JonesRec.Holonomic.ThirdSourceTensorTopFamilySupport811
open ThirdSourceTensorCanonicalBinding811 ThirdSourceTensorTopDiagonalReuse811
noncomputable section
variable {K : Type*} [Field K]
set_option maxHeartbeats 2000000

theorem actual_scalar_family (kind : Fin 2) (family : Fin 6) (j : Fin 11)
    (v N Y : K) :
    scalarMatrix kind v N Y (diagonalNode family) j =
      if j=diagonalNode family then
        SecondSourceTwoPrimitiveCanceled811.weightedIndex kind v N Y *
          RankFourPrimitive811.topMultiplier v N Y else 0 := by
  fin_cases family <;> fin_cases j <;>
    simp [diagonalNode,scalarMatrix,directScalar,childScalar,SecondSourceDirectVolume811.incidentMatrix]

theorem actual_core_family_off (kind : Fin 2) (family : Fin 6) (leaf : Fin 2)
    (s : Fin 22) (v N Y Z : K)
    (hs : (coreBits s).1 ≠ diagonalNode family) :
    coreWeight kind v N Y Z (diagonalCore family leaf) s = 0 := by
  have hr : coreBits (diagonalCore family leaf) = (diagonalNode family,leaf) := by
    simp [coreBits,diagonalCore]
  have hsr : s ≠ diagonalCore family leaf := by
    intro he
    rw [he,hr] at hs
    exact hs rfl
  simp [coreWeight,coreProduct,hr,actual_scalar_family,hs,hsr]
#print axioms actual_scalar_family
#print axioms actual_core_family_off
end
end JonesRec.Holonomic.ThirdSourceTensorTopFamilySupport811

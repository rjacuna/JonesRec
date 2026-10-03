import JonesRec.Holonomic.ThirdSourceTensorR11C5Arithmetic811
import JonesRec.Holonomic.ThirdSourceTensorR2C5Actual811

namespace JonesRec.Holonomic.ThirdSourceTensorR11C5Actual811
open ThirdSourceTensorR11C5Arithmetic811 ThirdSourceTensorCanonicalBinding811
open ThirdSourceTensorSelectedBinding811 ThirdSourceTensorNodeAffine811
noncomputable section
variable {K : Type*} [Field K] [Algebra ℚ K]
set_option autoImplicit false
set_option maxHeartbeats 2000000

theorem actual_selected (v N Y Z : K) :
    coreSelected v N Y 48 5 = right_numerator0 v N Y Z / right_denominator0 v N Y Z := by
  exact ThirdSourceTensorR2C5Actual811.actual_selected48 v N Y Z

theorem actual_linear (v N Y Z : K) (hOuter : ThirdSourceIndex811.Regular v N 1 Z)
    (hMoment : ThirdSourceMoments811.Regular v N Y) (hY : Y ≠ 0) :
    coreWeight 0 v N Y Z 5 5 = right_numerator1 v N Y Z / right_denominator1 v N Y Z := by
  exact ThirdSourceTensorR2C5Actual811.actual_weight055 v N Y Z hOuter hMoment hY

theorem actual_zero (v N Y Z : K) (hOuter : ThirdSourceIndex811.Regular v N 1 Z)
    (hMoment : ThirdSourceMoments811.Regular v N Y) (hY : Y ≠ 0) :
    coreWeight 1 v N Y Z 5 5 = right_numerator2 v N Y Z / right_denominator2 v N Y Z := by
  exact ThirdSourceTensorR2C5Actual811.actual_weight155 v N Y Z hOuter hMoment hY

theorem target_denominator_factor (v N Y Z : K) :
    right_denominator3 v N Y Z = N^2*(N^2-Z)*(v^2*Z-1)^2*(v^6*N^4-1)*(v^2*Y-1) := by
  simp [right_denominator3,xs,Recon.PolynomialCircuit.eval]
  ring

theorem actual_target (v N Y Z : K) (hOuter : ThirdSourceIndex811.Regular v N 1 Z)
    (hMoment : ThirdSourceMoments811.Regular v N Y) :
    right_numerator3 v N Y Z / right_denominator3 v N Y Z =
      (b0 v N Z+v^2*b1 v N Z)*ThirdSourceMoments811.literalShape v N Y 2 := by
  rw [target_denominator_factor]
  simp [right_numerator3,xs,Recon.PolynomialCircuit.eval,b0,b1,
    ThirdSourceMoments811.literalShape,ThirdSourceMoments811.literalNumerator,
    ThirdSourceMoments811.literalDenominator,ThirdSourceIndex811.indexFactor,
    ThirdSourceIndex811.leafFlat,ChannelState811.upper]
  field_simp [hOuter.v_ne,hOuter.N_ne,hOuter.x3_ne,hOuter.quantum,hOuter.self,
    hOuter.mixed,hOuter.interior,hOuter.color3,hMoment.self] <;> ring

def coefficient (i : Fin 3) (v N Y Z : K) : K :=
  left_numerator v N Y Z i.castSucc / left_denominator v N Y Z i.castSucc

theorem coefficient_independent (i : Fin 3) (v N Y Z : K) :
    coefficient i v N Y Z = coefficient i v N 1 Z := by
  fin_cases i <;> rfl

theorem actual_balance (v N Y Z : K) (hOuter : ThirdSourceIndex811.Regular v N 1 Z)
    (hMoment : ThirdSourceMoments811.Regular v N Y) (hY : Y ≠ 0)
    (hProjection : ThirdSourceGuard811.ProjectionRegular v N Z) :
    coefficient 0 v N Y Z * coreSelected v N Y 48 5+
      coefficient 1 v N Y Z * coreWeight 0 v N Y Z 5 5+
      coefficient 2 v N Y Z * coreWeight 1 v N Y Z 5 5 =
      (b0 v N Z+v^2*b1 v N Z)*ThirdSourceMoments811.literalShape v N Y 2 := by
  have h := original_fraction_balance v N Y Z hOuter hMoment hY hProjection
  simp only [Fin.sum_univ_succ,left_numerator,left_denominator,right_numerator,
    right_denominator,Matrix.cons_val_zero,Matrix.cons_val_succ] at h
  rw [← actual_selected,← actual_linear v N Y Z hOuter hMoment hY,
    ← actual_zero v N Y Z hOuter hMoment hY,actual_target v N Y Z hOuter hMoment] at h
  simp [left_numerator3,left_denominator3,xs,Recon.PolynomialCircuit.eval] at h
  unfold coefficient
  simp [left_numerator,left_denominator,Fin.castSucc]
  linear_combination h

theorem actual_sixfold_balance (family : Fin 6) (v N Y Z : K)
    (hOuter : ThirdSourceIndex811.Regular v N 1 Z)
    (hMoment : ThirdSourceMoments811.Regular v N Y) (hY : Y ≠ 0)
    (hProjection : ThirdSourceGuard811.ProjectionRegular v N Z) :
    coefficient 0 v N Y Z * coreSelected v N Y (ThirdSourceTensorR2C5Actual811.selectedRow family)
      (ThirdSourceTensorR2C5Actual811.oddColumn family)+
    coefficient 1 v N Y Z * coreWeight 0 v N Y Z (ThirdSourceTensorR2C5Actual811.oddColumn family)
      (ThirdSourceTensorR2C5Actual811.oddColumn family)+
    coefficient 2 v N Y Z * coreWeight 1 v N Y Z (ThirdSourceTensorR2C5Actual811.oddColumn family)
      (ThirdSourceTensorR2C5Actual811.oddColumn family) =
      (b0 v N Z+v^2*b1 v N Z)*ThirdSourceMoments811.literalShape v N Y 2 := by
  have hs : coreSelected v N Y (ThirdSourceTensorR2C5Actual811.selectedRow family)
      (ThirdSourceTensorR2C5Actual811.oddColumn family) = coreSelected v N Y 48 5 := by
    fin_cases family <;> rfl
  have ho : ThirdSourceTensorR2C5Actual811.oddColumn family =
      ThirdSourceTensorTopDiagonalReuse811.diagonalCore family 1 := by
    fin_cases family <;> rfl
  rw [hs,ho,ThirdSourceTensorTopDiagonalReuse811.actual_diagonal_weight 0 family 1,
    ThirdSourceTensorTopDiagonalReuse811.actual_diagonal_weight 1 family 1]
  exact actual_balance v N Y Z hOuter hMoment hY hProjection

#print axioms actual_target
#print axioms actual_sixfold_balance
end
end JonesRec.Holonomic.ThirdSourceTensorR11C5Actual811

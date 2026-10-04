import JonesRec.Holonomic.ThirdSourceCanonicalCoefficient811.CommonDenominatorR18C7.Fractions
import JonesRec.Holonomic.ThirdSourceCanonicalCoefficient811.CommonDenominatorR18C5.TopBindings
import JonesRec.Holonomic.ThirdSourceTensorUnitCross57Binding811
import JonesRec.Holonomic.ThirdSourceTensorTopDiagonalReuse811
namespace JonesRec.Holonomic.ThirdSourceCanonicalCoefficient811.CommonDenominatorR18C7.SourceBindings
open Fractions ThirdSourceTensorCanonicalBinding811 ThirdSourceTensorUnitCross57Binding811
noncomputable section
variable {K : Type*} [Field K] [Algebra ℚ K]
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 3000000

theorem fraction_weight077 (v N Z Y : K) (hOuter : ThirdSourceIndex811.Regular v N 1 Z)
    (hMoment : ThirdSourceMoments811.Regular v N Y) (hY : Y≠0) :
    c v N Z Y 0/d v N Z Y 0=coreWeight 0 v N Y Z 7 7 := by
  have h := ThirdSourceTensorTopDiagonalReuse811.actual_diagonal_weight 0 1 1 v N Y Z
  change coreWeight 0 v N Y Z 7 7=coreWeight 0 v N Y Z 5 5 at h
  rw [h]
  change CommonDenominatorR18C5.Fractions.c v N Z Y 0 / CommonDenominatorR18C5.Fractions.d v N Z Y 0 = _
  exact CommonDenominatorR18C5.TopBindings.fraction_weight055 v N Z Y hOuter hMoment hY

theorem fraction_weight177 (v N Z Y : K) (hOuter : ThirdSourceIndex811.Regular v N 1 Z)
    (hMoment : ThirdSourceMoments811.Regular v N Y) (hY : Y≠0) :
    c v N Z Y 3/d v N Z Y 3=coreWeight 1 v N Y Z 7 7 := by
  have h := ThirdSourceTensorTopDiagonalReuse811.actual_diagonal_weight 1 1 1 v N Y Z
  change coreWeight 1 v N Y Z 7 7=coreWeight 1 v N Y Z 5 5 at h
  rw [h]
  change CommonDenominatorR18C5.Fractions.c v N Z Y 3 / CommonDenominatorR18C5.Fractions.d v N Z Y 3 = _
  exact CommonDenominatorR18C5.TopBindings.fraction_weight155 v N Z Y hOuter hMoment hY

theorem denominator1_factor (v N Z Y : K) : d v N Z Y 1 = v^6*N^6*(v^2*Y-1)^2 := by
  dsimp [d,Recon.PolynomialCircuit.eval]
  ring!
theorem denominator2_factor (v N Z Y : K) : d v N Z Y 2 = v^2*N^4*(v^2*Y-1)^2 := by
  dsimp [d,Recon.PolynomialCircuit.eval]
  ring!

theorem fraction_weight17 (v N Z Y : K) (hOuter : ThirdSourceIndex811.Regular v N 1 Z)
    (hMoment : ThirdSourceMoments811.Regular v N Y) (hY : Y≠0) :
    c v N Z Y 1/d v N Z Y 1=coreWeight 1 v N Y Z 1 7 := by
  rw [source1 v N Y Z hOuter hY,CommonDenominatorR18C5.WeightBindings.actual_weight15 v N Y Z hOuter hMoment hY,
    denominator1_factor]
  simp [c,Recon.PolynomialCircuit.eval,multiplier]
  field_simp [hOuter.v_ne,hOuter.N_ne,hOuter.color3,hMoment.self]
  ring

theorem fraction_weight37 (v N Z Y : K) (hOuter : ThirdSourceIndex811.Regular v N 1 Z)
    (hMoment : ThirdSourceMoments811.Regular v N Y) (hY : Y≠0) :
    c v N Z Y 2/d v N Z Y 2=coreWeight 1 v N Y Z 3 7 := by
  rw [source3 v N Y Z,CommonDenominatorR18C5.WeightBindings.actual_weight35 v N Y Z hOuter hMoment hY,
    denominator2_factor]
  simp [c,Recon.PolynomialCircuit.eval,multiplier]
  field_simp [hOuter.v_ne,hOuter.N_ne,hOuter.color3,hMoment.self]
  ring
#print axioms fraction_weight077
#print axioms fraction_weight177
#print axioms fraction_weight17
#print axioms fraction_weight37
end
end JonesRec.Holonomic.ThirdSourceCanonicalCoefficient811.CommonDenominatorR18C7.SourceBindings

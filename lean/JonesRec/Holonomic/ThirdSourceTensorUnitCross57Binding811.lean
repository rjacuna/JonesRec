import JonesRec.Holonomic.ThirdSourceCanonicalCoefficient811.CommonDenominatorR18C5.WeightBindings
namespace JonesRec.Holonomic.ThirdSourceTensorUnitCross57Binding811
open ThirdSourceTensorCanonicalBinding811 FirstK2CoefficientRecipes811 SecondSourceTwoPrimitiveCanceled811
noncomputable section
variable {K : Type*} [Field K]
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 3000000

def multiplier (v N : K) : K := v^2*N^2-1/(v^4*N^2)

theorem source1 (v N Y Z : K) (hOuter : ThirdSourceIndex811.Regular v N 1 Z)
    (hY : Y≠0) :
    coreWeight 1 v N Y Z 1 7 = -multiplier v N * coreWeight 1 v N Y Z 1 5 := by
  change (-numerator3 v N Y/(v^2*Y*N^2*reducedDenominator3 v N Y))*
    ThirdSourceIndex811.nodeFlat v N Z Y 1 1 - 0 =
    -multiplier v N*((-numerator2 v N Y/(v^2*Y*N^2*reducedDenominator2 v N Y))*
    ThirdSourceIndex811.nodeFlat v N Z Y 1 1 - 0)
  simp only [sub_zero]
  have hs : -numerator3 v N Y/(v^2*Y*N^2*reducedDenominator3 v N Y) =
      -multiplier v N*(-numerator2 v N Y/(v^2*Y*N^2*reducedDenominator2 v N Y)) := by
    unfold numerator3 numerator2 reducedDenominator3 reducedDenominator2 multiplier
    field_simp [hOuter.v_ne,hOuter.N_ne,hY,hOuter.quantum,hOuter.color3]
  rw [hs]
  ring

theorem source3 (v N Y Z : K) :
    coreWeight 1 v N Y Z 3 7 = -multiplier v N * coreWeight 1 v N Y Z 3 5 := by
  change weightedIndex 1 v N Y *
    (SecondSourceDirectVolume811.topCoefficient v N Y*(v^2*N^2-1/(v^4*N^2))) *
    ThirdSourceIndex811.nodeFlat v N Z Y 1 1 - 0 =
    -multiplier v N*(weightedIndex 1 v N Y *
      (-SecondSourceDirectVolume811.topCoefficient v N Y)*
      ThirdSourceIndex811.nodeFlat v N Z Y 1 1 - 0)
  unfold multiplier
  ring
#print axioms source1
#print axioms source3
end
end JonesRec.Holonomic.ThirdSourceTensorUnitCross57Binding811

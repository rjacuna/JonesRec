import JonesRec.Holonomic.ThirdSourceCanonicalCoefficient811.CommonDenominatorR18C13.Fractions
import JonesRec.Holonomic.ThirdSourceCanonicalCoefficient811.CommonDenominatorR18C11.SourceBindings
import JonesRec.Holonomic.ThirdSourceTensorUnitWeight113Binding811
import JonesRec.Holonomic.ThirdSourceTensorUnitWeight913Binding811
import JonesRec.Holonomic.ThirdSourceTensorUnitWeight1313Binding811
namespace JonesRec.Holonomic.ThirdSourceCanonicalCoefficient811.CommonDenominatorR18C13.SourceBindings
open Fractions ThirdSourceTensorCanonicalBinding811 ThirdSourceTensorSelectedBinding811
noncomputable section
variable {K : Type*} [Field K]
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 3000000

theorem fraction_selected38 (v N Z Y : K) :
    c v N Z Y 0/d v N Z Y 0=coreSelected v N Y 38 13 := by
  change CommonDenominatorR18C11.Fractions.c v N Z Y 0/CommonDenominatorR18C11.Fractions.d v N Z Y 0=coreSelected v N Y 36 11
  exact CommonDenominatorR18C11.SourceBindings.fraction_selected36 v N Z Y

theorem fraction_selected56 (v N Z Y : K) :
    c v N Z Y 1/d v N Z Y 1=coreSelected v N Y 56 13 := by
  change CommonDenominatorR18C11.Fractions.c v N Z Y 1/CommonDenominatorR18C11.Fractions.d v N Z Y 1=coreSelected v N Y 54 11
  exact CommonDenominatorR18C11.SourceBindings.fraction_selected54 v N Z Y

theorem fraction_weight113 (v N Z Y : K) (hOuter : ThirdSourceIndex811.Regular v N 1 Z)
    (hMoment : ThirdSourceMoments811.Regular v N Y) (hY : Y≠0) :
    c v N Z Y 2/d v N Z Y 2=coreWeight 1 v N Y Z 1 13 := by
  rw [ThirdSourceTensorUnitWeight113Binding811.actual_weight113 v N Y Z hOuter hMoment hY]
  dsimp [c,d,Recon.PolynomialCircuit.eval]
  congr 1 <;> ring!

theorem fraction_weight913 (v N Z Y : K) (hOuter : ThirdSourceIndex811.Regular v N 1 Z)
    (hMoment : ThirdSourceMoments811.Regular v N Y) (hY : Y≠0) :
    c v N Z Y 3/d v N Z Y 3=coreWeight 1 v N Y Z 9 13 := by
  rw [ThirdSourceTensorUnitWeight913Binding811.actual_weight913 v N Y Z hOuter hMoment hY]
  dsimp [c,d,Recon.PolynomialCircuit.eval]
  congr 1 <;> ring!

theorem fraction_weight1313 (v N Z Y : K) (hOuter : ThirdSourceIndex811.Regular v N 1 Z)
    (hMoment : ThirdSourceMoments811.Regular v N Y) (hY : Y≠0) :
    c v N Z Y 4/d v N Z Y 4=coreWeight 1 v N Y Z 13 13 := by
  rw [ThirdSourceTensorUnitWeight1313Binding811.actual_weight1313 v N Y Z hOuter hMoment hY]
  dsimp [c,d,Recon.PolynomialCircuit.eval]
  congr 1 <;> ring!

#print axioms fraction_selected38
#print axioms fraction_selected56
#print axioms fraction_weight113
#print axioms fraction_weight913
#print axioms fraction_weight1313
end
end JonesRec.Holonomic.ThirdSourceCanonicalCoefficient811.CommonDenominatorR18C13.SourceBindings

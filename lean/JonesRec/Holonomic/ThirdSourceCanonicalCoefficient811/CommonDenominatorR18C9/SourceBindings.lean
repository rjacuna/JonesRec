import JonesRec.Holonomic.ThirdSourceCanonicalCoefficient811.CommonDenominatorR18C9.Fractions
import JonesRec.Holonomic.ThirdSourceCanonicalCoefficient811.CommonDenominatorR18C11.SourceBindings
import JonesRec.Holonomic.ThirdSourceTensorUnitWeight19Binding811
import JonesRec.Holonomic.ThirdSourceTensorUnitWeight9Binding811
namespace JonesRec.Holonomic.ThirdSourceCanonicalCoefficient811.CommonDenominatorR18C9.SourceBindings
open Fractions ThirdSourceTensorCanonicalBinding811 ThirdSourceTensorSelectedBinding811
noncomputable section
variable {K : Type*} [Field K]
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 3000000

theorem fraction_selected34 (v N Z Y : K) :
    c v N Z Y 0/d v N Z Y 0=coreSelected v N Y 34 9 := by
  change CommonDenominatorR18C11.Fractions.c v N Z Y 0/CommonDenominatorR18C11.Fractions.d v N Z Y 0=coreSelected v N Y 36 11
  exact CommonDenominatorR18C11.SourceBindings.fraction_selected36 v N Z Y

theorem fraction_selected52 (v N Z Y : K) :
    c v N Z Y 1/d v N Z Y 1=coreSelected v N Y 52 9 := by
  change CommonDenominatorR18C11.Fractions.c v N Z Y 1/CommonDenominatorR18C11.Fractions.d v N Z Y 1=coreSelected v N Y 54 11
  exact CommonDenominatorR18C11.SourceBindings.fraction_selected54 v N Z Y

theorem fraction_weight19 (v N Z Y : K) (hOuter : ThirdSourceIndex811.Regular v N 1 Z)
    (hMoment : ThirdSourceMoments811.Regular v N Y) (hY : Y≠0) :
    c v N Z Y 2/d v N Z Y 2=coreWeight 1 v N Y Z 1 9 := by
  rw [ThirdSourceTensorUnitWeight19Binding811.actual_weight19 v N Y Z hOuter hMoment hY]
  dsimp [c,d,Recon.PolynomialCircuit.eval]
  congr 1 <;> ring!

theorem fraction_weight99 (v N Z Y : K) (hOuter : ThirdSourceIndex811.Regular v N 1 Z)
    (hMoment : ThirdSourceMoments811.Regular v N Y) (hY : Y≠0) :
    c v N Z Y 3/d v N Z Y 3=coreWeight 1 v N Y Z 9 9 := by
  rw [ThirdSourceTensorUnitWeight9Binding811.actual_weight99 v N Y Z hOuter hMoment hY]
  dsimp [c,d,Recon.PolynomialCircuit.eval,ThirdSourceTensorUnitWeight9Binding811.normalized99,ThirdSourceTensorUnitWeight9Scalar811.normalized99]
  congr 1 <;> ring!

theorem fraction_weight119 (v N Z Y : K) (hOuter : ThirdSourceIndex811.Regular v N 1 Z)
    (hMoment : ThirdSourceMoments811.Regular v N Y) (hY : Y≠0) :
    c v N Z Y 4/d v N Z Y 4=coreWeight 1 v N Y Z 11 9 := by
  rw [ThirdSourceTensorUnitWeight9Binding811.actual_weight119 v N Y Z hOuter hMoment hY]
  dsimp [c,d,Recon.PolynomialCircuit.eval]
  congr 1 <;> ring!

theorem fraction_weight139 (v N Z Y : K) (hOuter : ThirdSourceIndex811.Regular v N 1 Z)
    (hMoment : ThirdSourceMoments811.Regular v N Y) (hY : Y≠0) :
    c v N Z Y 5/d v N Z Y 5=coreWeight 1 v N Y Z 13 9 := by
  rw [ThirdSourceTensorUnitWeight9Binding811.same_weight139]
  change c v N Z Y 4/d v N Z Y 4=_
  exact fraction_weight119 v N Z Y hOuter hMoment hY
#print axioms fraction_selected34
#print axioms fraction_selected52
#print axioms fraction_weight19
#print axioms fraction_weight99
#print axioms fraction_weight119
#print axioms fraction_weight139
end
end JonesRec.Holonomic.ThirdSourceCanonicalCoefficient811.CommonDenominatorR18C9.SourceBindings

import JonesRec.Holonomic.ThirdSourceCanonicalCoefficient811.CommonDenominatorR18C11.Fractions
import JonesRec.Holonomic.ThirdSourceTensorUnitWeight111Binding811
import JonesRec.Holonomic.ThirdSourceTensorWeightPilot811
namespace JonesRec.Holonomic.ThirdSourceCanonicalCoefficient811.CommonDenominatorR18C11.SourceBindings
open Fractions ThirdSourceTensorCanonicalBinding811 ThirdSourceTensorSelectedBinding811 ThirdSourceMoments811
noncomputable section
variable {K : Type*} [Field K]
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 3000000

theorem fraction_selected36 (v N Z Y : K) : c v N Z Y 0 / d v N Z Y 0 = coreSelected v N Y 36 11 := by
  change _ = v^2/(v^2*Y-1)
  norm_num [c,d,Recon.PolynomialCircuit.eval,Matrix.cons_val,Fin.succ,
    literalShape,literalNumerator,literalDenominator]
  congr 1 <;> ring!

theorem fraction_selected54 (v N Z Y : K) : c v N Z Y 1 / d v N Z Y 1 = coreSelected v N Y 54 11 := by
  change _ = v^4/(v^4*Y^2-2*v^2*Y+1)
  norm_num [c,d,Recon.PolynomialCircuit.eval,Matrix.cons_val,Fin.succ,
    literalShape,literalNumerator,literalDenominator]
  congr 1 <;> ring!
theorem fraction_weight111 (v N Z Y : K) (hOuter : ThirdSourceIndex811.Regular v N 1 Z)
    (hMoment : ThirdSourceMoments811.Regular v N Y) (hY : Y≠0) :
    c v N Z Y 2/d v N Z Y 2=coreWeight 1 v N Y Z 1 11 := by
  rw [ThirdSourceTensorUnitWeight111Binding811.actual_weight111 v N Y Z hOuter hMoment hY]
  dsimp [c,d,Recon.PolynomialCircuit.eval]
  congr 1 <;> ring!

theorem fraction_weight1111 (v N Z Y : K) (hOuter : ThirdSourceIndex811.Regular v N 1 Z)
    (hMoment : ThirdSourceMoments811.Regular v N Y) (hY : Y≠0) :
    c v N Z Y 3/d v N Z Y 3=coreWeight 1 v N Y Z 11 11 := by
  rw [ThirdSourceTensorWeightPilot811.actual_weight11 v N Y Z hOuter.v_ne hOuter.N_ne hY hOuter.quantum hMoment.self hMoment.mixed]
  dsimp [c,d,Recon.PolynomialCircuit.eval,ThirdSourceTensorWeightPilot811.normalizedWeight11]
  congr 1 <;> ring!
#print axioms fraction_selected36
#print axioms fraction_selected54
#print axioms fraction_weight111
#print axioms fraction_weight1111
end
end JonesRec.Holonomic.ThirdSourceCanonicalCoefficient811.CommonDenominatorR18C11.SourceBindings

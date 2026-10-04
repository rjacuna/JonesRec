import JonesRec.Holonomic.ThirdSourceTensorUnitWeight15Binding811
import JonesRec.Holonomic.ThirdSourceCanonicalCoefficient811.CommonDenominatorR18C15.Fractions
namespace JonesRec.Holonomic.ThirdSourceCanonicalCoefficient811.CommonDenominatorR18C15.SourceBindings
open Fractions
noncomputable section
variable {K : Type*} [Field K]
set_option maxHeartbeats 1000000
set_option maxRecDepth 100000
theorem fraction_linear15 (v N Y Z : K) (ho : ThirdSourceIndex811.Regular v N 1 Z)
    (hm : ThirdSourceMoments811.Regular v N Y) (hY : Y≠0) :
    c v N Z Y 0 / d v N Z Y 0 =
      ThirdSourceTensorCanonicalBinding811.coreWeight 0 v N Y Z 15 15 := by
  rw [ThirdSourceTensorUnitWeight15Binding811.actual_linear15 v N Y Z ho hm hY]
  dsimp [c,d,Recon.PolynomialCircuit.eval]
  congr 1 <;> ring!
#print axioms fraction_linear15
theorem fraction_weight115 (v N Y Z : K) (ho : ThirdSourceIndex811.Regular v N 1 Z)
    (hm : ThirdSourceMoments811.Regular v N Y) (hY : Y≠0) :
    c v N Z Y 1 / d v N Z Y 1 =
      ThirdSourceTensorCanonicalBinding811.coreWeight 1 v N Y Z 1 15 := by
  rw [ThirdSourceTensorUnitWeight15Binding811.actual_weight115 v N Y Z ho hm hY]
  dsimp [c,d,Recon.PolynomialCircuit.eval]
  congr 1 <;> ring!
#print axioms fraction_weight115
theorem fraction_weight915 (v N Y Z : K) (ho : ThirdSourceIndex811.Regular v N 1 Z)
    (hm : ThirdSourceMoments811.Regular v N Y) (hY : Y≠0)
    (hc1 : v^2*N^2-1≠0) (hc2 : v^4*N^2-1≠0) :
    c v N Z Y 2 / d v N Z Y 2 =
      ThirdSourceTensorCanonicalBinding811.coreWeight 1 v N Y Z 9 15 := by
  rw [ThirdSourceTensorUnitWeight15Binding811.actual_weight915 v N Y Z ho hm hY hc1 hc2]
  dsimp [c,d,Recon.PolynomialCircuit.eval]
  congr 1 <;> ring!
#print axioms fraction_weight915
theorem fraction_weight1115 (v N Y Z : K) (ho : ThirdSourceIndex811.Regular v N 1 Z)
    (hm : ThirdSourceMoments811.Regular v N Y) (hY : Y≠0) :
    c v N Z Y 3 / d v N Z Y 3 =
      ThirdSourceTensorCanonicalBinding811.coreWeight 1 v N Y Z 11 15 := by
  rw [ThirdSourceTensorUnitWeight15Binding811.actual_weight1115 v N Y Z ho hm hY]
  dsimp [c,d,Recon.PolynomialCircuit.eval]
  congr 1 <;> ring!
#print axioms fraction_weight1115
theorem fraction_weight1315 (v N Y Z : K) (ho : ThirdSourceIndex811.Regular v N 1 Z)
    (hm : ThirdSourceMoments811.Regular v N Y) (hY : Y≠0) :
    c v N Z Y 4 / d v N Z Y 4 =
      ThirdSourceTensorCanonicalBinding811.coreWeight 1 v N Y Z 13 15 := by
  rw [ThirdSourceTensorUnitWeight15Binding811.actual_weight1315 v N Y Z ho hm hY]
  dsimp [c,d,Recon.PolynomialCircuit.eval]
  congr 1 <;> ring!
#print axioms fraction_weight1315
theorem fraction_weight1515 (v N Y Z : K) (ho : ThirdSourceIndex811.Regular v N 1 Z)
    (hm : ThirdSourceMoments811.Regular v N Y) (hY : Y≠0) :
    c v N Z Y 5 / d v N Z Y 5 =
      ThirdSourceTensorCanonicalBinding811.coreWeight 1 v N Y Z 15 15 := by
  rw [ThirdSourceTensorUnitWeight15Binding811.actual_weight1515 v N Y Z ho hm hY]
  dsimp [c,d,Recon.PolynomialCircuit.eval]
  congr 1 <;> ring!
#print axioms fraction_weight1515
end
end JonesRec.Holonomic.ThirdSourceCanonicalCoefficient811.CommonDenominatorR18C15.SourceBindings

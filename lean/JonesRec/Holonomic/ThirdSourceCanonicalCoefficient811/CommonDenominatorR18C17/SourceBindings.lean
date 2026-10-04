import JonesRec.Holonomic.ThirdSourceTensorUnitWeight17Binding811
import JonesRec.Holonomic.ThirdSourceCanonicalCoefficient811.CommonDenominatorR18C17.Fractions
namespace JonesRec.Holonomic.ThirdSourceCanonicalCoefficient811.CommonDenominatorR18C17.SourceBindings
open Fractions
noncomputable section
variable {K : Type*} [Field K]
set_option maxHeartbeats 1000000
set_option maxRecDepth 100000
theorem fraction_linear17 (v N Y Z : K) (ho : ThirdSourceIndex811.Regular v N 1 Z)
    (hm : ThirdSourceMoments811.Regular v N Y) (hY : Y≠0) :
    c v N Z Y 0/d v N Z Y 0=ThirdSourceTensorCanonicalBinding811.coreWeight 0 v N Y Z 17 17 := by
  rw [
    ThirdSourceTensorUnitWeight17Structure811.same_diagonal 0,
    ThirdSourceTensorUnitWeight15Binding811.actual_linear15 v N Y Z ho hm hY]
  dsimp [c,d,Recon.PolynomialCircuit.eval]
  congr 1 <;> ring!
#print axioms fraction_linear17
theorem fraction_weight117 (v N Y Z : K) (ho : ThirdSourceIndex811.Regular v N 1 Z)
    (hm : ThirdSourceMoments811.Regular v N Y) (hY : Y≠0) :
    c v N Z Y 1/d v N Z Y 1=ThirdSourceTensorCanonicalBinding811.coreWeight 1 v N Y Z 1 17 := by
  rw [
    ThirdSourceTensorUnitWeight17Binding811.actual_weight117 v N Y Z ho hm hY]
  dsimp [c,d,Recon.PolynomialCircuit.eval]
  congr 1 <;> ring!
#print axioms fraction_weight117
theorem fraction_weight1117 (v N Y Z : K) (ho : ThirdSourceIndex811.Regular v N 1 Z)
    (hm : ThirdSourceMoments811.Regular v N Y) (hY : Y≠0) :
    c v N Z Y 2/d v N Z Y 2=ThirdSourceTensorCanonicalBinding811.coreWeight 1 v N Y Z 11 17 := by
  rw [
    ThirdSourceTensorUnitWeight17Binding811.actual_weight1117 v N Y Z ho hm hY]
  dsimp [c,d,Recon.PolynomialCircuit.eval]
  congr 1 <;> ring!
#print axioms fraction_weight1117
theorem fraction_weight1717 (v N Y Z : K) (ho : ThirdSourceIndex811.Regular v N 1 Z)
    (hm : ThirdSourceMoments811.Regular v N Y) (hY : Y≠0) :
    c v N Z Y 3/d v N Z Y 3=ThirdSourceTensorCanonicalBinding811.coreWeight 1 v N Y Z 17 17 := by
  rw [
    ThirdSourceTensorUnitWeight17Structure811.same_diagonal 1,
    ThirdSourceTensorUnitWeight15Binding811.actual_weight1515 v N Y Z ho hm hY]
  dsimp [c,d,Recon.PolynomialCircuit.eval]
  congr 1 <;> ring!
#print axioms fraction_weight1717
end
end JonesRec.Holonomic.ThirdSourceCanonicalCoefficient811.CommonDenominatorR18C17.SourceBindings

import JonesRec.Holonomic.ThirdSourceCanonicalCoefficient811.CommonDenominatorR18C3.Fractions
import JonesRec.Holonomic.ThirdSourceTensorSelectedBinding811
namespace JonesRec.Holonomic.ThirdSourceCanonicalCoefficient811.CommonDenominatorR18C3.SelectedBindings
open ThirdSourceTensorSelectedBinding811 ThirdSourceMoments811 Fractions
noncomputable section
variable {K : Type*} [Field K]
set_option maxRecDepth 100000
set_option maxHeartbeats 3000000

theorem selected30 (v N Z Y : K) : c v N Z Y 0 / d v N Z Y 0 = coreSelected v N Y 30 3 := by
  change _ = v^2/(v^2*Y-1)
  norm_num [c,d,Recon.PolynomialCircuit.eval,Matrix.cons_val,Fin.succ,
    literalShape,literalNumerator,literalDenominator]
  congr 1 <;> ring!

theorem selected46 (v N Z Y : K) : c v N Z Y 1 / d v N Z Y 1 = coreSelected v N Y 46 3 := by
  change _ = v^4/(v^4*Y^2-2*v^2*Y+1)
  norm_num [c,d,Recon.PolynomialCircuit.eval,Matrix.cons_val,Fin.succ,
    literalShape,literalNumerator,literalDenominator]
  congr 1 <;> ring!
#print axioms selected30
#print axioms selected46
end
end JonesRec.Holonomic.ThirdSourceCanonicalCoefficient811.CommonDenominatorR18C3.SelectedBindings

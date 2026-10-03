import JonesRec.Recon.RationalCircuitConstant
import JonesRec.Holonomic.ThirdSourceCanonicalCoefficient811.R0C0.Data
namespace JonesRec.Holonomic.ThirdSourceCanonicalCoefficient811.R0C0
open Recon.RationalCircuit
noncomputable section
variable {K : Type*} [Field K]
set_option maxRecDepth 100000
set_option maxHeartbeats 3000000
def C0 : Recon.PolynomialCircuit.Expr 3 := (.int (0))
theorem coefficient0_link : Recon.RationalCircuitConstant.cross left right=C0 := by rfl
theorem actual_coefficient0_zero (v N Z : K) :
    (Recon.PolynomialCircuitSplit.splitPolynomial ![v,N,Z] (cross left right)).coeff 0=0 := by
  rw [←Recon.RationalCircuitConstant.cross_coefficient,coefficient0_link]
  simp [C0,Recon.PolynomialCircuit.eval]
#print axioms actual_coefficient0_zero
end
end JonesRec.Holonomic.ThirdSourceCanonicalCoefficient811.R0C0

import JonesRec.Skein.K811PhysicalColorUpperDomain
import JonesRec.Holonomic.PhysicalSecondPrimitiveTopQuotients811.Guards
namespace JonesRec.Skein.K811PhysicalTerminalOriginalDomain
open K811PhysicalColorUpperSharedFractions
noncomputable section
variable {K : Type*} [Field K] [Algebra ℚ K]
theorem original_regular (v N Z : K) (h : UpperRegular v N Z) : Holonomic.PhysicalSecondPrimitiveTopQuotients811.Data.Regular v N (N^2) Z := by
  constructor
  intro i
  fin_cases i
  · change N^2 ≠ 0
    have hn : N ≠ 0 := by simpa [factor0,Recon.PolynomialCircuit.eval] using h.f0
    exact pow_ne_zero 2 hn
  · change N ≠ 0
    simpa [factor0,Recon.PolynomialCircuit.eval] using h.f0
  · change v ≠ 0
    simpa [factor1,Recon.PolynomialCircuit.eval] using h.f1
  · change -1+v^2*N ≠ 0
    simpa [factor2,Recon.PolynomialCircuit.eval] using h.f2
  · change 1+v^2*N ≠ 0
    simpa [factor3,Recon.PolynomialCircuit.eval] using h.f3
  · change -1+v^4*N^2*Z ≠ 0
    simpa [factor4,Recon.PolynomialCircuit.eval] using h.f4
  · change -1+2*Z ≠ 0
    simpa [factor5,Recon.PolynomialCircuit.eval] using h.f5
  · change -1+v*N ≠ 0
    simpa [factor11,Recon.PolynomialCircuit.eval] using h.f11
  · change 1+v*N ≠ 0
    simpa [factor12,Recon.PolynomialCircuit.eval] using h.f12
  · change -1+v^3*N^2 ≠ 0
    simpa [factor6,Recon.PolynomialCircuit.eval] using h.f6
  · change 1+v^3*N^2 ≠ 0
    simpa [factor7,Recon.PolynomialCircuit.eval] using h.f7
#print axioms original_regular
end
end JonesRec.Skein.K811PhysicalTerminalOriginalDomain

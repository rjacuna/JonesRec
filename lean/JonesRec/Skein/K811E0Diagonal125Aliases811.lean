import JonesRec.Skein.K811E0WholeLiteral811
namespace JonesRec.Skein.K811E0Diagonal125Aliases811
open K811E0WholeLiteral811 Holonomic.ThirdEndpointRational811
noncomputable section
variable {K : Type*} [Field K]
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem denominator_factor (v N : K) : Recon.RationalCircuit.eval ![v,N,1] denominator125 = (-1:K)*v^0*N^0*(v*N-1)*(v*N+1)* (v^2*N-1)*(v^2*N+1)*(v^3*N^2-1)^3*(v^3*N^2+1)^3 := by
  simp [denominator125,Recon.RationalCircuit.eval]
  ring
theorem fraction_diagonal (v N : K) (hv : v≠0) (hN : N≠0)
    (hA : v*N-1≠0) (hB : v*N+1≠0)
    (hC : v^2*N-1≠0) (hD : v^2*N+1≠0)
    (hE : v^3*N^2-1≠0) (hF : v^3*N^2+1≠0)
    (hTail : Regular v (v*N) ((v*N)^2)) :
    Recon.RationalCircuit.eval ![v,N,1] fraction125 =
      tailFraction v (v*N) ((v*N)^2) 0 * Holonomic.BornDiagonalLiteral811.value10 v N := by
  have hAr : 1-v*N≠0 := sub_ne_zero.mpr (sub_ne_zero.mp hA).symm
  have hLeaf : Recon.RationalCircuit.eval ![v,N,1] denominator125 ≠ 0 := by
    rw [denominator_factor]
    simp [hAr,hv,hN,hA,hB,hC,hD,hE,hF]
  have hOrig : Holonomic.BornDiagonalLiteral811.denominator10 v N ≠ 0 := by
    rw [Holonomic.BornDiagonalLiteral811.denominator10_factor]
    simp [hAr,hv,hN,hA,hB,hC,hD,hE,hF]
  have hTD := tail_denominators_ne v (v*N) ((v*N)^2) hTail 0
  have hFraction : Recon.RationalCircuit.eval ![v,N,1] fraction125 =
      Recon.RationalCircuit.eval ![v,N,1] numerator125 /
        Recon.RationalCircuit.eval ![v,N,1] denominator125 := by
    simp only [fraction125,Recon.RationalCircuit.eval,div_eq_mul_inv]
  rw [hFraction]
  unfold tailFraction Holonomic.BornDiagonalLiteral811.value10
  rw [div_mul_div_comm]
  apply (div_eq_div_iff hLeaf (mul_ne_zero hTD hOrig)).mpr
  simp [numerator125,denominator125,Recon.RationalCircuit.eval,tailNumerator,tailDenominator,
    Holonomic.BornDiagonalLiteral811.numerator10,Holonomic.BornDiagonalLiteral811.rawnumerator10,
    Holonomic.BornDiagonalLiteral811.denominator10,Holonomic.BornDiagonalLiteral811.rawdenominator10]
  ring
#print axioms denominator_factor
#print axioms fraction_diagonal
end
end JonesRec.Skein.K811E0Diagonal125Aliases811

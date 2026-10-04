import JonesRec.Skein.K811E0WholeLiteral811
namespace JonesRec.Skein.K811E0Diagonal124Aliases811
open K811E0WholeLiteral811 Holonomic.ThirdEndpointRational811
noncomputable section
variable {K : Type*} [Field K]
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem denominator_factor (v N : K) : Recon.RationalCircuit.eval ![v,N,1] denominator124 = (-1:K)*v^0*N^0*(v*N-1)*(v*N+1)*(v^3*N^2-1)^4*(v^3*N^2+1)^4 := by
  simp [denominator124,Recon.RationalCircuit.eval]
  ring
theorem fraction_diagonal (v N : K) (hv : v≠0) (hN : N≠0)
    (hA : v*N-1≠0) (hB : v*N+1≠0)
    (hC : v^2*N-1≠0) (hD : v^2*N+1≠0)
    (hE : v^3*N^2-1≠0) (hF : v^3*N^2+1≠0)
    (hTail : Regular v (v*N) ((v*N)^2)) :
    Recon.RationalCircuit.eval ![v,N,1] fraction124 =
      tailFraction v (v*N) ((v*N)^2) 0 * Holonomic.BornDiagonalLiteral811.value9 v N := by
  have hTP : v^4*N^2+1≠0 := by convert hTail.color_plus using 1 <;> ring
  have hTC : v^10*N^4-1≠0 := by convert hTail.color3 using 1 <;> ring
  have hTM : v^6*N^4-1≠0 := by convert hTail.mixed using 1 <;> ring
  have hAr : 1-v*N≠0 := sub_ne_zero.mpr (sub_ne_zero.mp hA).symm
  have hCr : 1-v^2*N≠0 := sub_ne_zero.mpr (sub_ne_zero.mp hC).symm
  have hEr : 1-v^3*N^2≠0 := sub_ne_zero.mpr (sub_ne_zero.mp hE).symm
  have hn := congrArg (fun f : Fin 4 → K => f 0) (tail_factors v (v*N) ((v*N)^2)).1
  have hd := congrArg (fun f : Fin 4 → K => f 0) (tail_factors v (v*N) ((v*N)^2)).2
  simp only [Matrix.cons_val_zero] at hn hd
  simp only [fraction124,Recon.RationalCircuit.eval]
  rw [denominator_factor]
  unfold tailFraction Holonomic.BornDiagonalLiteral811.value9
  rw [hn,hd,Holonomic.BornDiagonalLiteral811.denominator9_factor]
  simp [numerator124,Recon.RationalCircuit.eval,
    Holonomic.BornDiagonalLiteral811.numerator9,Holonomic.BornDiagonalLiteral811.rawnumerator9]
  field_simp [hAr,hCr,hEr,hv,hN,hA,hB,hC,hD,hE,hF,hTP,hTC,hTM,hTail.color_plus,hTail.color3,hTail.mixed] <;> ring
#print axioms denominator_factor
#print axioms fraction_diagonal
end
end JonesRec.Skein.K811E0Diagonal124Aliases811

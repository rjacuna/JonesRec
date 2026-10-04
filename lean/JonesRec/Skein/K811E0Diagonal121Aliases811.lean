import JonesRec.Skein.K811E0WholeLiteral811
namespace JonesRec.Skein.K811E0Diagonal121Aliases811
open K811E0WholeLiteral811 Holonomic.ThirdEndpointRational811
noncomputable section
variable {K : Type*} [Field K]
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem denominator_factor (v N : K) : Recon.RationalCircuit.eval ![v,N,1] denominator121 = (-1:K)*v^5*N^2*(v*N-1)*(v*N+1)* (v^2*N-1)*(v^2*N+1)*(v^3*N^2-1)^3*(v^3*N^2+1)^3 := by
  simp [denominator121,Recon.RationalCircuit.eval]
  ring
theorem fraction_diagonal (v N : K) (hv : v≠0) (hN : N≠0)
    (hA : v*N-1≠0) (hB : v*N+1≠0)
    (hC : v^2*N-1≠0) (hD : v^2*N+1≠0)
    (hE : v^3*N^2-1≠0) (hF : v^3*N^2+1≠0)
    (hTail : Regular v (v*N) ((v*N)^2)) :
    Recon.RationalCircuit.eval ![v,N,1] fraction121 =
      tailFraction v (v*N) ((v*N)^2) 0 * Holonomic.BornDiagonalLiteral811.value4 v N := by
  have hTP : v^4*N^2+1≠0 := by convert hTail.color_plus using 1 <;> ring
  have hTC : v^10*N^4-1≠0 := by convert hTail.color3 using 1 <;> ring
  have hTM : v^6*N^4-1≠0 := by convert hTail.mixed using 1 <;> ring
  have hn := congrArg (fun f : Fin 4 → K => f 0) (tail_factors v (v*N) ((v*N)^2)).1
  have hd := congrArg (fun f : Fin 4 → K => f 0) (tail_factors v (v*N) ((v*N)^2)).2
  simp only [Matrix.cons_val_zero] at hn hd
  simp only [fraction121,Recon.RationalCircuit.eval]
  rw [denominator_factor]
  unfold tailFraction Holonomic.BornDiagonalLiteral811.value4
  rw [hn,hd,Holonomic.BornDiagonalLiteral811.denominator4_factor]
  simp [numerator121,Recon.RationalCircuit.eval,
    Holonomic.BornDiagonalLiteral811.numerator4,Holonomic.BornDiagonalLiteral811.rawnumerator4]
  field_simp [hv,hN,hA,hB,hC,hD,hE,hF,hTP,hTC,hTM,hTail.color_plus,hTail.color3,hTail.mixed] <;> ring
#print axioms denominator_factor
#print axioms fraction_diagonal
end
end JonesRec.Skein.K811E0Diagonal121Aliases811

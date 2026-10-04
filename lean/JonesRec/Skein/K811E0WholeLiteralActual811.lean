import JonesRec.Skein.K811E0MainLiteralAliases811
import JonesRec.Skein.K811E0BornLiteralAllNat811
import JonesRec.Skein.K811E0DiagonalLiteralAllNat811
namespace JonesRec.Skein.K811E0WholeLiteralActual811
open K811E0WholeLiteral811 Holonomic.ActualMomentSource811
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 100000
private theorem eval_append {m n : ℕ} (xs : Fin 3 → Scalar)
    (a : Fin m → Recon.RationalCircuit.Expr 3)
    (b : Fin n → Recon.RationalCircuit.Expr 3) :
    (fun r => Recon.RationalCircuit.eval xs (Fin.append a b r)) =
      Fin.append (fun r => Recon.RationalCircuit.eval xs (a r))
        (fun r => Recon.RationalCircuit.eval xs (b r)) := by
  funext r
  refine Fin.addCases (fun i => ?_) (fun i => ?_) r
  · simp only [Fin.append_left]
  · simp only [Fin.append_right]
private theorem eval_zero {m : ℕ} (xs : Fin 3 → Scalar) :
    (fun _ : Fin m => Recon.RationalCircuit.eval xs (.int 0)) = (0 : Fin m → Scalar) := by
  funext r
  simp [Recon.RationalCircuit.eval]
theorem actual_whole1319_alias (n : ℕ) :
    (fun r => Recon.RationalCircuit.eval ![v,v^n,1] (wholeExpr r)) =
      K811PhysicalFirstReadout1319.wholeRow1319 n := by
  letI := Holonomic.TerminalFirstFormalSource811.parameter_generic
  have hb : (fun r => Recon.RationalCircuit.eval ![v,v^n,1] (bornExpr r)) =
      K811ActualBornMoments811.row55 v (v^n) := by
    funext r
    exact K811E0BornLiteralAllNat811.actual_born55_alias v n r
  have hd : (fun r => Recon.RationalCircuit.eval ![v,v^n,1] (diagonalExpr r)) =
      Holonomic.PhysicalBornColorDecomposition811.originalDiagonalRow v n := by
    funext r
    exact K811E0DiagonalLiteralAllNat811.actual_diagonal11_alias v n r
  unfold wholeExpr
  rw [eval_append (m:=1068) (n:=251),eval_append (m:=174) (n:=77),
    eval_append (m:=55) (n:=22),eval_append (m:=11) (n:=11),eval_zero,eval_zero]
  rw [K811E0MainLiteralAliases811.actual_main1068_alias,hb,hd]
  rfl
theorem actual_next_jones_saved_e0 (frame future : Profile) (n : ℕ) :
    Holonomic.PlatSymbolic.jones Ore.Check.PlatSources.p811 (n+1) =
      dotProduct (fun r => Recon.RationalCircuit.eval ![v,v^n,1] (wholeExpr r))
        (source1319 frame future n) := by
  rw [actual_whole1319_alias]
  exact K811PhysicalFirstReadout1319.actual_next_jones frame future n
#print axioms actual_whole1319_alias
#print axioms actual_next_jones_saved_e0
end
end JonesRec.Skein.K811E0WholeLiteralActual811

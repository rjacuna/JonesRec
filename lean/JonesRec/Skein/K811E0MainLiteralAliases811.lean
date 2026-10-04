import JonesRec.Skein.K811E0WholeLiteral811
namespace JonesRec.Skein.K811E0MainLiteralAliases811
open K811E0WholeLiteral811 Holonomic.ActualMomentSource811
open K811PhysicalOffset1SerializedReadout
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem actual_main1068_alias (n : ℕ) :
    (fun r => Recon.RationalCircuit.eval ![v,v^n,1] (mainExpr r)) =
      Fin.append (ordinaryRow n) (0 : Fin 24 → Scalar) := by
  funext r
  refine Fin.addCases
    (motive := fun i => Recon.RationalCircuit.eval ![v,v^n,1] (mainExpr i) =
      Fin.append (ordinaryRow n) (0 : Fin 24 → Scalar) i)
    (fun i : Fin 1044 => ?_) (fun i : Fin 24 => ?_) r
  · rw [Fin.append_left]
    change Recon.RationalCircuit.eval ![v,v^n,1]
      (K811PhysicalOffset1Literals.decode (mainCodes (Fin.castAdd 24 i))) = ordinaryRow n i
    rw [main_codes]
    rfl
  · rw [Fin.append_right]
    change Recon.RationalCircuit.eval ![v,v^n,1]
      (K811PhysicalOffset1Literals.decode (mainCodes (Fin.natAdd 1044 i))) = 0
    rw [main_padding]
    rfl
#print axioms actual_main1068_alias
end
end JonesRec.Skein.K811E0MainLiteralAliases811

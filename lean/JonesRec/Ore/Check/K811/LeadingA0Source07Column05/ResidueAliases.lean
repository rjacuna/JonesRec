import JonesRec.Ore.Check.K811.LeadingA0Source07Column05.Data
import JonesRec.Ore.Sys.SignedScaledSourceBinding
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false
set_option autoImplicit false
namespace JonesRec.Ore.Check.K811.LeadingA0Source07Column05.ResidueAliases
open Polynomial JonesRec.Ore.Native JonesRec.Ore.DCurv JonesRec.Ore.Sys
theorem quotient_alias : signedNatPoly Residue.ap Residue.am = C Data.residueAScale * signedNatPoly Quotient.fp Quotient.fm := by
  have h : ∀ i : Fin 143, (Residue.ap.getD i.val 0 : ℤ) - (Residue.am.getD i.val 0 : ℤ) =
      Data.residueAScale * ((Quotient.fp.getD i.val 0 : ℤ) - (Quotient.fm.getD i.val 0 : ℤ)) := by decide +kernel
  apply signedNatPoly_eq_scaled_signed
  intro i hi
  exact h ⟨i, by change i < 143 at hi; exact hi⟩
theorem residue_alias : signedNatPoly Residue.cp Residue.cm = C Data.residueLScale * signedNatPoly Data.lp Data.lm := by
  have h : ∀ i : Fin 1, (Residue.cp.getD i.val 0 : ℤ) - (Residue.cm.getD i.val 0 : ℤ) =
      Data.residueLScale * ((Data.lp.getD i.val 0 : ℤ) - (Data.lm.getD i.val 0 : ℤ)) := by decide +kernel
  apply signedNatPoly_eq_scaled_signed
  intro i hi
  exact h ⟨i, by change i < 1 at hi; exact hi⟩
theorem point_alias : signedNatPoly Residue.ep Residue.em = C Data.residuePScale * signedNatPoly Data.pp Data.pm := by
  have h : ∀ i : Fin 2, (Residue.ep.getD i.val 0 : ℤ) - (Residue.em.getD i.val 0 : ℤ) =
      Data.residuePScale * ((Data.pp.getD i.val 0 : ℤ) - (Data.pm.getD i.val 0 : ℤ)) := by decide +kernel
  apply signedNatPoly_eq_scaled_signed
  intro i hi
  exact h ⟨i, by change i < 2 at hi; exact hi⟩
theorem mapped_quotient : (signedNatPoly Residue.ap Residue.am).map (Int.castRingHom ℚ) = C (Data.dp * Data.dr * Data.dl) * Data.A := by
  rw [quotient_alias, Polynomial.map_mul, Polynomial.map_C]
  change C (Data.residueAScale : ℚ) * Data.A = _
  have hs : (Data.residueAScale : ℚ) = Data.dp * Data.dr * Data.dl := by norm_num [Data.residueAScale, Data.dp, Data.da, Data.dl, Data.dr]
  rw [hs]
theorem mapped_residue : (signedNatPoly Residue.cp Residue.cm).map (Int.castRingHom ℚ) = C (Data.dp * Data.dr * Data.da) * Data.L := by
  rw [residue_alias, Polynomial.map_mul, Polynomial.map_C]
  change C (Data.residueLScale : ℚ) * Data.L = _
  have hs : (Data.residueLScale : ℚ) = Data.dp * Data.dr * Data.da := by norm_num [Data.residueLScale, Data.dp, Data.da, Data.dl, Data.dr]
  rw [hs]
theorem mapped_point : (signedNatPoly Residue.ep Residue.em).map (Int.castRingHom ℚ) = C (Data.da * Data.dl) * Data.P := by
  rw [point_alias, Polynomial.map_mul, Polynomial.map_C]
  rw [Data.point_numerator]
  change C (Data.residuePScale : ℚ) * Data.P = _
  have hs : (Data.residuePScale : ℚ) = Data.da * Data.dl := by norm_num [Data.residuePScale, Data.dp, Data.da, Data.dl, Data.dr]
  rw [hs]
end JonesRec.Ore.Check.K811.LeadingA0Source07Column05.ResidueAliases
#print axioms JonesRec.Ore.Check.K811.LeadingA0Source07Column05.ResidueAliases.quotient_alias
#print axioms JonesRec.Ore.Check.K811.LeadingA0Source07Column05.ResidueAliases.residue_alias
#print axioms JonesRec.Ore.Check.K811.LeadingA0Source07Column05.ResidueAliases.point_alias
#print axioms JonesRec.Ore.Check.K811.LeadingA0Source07Column05.ResidueAliases.mapped_quotient
#print axioms JonesRec.Ore.Check.K811.LeadingA0Source07Column05.ResidueAliases.mapped_residue
#print axioms JonesRec.Ore.Check.K811.LeadingA0Source07Column05.ResidueAliases.mapped_point

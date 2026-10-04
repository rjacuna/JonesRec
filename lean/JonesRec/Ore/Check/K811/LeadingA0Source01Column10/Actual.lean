import JonesRec.Ore.Check.K811.LeadingA0Source01Column10.SourceBinding
import JonesRec.Ore.Check.K811.LeadingA0Source01Column10.PowerBinding
import JonesRec.Ore.Check.K811.LeadingA0Source01Column10.ResidueAliases
import JonesRec.Ore.Check.K811.LeadingA0Source01Column10.PointBinding
import JonesRec.Ore.Sys.LeadingResidueCleared
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false
set_option autoImplicit false
namespace JonesRec.Ore.Check.K811.LeadingA0Source01Column10.Actual
open Polynomial JonesRec.Ore.Native JonesRec.Ore.DCurv JonesRec.Ore.Sys
theorem cleared_quotient_identity : C (Data.dp ^ 0 * Data.da) * Data.F = Data.P ^ 0 * Data.A := by
  have h := congrArg (fun f : ℤ[X] => f.map (Int.castRingHom ℚ)) Quotient.relation
  simp only [Polynomial.map_sub, Polynomial.map_mul] at h
  have hb : (signedNatPoly Quotient.bp Quotient.bm).map (Int.castRingHom ℚ) = 1 := by simp [Quotient.bp, Quotient.bm, signedNatPoly, liftedNatPoly, JonesRec.Ore.PackedNat.poly]
  have hc : (signedNatPoly Quotient.cp Quotient.cm).map (Int.castRingHom ℚ) = 0 := by simp [Quotient.cp, Quotient.cm, signedNatPoly, liftedNatPoly, JonesRec.Ore.PackedNat.poly]
  rw [SourceBinding.mapped_source, PowerBinding.mapped_power, hb, hc] at h
  simpa only [mul_one, zero_mul, sub_zero, Data.A] using h
theorem cleared_residue_identity : C (Data.dp * Data.dr) * (C Data.dl * Data.A - C Data.da * Data.L) = C (Data.da * Data.dl) * Data.P * Data.R := by
  have h := congrArg (fun f : ℤ[X] => f.map (Int.castRingHom ℚ)) Residue.relation
  simp only [Polynomial.map_sub, Polynomial.map_mul] at h
  have hb : (signedNatPoly Residue.bp Residue.bm).map (Int.castRingHom ℚ) = 1 := by simp [Residue.bp, Residue.bm, signedNatPoly, liftedNatPoly, JonesRec.Ore.PackedNat.poly]
  have hd : (signedNatPoly Residue.dp Residue.dm).map (Int.castRingHom ℚ) = 1 := by simp [Residue.dp, Residue.dm, signedNatPoly, liftedNatPoly, JonesRec.Ore.PackedNat.poly]
  rw [ResidueAliases.mapped_quotient, ResidueAliases.mapped_residue, ResidueAliases.mapped_point, hb, hd] at h
  simp only [mul_one] at h
  calc
    _ = C (Data.dp * Data.dr * Data.dl) * Data.A - C (Data.dp * Data.dr * Data.da) * Data.L := by simp only [C_mul]; ring
    _ = _ := h
theorem actual_source_holds : LeadingResidue.Holds Data.divisor 0 Data.F Data.smallResidue := by
  have h := LeadingResidue.holds_of_cleared_identities Data.dp Data.da Data.dl Data.dr 0 Data.F Data.P Data.A Data.L Data.R
    (by norm_num [Data.dp]) (by norm_num [Data.da]) (by norm_num [Data.dl]) (by norm_num [Data.dr])
    cleared_quotient_identity cleared_residue_identity
  simpa only [PointBinding.point_binding, Data.smallResidue] using h
end JonesRec.Ore.Check.K811.LeadingA0Source01Column10.Actual
#print axioms JonesRec.Ore.Check.K811.LeadingA0Source01Column10.Actual.cleared_quotient_identity
#print axioms JonesRec.Ore.Check.K811.LeadingA0Source01Column10.Actual.cleared_residue_identity
#print axioms JonesRec.Ore.Check.K811.LeadingA0Source01Column10.Actual.actual_source_holds

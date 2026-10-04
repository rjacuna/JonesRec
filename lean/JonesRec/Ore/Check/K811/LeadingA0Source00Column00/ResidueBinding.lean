import JonesRec.Ore.Check.K811.LeadingA0Source00Column00.ResidueAliases
import JonesRec.Ore.Check.K811.LeadingA0Source00Column00.OrbitBinding

set_option autoImplicit false
namespace JonesRec.Ore.Check.K811.LeadingA0Source00Column00.ResidueBinding
open Polynomial JonesRec.Ore.Native JonesRec.Ore.DCurv JonesRec.Ore.Sys

noncomputable def u1 : ℚ := ResidueAliases.quotient_aliasScalar
noncomputable def u2 : ℚ := ResidueAliases.residue_aliasScalar
noncomputable def u3 : ℚ := ResidueAliases.point_aliasScalar
noncomputable def primitive : ℚ[X] :=
  (signedNatPoly Quotient.ep Quotient.em).map (Int.castRingHom ℚ)
noncomputable def leadInteger : ℚ[X] :=
  (signedNatPoly ResidueAliases.lp ResidueAliases.lm).map (Int.castRingHom ℚ)
noncomputable def tailInteger : ℚ[X] :=
  (signedNatPoly Residue.fp Residue.fm).map (Int.castRingHom ℚ)
noncomputable def smallResidue : ℚ[X] := C u3⁻¹ * leadInteger
noncomputable def remainder : ℚ[X] := C (u2⁻¹ * 8192) * tailInteger

theorem primitive_binding : primitive = C (8192 : ℚ) * QuotientBinding.pi := by
  simp [primitive, Quotient.ep, Quotient.em, signedNatPoly, liftedNatPoly,
    JonesRec.Ore.PackedNat.poly, QuotientBinding.pi]
  have hu : C (8192 : ℚ) * C ((8192 : ℚ)⁻¹) = 1 := by rw [← C_mul]; norm_num
  have hn : C (8192 : ℚ) = (8192 : ℚ[X]) := map_natCast (C : ℚ →+* ℚ[X]) 8192
  rw [mul_add, hu, hn]
  ring

theorem quotient_residue_division : QuotientBinding.pi ∣
    QuotientBinding.quotient - smallResidue := by
  have h := congrArg (fun f : ℤ[X] => f.map (Int.castRingHom ℚ)) Residue.relation
  simp only [Polynomial.map_sub, Polynomial.map_mul] at h
  have ha : (signedNatPoly Residue.ap Residue.am).map (Int.castRingHom ℚ) =
      C u1 * QuotientBinding.quotient := by
    rw [ResidueAliases.quotient_alias, Polynomial.map_mul, Polynomial.map_C]
    rfl
  have hc : (signedNatPoly Residue.cp Residue.cm).map (Int.castRingHom ℚ) =
      C u2 * leadInteger := by
    rw [ResidueAliases.residue_alias, Polynomial.map_mul, Polynomial.map_C]
    rfl
  have he : (signedNatPoly Residue.ep Residue.em).map (Int.castRingHom ℚ) =
      C u3 * primitive := by
    rw [ResidueAliases.point_alias, Polynomial.map_mul, Polynomial.map_C]
    rfl
  have hb : (signedNatPoly Residue.bp Residue.bm).map (Int.castRingHom ℚ) = 1 := by
    simp [Residue.bp, Residue.bm, signedNatPoly, liftedNatPoly, JonesRec.Ore.PackedNat.poly]
  have hd : (signedNatPoly Residue.dp Residue.dm).map (Int.castRingHom ℚ) = 1 := by
    simp [Residue.dp, Residue.dm, signedNatPoly, liftedNatPoly, JonesRec.Ore.PackedNat.poly]
  rw [ha, hb, hc, hd, he] at h
  simp only [mul_one] at h
  have hu1 : C u1⁻¹ * C u1 = (1 : ℚ[X]) := by
    rw [← C_mul]
    norm_num [u1, ResidueAliases.quotient_aliasScalar]
  have hu2 : C u1⁻¹ * C u2 = (C u3⁻¹ : ℚ[X]) := by
    rw [← C_mul]
    norm_num [u1, u2, u3, ResidueAliases.quotient_aliasScalar,
      ResidueAliases.residue_aliasScalar, ResidueAliases.point_aliasScalar]
  have hu3 : C u1⁻¹ * C u3 = (C u2⁻¹ : ℚ[X]) := by
    rw [← C_mul]
    norm_num [u1, u2, u3, ResidueAliases.quotient_aliasScalar,
      ResidueAliases.residue_aliasScalar, ResidueAliases.point_aliasScalar]
  have hh := congrArg (fun f : ℚ[X] => C u1⁻¹ * f) h
  change C u1⁻¹ * (C u1 * QuotientBinding.quotient - C u2 * leadInteger) =
    C u1⁻¹ * (C u3 * primitive * tailInteger) at hh
  rw [mul_sub, ← mul_assoc, hu1, ← mul_assoc, hu2, one_mul] at hh
  rw [← mul_assoc, ← mul_assoc, hu3] at hh
  refine ⟨remainder, ?_⟩
  change QuotientBinding.quotient - C u3⁻¹ * leadInteger =
    QuotientBinding.pi * (C (u2⁻¹ * 8192) * tailInteger)
  calc
    _ = C u2⁻¹ * primitive * tailInteger := hh
    _ = _ := by rw [primitive_binding, C_mul]; ring

theorem actual_source_holds_small_residue : LeadingResidue.Holds QuotientBinding.pi
    1 QuotientBinding.actualSource smallResidue :=
  LeadingResidue.replace QuotientBinding.actual_source_holds quotient_residue_division

theorem actual_source_holds_small_residue_at_actual_point : LeadingResidue.Holds
    (ptPoly (2 : ℚ) (JonesRec.Ore.Sys.canOf K811N.orbsA IntegralA0.OrbitBinding.orbitIndex)
      (JonesRec.Ore.Sys.aOf K811N.orbsA IntegralA0.OrbitBinding.orbitIndex))
    1 QuotientBinding.actualSource smallResidue := by
  rw [← OrbitBinding.actual_point_binding]
  exact actual_source_holds_small_residue

end JonesRec.Ore.Check.K811.LeadingA0Source00Column00.ResidueBinding
#print axioms JonesRec.Ore.Check.K811.LeadingA0Source00Column00.ResidueBinding.quotient_residue_division
#print axioms JonesRec.Ore.Check.K811.LeadingA0Source00Column00.ResidueBinding.actual_source_holds_small_residue_at_actual_point

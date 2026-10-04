import JonesRec.Ore.Sys.LeadingResidueDivision
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Tactic.FieldSimp

/-! Recover exact rational-polynomial quotients and leading residues from
integer identities after clearing denominators. All polynomial identities
remain explicit client obligations; this proves no annihilation statement. -/
namespace JonesRec.Ore.DCurv.LeadingResidue
open Polynomial

theorem cleared_quotient (dp da : ℚ) (v : ℕ) (f P A : ℚ[X])
    (hdp : dp ≠ 0) (hda : da ≠ 0)
    (h : C (dp ^ v * da) * f = P ^ v * A) :
    f = (C (dp⁻¹) * P) ^ v * (C (da⁻¹) * A) := by
  have hu : C ((dp ^ v * da)⁻¹) * C (dp ^ v * da) = (1 : ℚ[X]) := by
    have hs : (dp ^ v * da)⁻¹ * (dp ^ v * da) = 1 :=
      inv_mul_cancel₀ (mul_ne_zero (pow_ne_zero v hdp) hda)
    simpa only [C_mul, C_1] using congrArg (C : ℚ →+* ℚ[X]) hs
  have hh := congrArg (fun z : ℚ[X] => C ((dp ^ v * da)⁻¹) * z) h
  rw [← mul_assoc, hu, one_mul] at hh
  calc
    f = C ((dp ^ v * da)⁻¹) * (P ^ v * A) := hh
    _ = _ := by
      rw [mul_inv_rev, ← inv_pow, C_mul, C_pow, mul_pow]
      ring

theorem cleared_residue (dp da dl dr : ℚ) (P A L R : ℚ[X])
    (hdp : dp ≠ 0) (hda : da ≠ 0) (hdl : dl ≠ 0) (hdr : dr ≠ 0)
    (h : C (dp * dr) * (C dl * A - C da * L) = C (da * dl) * P * R) :
    C (da⁻¹) * A - C (dl⁻¹) * L = (C (dp⁻¹) * P) * (C (dr⁻¹) * R) := by
  let u : ℚ := (dp * dr * da * dl)⁻¹
  have h1 : u * (dp * dr) * dl = da⁻¹ := by
    dsimp [u]
    field_simp
  have h2 : u * (dp * dr) * da = dl⁻¹ := by
    dsimp [u]
    field_simp
  have h3 : u * (da * dl) = dp⁻¹ * dr⁻¹ := by
    dsimp [u]
    field_simp
  have hc1 : C u * C (dp * dr) * C dl = (C (da⁻¹) : ℚ[X]) := by
    rw [← C_mul, ← C_mul, h1]
  have hc2 : C u * C (dp * dr) * C da = (C (dl⁻¹) : ℚ[X]) := by
    rw [← C_mul, ← C_mul, h2]
  have hc3 : C u * C (da * dl) = (C (dp⁻¹) * C (dr⁻¹) : ℚ[X]) := by
    rw [← C_mul, h3, C_mul]
  have hh := congrArg (fun z : ℚ[X] => C u * z) h
  have hleft : C u * (C (dp * dr) * (C dl * A - C da * L)) =
      C (da⁻¹) * A - C (dl⁻¹) * L := by
    simp only [mul_sub]
    simp only [← mul_assoc, hc1, hc2]
  have hright : C u * (C (da * dl) * P * R) =
      (C (dp⁻¹) * P) * (C (dr⁻¹) * R) := by
    simp only [← mul_assoc, hc3]
    ring
  rwa [hleft, hright] at hh

theorem holds_of_cleared_identities (dp da dl dr : ℚ) (v : ℕ) (f P A L R : ℚ[X])
    (hdp : dp ≠ 0) (hda : da ≠ 0) (hdl : dl ≠ 0) (hdr : dr ≠ 0)
    (hquot : C (dp ^ v * da) * f = P ^ v * A)
    (hres : C (dp * dr) * (C dl * A - C da * L) = C (da * dl) * P * R) :
    Holds (C (dp⁻¹) * P) v f (C (dl⁻¹) * L) := by
  refine ⟨C (da⁻¹) * A, cleared_quotient dp da v f P A hdp hda hquot, ?_⟩
  refine ⟨C (dr⁻¹) * R, ?_⟩
  exact cleared_residue dp da dl dr P A L R hdp hda hdl hdr hres

end JonesRec.Ore.DCurv.LeadingResidue
#print axioms JonesRec.Ore.DCurv.LeadingResidue.cleared_quotient
#print axioms JonesRec.Ore.DCurv.LeadingResidue.cleared_residue
#print axioms JonesRec.Ore.DCurv.LeadingResidue.holds_of_cleared_identities

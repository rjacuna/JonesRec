import JonesRec.Ore.Sys.OrbitGrowthGauge
import JonesRec.Ore.Sys.OrbitActualGrowth
import JonesRec.Ore.Sys.Thm7

/-! # Zero actual orbit growth from edge compatibility

This bridge uses the relative gauge, not Theorem 7's polynomial-solution
conclusion, so it does not assume the pole bound it is intended to supply.
The input quotient-window identities and complete edge-choice coverage remain
explicit. The compatibility exclusion must use the Fuchs and q-power equations
alone; excluding only classes of nonnegative polynomial degree is insufficient.
-/
namespace JonesRec.Ore.Sys
open Polynomial IsDedekindDomain WithZero JonesRec.Ore JonesRec.Ore.DCurv Multiplicative

/-- The relative gauge alone forces the two edge compatibility equations. -/
theorem edge_compatibility_of_relative_gauge {g : ℚ} (hg : g ≠ 0)
    {c Om F : QRat ℚ g} (hc : c ≠ 0) (hF : F ≠ 0)
    {shift : ℤ} {rho z : ℚ} {e : ℤ} (hOm : OmOK Om shift rho)
    (heq : c * σF F / F = algebraMap ℚ (QRat ℚ g) z * xQ ^ e * Om) :
    degInf c = ord0 c + shift ∧
      ∃ t : ℤ, leadInf c = lead0 c * rho * g ^ t := by
  obtain ⟨hOm0, hOmo, hOml, hOmd, hOmL⟩ := hOm
  have hσF : σF F ≠ 0 := σF_ne_zero hF
  have hz : z ≠ 0 := by
    intro hz
    have hn := div_ne_zero (mul_ne_zero hc hσF) hF
    rw [heq, hz, map_zero, zero_mul, zero_mul] at hn
    exact hn rfl
  have hzQ : algebraMap ℚ (QRat ℚ g) z ≠ 0 := (_root_.map_ne_zero _).2 hz
  have hxe : (xQ : QRat ℚ g) ^ e ≠ 0 := zpow_ne_zero _ xQ_ne_zero
  have ho := congrArg ord0 heq
  rw [ord0_div (mul_ne_zero hc hσF) hF, ord0_mul hc hσF, ord0_σF hg hF,
    ord0_mul (mul_ne_zero hzQ hxe) hOm0, ord0_mul hzQ hxe, ord0_const hz,
    ord0_xQ_zpow, hOmo] at ho
  have hd := congrArg degInf heq
  rw [degInf_div (mul_ne_zero hc hσF) hF, degInf_mul hc hσF, degInf_σF hg hF,
    degInf_mul (mul_ne_zero hzQ hxe) hOm0, degInf_mul hzQ hxe, degInf_const hz,
    degInf_xQ_zpow, hOmd] at hd
  refine ⟨by omega, ord0 F - degInf F, ?_⟩
  have hl0 := congrArg lead0 heq
  rw [lead0_div (mul_ne_zero hc hσF) hF, lead0_mul hc hσF, lead0_σF hg hF,
    lead0_mul (mul_ne_zero hzQ hxe) hOm0, lead0_mul hzQ hxe, lead0_const,
    lead0_xQ_zpow, hOml] at hl0
  have hlI := congrArg leadInf heq
  rw [leadInf_div (mul_ne_zero hc hσF) hF, leadInf_mul hc hσF, leadInf_σF hg hF,
    leadInf_mul (mul_ne_zero hzQ hxe) hOm0, leadInf_mul hzQ hxe, leadInf_const,
    leadInf_xQ_zpow, hOmL] at hlI
  have hL0 := lead0_ne_zero hF
  have hLI := leadInf_ne_zero hF
  have hzval : z = lead0 c * g ^ ord0 F := by
    rw [mul_one, mul_one] at hl0
    rw [← hl0]
    field_simp
  rw [hzval] at hlI
  rw [zpow_sub₀ hg]
  field_simp at hlI ⊢
  nlinarith [hlI]


/-- Complete edge choices excluding every nontrivial orbit divisor force zero
actual orbit growth. The local product identities are source obligations, not
assumed conclusions about annihilation or the polynomial class solution. -/
theorem zeroOrbitGrowth_of_compatible_classes {g : ℚ}
    (hg : g ≠ 0 ∧ g ≠ 1 ∧ g ≠ -1) {c : QRat ℚ g} (hc : c ≠ 0)
    {α β γ : Type*} (C0 : Set α) (CI : Set β) (GV : Set γ)
    (gamma0 : α → ℤ) (phi0 : α → ℚ) (gammaI : β → ℤ) (phiI : β → ℚ)
    (Om : γ → QRat ℚ g) (shift : γ → ℤ) (rho : γ → ℚ)
    (hOm : ∀ gv ∈ GV, OmOK (Om gv) (shift gv) (rho gv))
    (hedge0 : ∃ t0 ∈ C0, ord0 c = gamma0 t0 ∧ lead0 c = phi0 t0)
    (hedgeI : ∃ tI ∈ CI, degInf c = gammaI tI ∧ leadInf c = phiI tI)
    (hcompatible : ∀ gv ∈ GV, ∀ t0 ∈ C0, ∀ tI ∈ CI, ∀ t : ℤ,
      gammaI tI = gamma0 t0 + shift gv →
      phiI tI = phi0 t0 * rho gv * g ^ t → Om gv = 1)
    (hsource : ∃ gv ∈ GV, ∀ B : HeightOneSpectrum ℚ[X], X ∉ B.asIdeal →
      ∃ a : ℤ, ∃ w : ℕ,
        (∀ j, (j < a ∨ a+w ≤ j) → vfam hg.1 B j c = 1 ∧ vfam hg.1 B j (Om gv) = 1) ∧
        (∏ i ∈ Finset.range w, vfam hg.1 B (a+i) c) =
          ∏ i ∈ Finset.range w, vfam hg.1 B (a+i) (Om gv)) :
    ∀ B : HeightOneSpectrum ℚ[X], X ∉ B.asIdeal → ZeroOrbitGrowth hg.1 B c := by
  obtain ⟨gv, hgv, hdata⟩ := hsource
  obtain ⟨F, hF, z, e, hrel⟩ := exists_relative_gauge hg hc (hOm gv hgv).1 hdata
  obtain ⟨hFuchs, t, hPower⟩ := edge_compatibility_of_relative_gauge hg.1 hc hF (hOm gv hgv) hrel
  obtain ⟨t0, ht0, hgamma0, hphi0⟩ := hedge0
  obtain ⟨tI, htI, hgammaI, hphiI⟩ := hedgeI
  rw [hgamma0, hgammaI] at hFuchs
  rw [hphi0, hphiI] at hPower
  have hunit := hcompatible gv hgv t0 ht0 tI htI t hFuchs hPower
  intro B hB
  obtain ⟨a, w, hout, hprod⟩ := hdata B hB
  refine ⟨a, w, fun j hj => (hout j hj).1, ?_⟩
  rw [hprod, hunit]
  simp

end JonesRec.Ore.Sys

import JonesRec.Ore.Sys.OrbitGrowthGauge

/-! Polynomiality of gauged companion-system solutions with genuinely signed
finite-orbit growth. Pole-compensation hypotheses retain the explicit orbit
divisor; no unimodularity or zero-growth assumption occurs. -/
namespace JonesRec.Ore.Sys
open Polynomial IsDedekindDomain WithZero JonesRec.Ore JonesRec.Ore.DCurv Multiplicative
noncomputable section
variable {g : ℚ}

theorem finOrbit_signed_growth_core
    (hg : g ≠ 0 ∧ g ≠ 1 ∧ g ≠ -1) {P : Dg g} {m s : ℕ} (hP : PolyCoeffs P)
    (h0 : P.coeff 0 ≠ 0) (hn : P.coeff (m+1) ≠ 0) {c Om : QRat ℚ g}
    (hc : c ≠ 0) (hOm : Om ≠ 0)
    {u : Incr s (m+1) → QRat ℚ g} (hsol : IsSol P (m+1) s c u)
    (hu : ∃ I, u I ≠ 0) (D : ℚ[X])
    (hgrowth : ∀ B : HeightOneSpectrum ℚ[X], X ∉ B.asIdeal → ∃ a : ℤ, ∃ w : ℕ,
      (∀ j, (j<a ∨ a+w≤j) → vfam hg.1 B j c=1 ∧ vfam hg.1 B j Om=1) ∧
      (∏ j ∈ Finset.range w, vfam hg.1 B (a+j) c)=∏ j ∈ Finset.range w, vfam hg.1 B (a+j) Om)
    (hfam : ∀ ρ : HeightOneSpectrum ℚ[X], X ∉ ρ.asIdeal →
      ∃ B : HeightOneSpectrum ℚ[X], ∃ i a : ℤ, ∃ w : ℕ,
        X ∉ B.asIdeal ∧ ρ=orbitPrime hg.1 B i ∧
        (∀ j, (j<a ∨ a+w≤j) → vfam hg.1 B j (P.coeff 0)=1 ∧
          vfam hg.1 B j (P.coeff (m+1))=1 ∧ vfam hg.1 B j Om=1) ∧
        ∀ t : ℕ, i=a+t → 0<t → t<w →
          vfam hg.1 B i (ιQ g D) *
            (∏ l ∈ Finset.range t, (vfam hg.1 B (a+l) (P.coeff (m+1)))⁻¹) ≤
              ∏ l ∈ Finset.range t, vfam hg.1 B (a+l) Om ∨
          vfam hg.1 B i (ιQ g D) *
            (∏ l ∈ Finset.range (w-t), vfam hg.1 B (a+w-1-l) Om *
              (vfam hg.1 B (a+w-1-l) (P.coeff 0))⁻¹) ≤ 1) :
    ∃ F : QRat ℚ g, F ≠ 0 ∧
      (∃ z : ℚ, ∃ e : ℤ, c*σF F/F=algebraMap ℚ (QRat ℚ g) z*xQ^e*Om) ∧
      ∀ I, ∃ N : ℕ, ∃ p : ℚ[X], xQ^N*(ιQ g D*u I/F)=ιQ g p := by
  have hg0 := hg.1
  obtain ⟨F,hF0,z,e,hFeq⟩ := exists_relative_gauge hg hc hOm hgrowth
  have hσ : σF F ≠ 0 := σF_ne_zero hF0
  have hc'0 : algebraMap ℚ (QRat ℚ g) z * xQ ^ e * Om ≠ 0 := by
    rw [← hFeq]; exact div_ne_zero (mul_ne_zero hc hσ) hF0
  have hz : z ≠ 0 := by
    rintro rfl
    rw [map_zero, zero_mul, zero_mul] at hc'0
    exact hc'0 rfl
  -- the gauged solution `(z xᵉ, u / F)`
  set c' := algebraMap ℚ (QRat ℚ g) z * xQ ^ e * Om with hc'
  set u' : Incr s (m + 1) → QRat ℚ g := fun I => u I / F with hu'
  have hsol' : IsSol P (m + 1) s c' u' := by
    intro J
    simp only [hu', map_div₀]
    rw [← hFeq]
    calc ∑ I, u I / F * wedgeMat (comp P (m + 1)) s I J
        = (∑ I, u I * wedgeMat (comp P (m + 1)) s I J) / F := by
          rw [Finset.sum_div]; exact Finset.sum_congr rfl fun I _ => div_mul_eq_mul_div _ _ _
      _ = c * σF (u J) / F := by rw [hsol J]
      _ = c * σF F / F * (σF (u J) / σF F) := by field_simp
  have hu'0 : ∃ I, u' I ≠ 0 := by
    obtain ⟨I, hI⟩ := hu
    exact ⟨I, div_ne_zero hI hF0⟩
  have hc'val : ∀ B : HeightOneSpectrum ℚ[X], X ∉ B.asIdeal → ∀ j,
      vfam hg0 B j c' = vfam hg0 B j Om := by
    intro B hB j
    rw [hc',Valuation.map_mul,vfam_const_mul_xQ_zpow hg0 B hB j hz e,one_mul]
  refine ⟨F, hF0, ⟨z, e, hFeq⟩, fun I => exists_xQ_pow_mul_eq_poly fun ρ hρ => ?_⟩
  rw [← vfam_zero_eq hg0, show ιQ g D * u I / F = ιQ g D * u' I by rw [hu', mul_div_assoc]]
  obtain ⟨B, i, a, w, hB, rfl, hout, hpole⟩ := hfam ρ hρ
  rw [vfam_orbitPrime, add_zero, Valuation.map_mul]
  have hD1 : vfam hg0 B i (ιQ g D) ≤ 1 := by rw [ιQ_apply]; exact vfam_poly_le_one hg0 B i D
  have hout3 : ∀ j, (j < a ∨ a + w - 1 < j) → vfam hg0 B j (P.coeff 0) = 1 ∧
      vfam hg0 B j (P.coeff (m + 1)) = 1 ∧ vfam hg0 B j c' = 1 := fun j hj =>
    ⟨(hout j (by omega)).1, (hout j (by omega)).2.1, (hc'val B hB j).trans (hout j (by omega)).2.2⟩
  have hd := orbitData_vfam hg0 B hP h0 hn hc'0 a (a + w - 1) hout3
  obtain ⟨M, hM⟩ := hfin_vfam hg B hB u'
  have hle := le_nv (vfam hg0 B i) u' I
  by_cases hia : i ≤ a
  · have h1 := nv_eq_one_of_le hd hsol' hu'0 hM i hia
    calc vfam hg0 B i (ιQ g D) * vfam hg0 B i (u' I) ≤ 1 * 1 := mul_le_mul' hD1 (hle.trans h1.le)
      _ = 1 := one_mul 1
  by_cases hib : a + w - 1 + 1 ≤ i
  · have h1 := nv_eq_one_of_ge hd hsol' hu'0 hM i hib
    calc vfam hg0 B i (ιQ g D) * vfam hg0 B i (u' I) ≤ 1 * 1 := mul_le_mul' hD1 (hle.trans h1.le)
      _ = 1 := one_mul 1
  -- an interior point `i = a + t` of the window
  obtain ⟨t, ht⟩ : ∃ t : ℕ, i = a + t := ⟨(i - a).toNat, by omega⟩
  rcases hpole t ht (by omega) (by omega) with hL | hR
  · have h1 := (pole_bounds_vfam hg B hB hP h0 hn hc'0 a (a + w - 1) hout3 hsol' hu'0 t).1
    simp only [hc'val B hB] at h1
    rw [←ht] at h1
    let V := ∏ l ∈ Finset.range t, vfam hg0 B (a+l) Om
    have hV : 0 < V := zero_lt_iff.mpr (Finset.prod_ne_zero_iff.mpr
      (fun l _ => (Valuation.ne_zero_iff _).mpr hOm))
    apply le_of_mul_le_mul_left (a:=V) _ hV
    calc
      V*(vfam hg0 B i (ιQ g D)*vfam hg0 B i (u' I))
          = vfam hg0 B i (ιQ g D)*(V*vfam hg0 B i (u' I)) := by ac_rfl
      _ ≤ vfam hg0 B i (ιQ g D)*(∏ l ∈ Finset.range t, (vfam hg0 B (a+l) (P.coeff (m+1)))⁻¹) :=
        mul_le_mul_right ((mul_le_mul_right hle V).trans h1) _
      _ ≤ V := hL
      _ = V*1 := (mul_one V).symm

  · have h2 := (pole_bounds_vfam hg B hB hP h0 hn hc'0 a (a + w - 1) hout3 hsol' hu'0 (w - t)).2
    rw [show a + (w : ℤ) - 1 + 1 - ((w - t : ℕ) : ℤ) = i by omega,
      Finset.prod_congr rfl fun l _ => by rw [hc'val B hB _]] at h2
    exact le_trans (mul_le_mul_right (hle.trans h2) _) hR

end
end JonesRec.Ore.Sys
#print axioms JonesRec.Ore.Sys.finOrbit_signed_growth_core

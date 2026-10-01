import JonesRec.Ore.Sys.OrbitCert

/-! Finite-orbit normal form from zero growth of the actual solution ratio.
Window unimodularity is a sufficient way to prove this growth condition, but
is not needed by the gauge or pole-bound argument. The missing application
obligation for a non-unimodular window remains explicit: prove zero growth
for the actual ratio c using its compatible local/edge class. -/
namespace JonesRec.Ore.Sys
open Polynomial IsDedekindDomain WithZero JonesRec.Ore JonesRec.Ore.DCurv Multiplicative

variable {g : ℚ}

/-- The actual ratio is a unit outside a finite interval and its total
multiplicative valuation on this orbit is one (additive growth zero). -/
def ZeroOrbitGrowth (hg : g ≠ 0) (B : HeightOneSpectrum ℚ[X]) (c : QRat ℚ g) : Prop :=
  ∃ a : ℤ, ∃ w : ℕ,
    (∀ j, (j < a ∨ a+w ≤ j) → vfam hg B j c = 1) ∧
    ∏ l ∈ Finset.range w, vfam hg B (a+l) c = 1

/-- Zero total growth is invariant under changing the orbit's base point. -/
theorem ZeroOrbitGrowth.orbitPrime (hg : g ≠ 0) (B : HeightOneSpectrum ℚ[X])
    (c : QRat ℚ g) (i : ℤ) (h : ZeroOrbitGrowth hg B c) :
    ZeroOrbitGrowth hg (orbitPrime hg B i) c := by
  obtain ⟨a,w,hout,hprod⟩ := h
  refine ⟨a-i,w,?_,?_⟩
  · intro j hj
    rw [vfam_orbitPrime]
    exact hout _ (by omega)
  · rw [←hprod]
    apply Finset.prod_congr rfl
    intro l _
    rw [vfam_orbitPrime,show i+(a-i+(l:ℤ))=a+l by ring]

/-- Existing unimodular windows supply the new actual-growth interface.
For a non-unimodular window, this theorem is unavailable and the actual ratio
must instead be controlled by compatible class data. -/
theorem zeroOrbitGrowth_of_unimodular_window
    (hg : g ≠ 0 ∧ g ≠ 1 ∧ g ≠ -1) (B : HeightOneSpectrum ℚ[X])
    (hB : X ∉ B.asIdeal) {P : Dg g} {m s : ℕ} (hP : PolyCoeffs P)
    (h0 : P.coeff 0 ≠ 0) (hn : P.coeff (m+1) ≠ 0) {c : QRat ℚ g} (hc : c ≠ 0)
    (a : ℤ) (w : ℕ)
    (hout : ∀ j, (j < a ∨ a+w ≤ j) →
      vfam hg.1 B j (P.coeff 0) = 1 ∧ vfam hg.1 B j (P.coeff (m+1)) = 1)
    (hU : Unimod (vfam hg.1 B a) (dmat P (m+1) w))
    {u : Incr s (m+1) → QRat ℚ g} (hsol : IsSol P (m+1) s c u) (hu : ∃ I, u I ≠ 0) :
    ZeroOrbitGrowth hg.1 B c := by
  obtain ⟨a',w',_,_,hout',hprod⟩ := growth_zero_vfam hg B hB hP h0 hn hc a (a+w-1)
    (fun j hj => hout j (by omega)) w (by ring) hU hsol hu
  exact ⟨a',w',hout',hprod⟩

/-- The valuation core with actual-ratio growth replacing window
unimodularity. The outside-window units and crude pole bounds are unchanged. -/
theorem finOrbit_core_of_actual_growth (hg : g ≠ 0 ∧ g ≠ 1 ∧ g ≠ -1) {P : Dg g} {m s : ℕ} (hP : PolyCoeffs P)
    (h0 : P.coeff 0 ≠ 0) (hn : P.coeff (m + 1) ≠ 0) {c : QRat ℚ g} (hc : c ≠ 0)
    {u : Incr s (m + 1) → QRat ℚ g} (hsol : IsSol P (m + 1) s c u) (hu : ∃ I, u I ≠ 0)
    (hgrowth : ∀ B : HeightOneSpectrum ℚ[X], X ∉ B.asIdeal → ZeroOrbitGrowth hg.1 B c)
    (D : ℚ[X])
    (hfam : ∀ ρ : HeightOneSpectrum ℚ[X], X ∉ ρ.asIdeal → ∃ B : HeightOneSpectrum ℚ[X], ∃ i a : ℤ, ∃ w : ℕ,
      X ∉ B.asIdeal ∧ ρ = orbitPrime hg.1 B i ∧
      (∀ j, (j < a ∨ a + w ≤ j) → vfam hg.1 B j (P.coeff 0) = 1 ∧ vfam hg.1 B j (P.coeff (m + 1)) = 1) ∧
      ∀ t : ℕ, i = a + t → 0 < t → t < w →
        vfam hg.1 B i (ιQ g D) * ∏ l ∈ Finset.range t, (vfam hg.1 B (a + l) (P.coeff (m + 1)))⁻¹ ≤ 1 ∨
        vfam hg.1 B i (ιQ g D) * ∏ l ∈ Finset.range (w - t), (vfam hg.1 B (a + w - 1 - l) (P.coeff 0))⁻¹ ≤ 1) :
    ∃ F : QRat ℚ g, F ≠ 0 ∧ (∃ z : ℚ, ∃ e : ℤ, c * σF F / F = algebraMap ℚ (QRat ℚ g) z * xQ ^ e) ∧
      ∀ I, ∃ N : ℕ, ∃ p : ℚ[X], xQ ^ N * (ιQ g D * u I / F) = ιQ g p := by
  have hg0 := hg.1
  obtain ⟨F, hF0, z, e, hFeq⟩ := exists_gauge hg hc hgrowth
  have hσ : σF F ≠ 0 := σF_ne_zero hF0
  have hc'0 : algebraMap ℚ (QRat ℚ g) z * xQ ^ e ≠ 0 := by
    rw [← hFeq]; exact div_ne_zero (mul_ne_zero hc hσ) hF0
  have hz : z ≠ 0 := by
    rintro rfl
    rw [map_zero, zero_mul] at hc'0
    exact hc'0 rfl
  -- the gauged solution `(z xᵉ, u / F)`
  set c' := algebraMap ℚ (QRat ℚ g) z * xQ ^ e with hc'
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
  have hc'unit : ∀ B : HeightOneSpectrum ℚ[X], X ∉ B.asIdeal → ∀ j, vfam hg0 B j c' = 1 :=
    fun B hB j => vfam_const_mul_xQ_zpow hg0 B hB j hz e
  refine ⟨F, hF0, ⟨z, e, hFeq⟩, fun I => exists_xQ_pow_mul_eq_poly fun ρ hρ => ?_⟩
  rw [← vfam_zero_eq hg0, show ιQ g D * u I / F = ιQ g D * u' I by rw [hu', mul_div_assoc]]
  obtain ⟨B, i, a, w, hB, rfl, hout, hpole⟩ := hfam ρ hρ
  rw [vfam_orbitPrime, add_zero, Valuation.map_mul]
  have hD1 : vfam hg0 B i (ιQ g D) ≤ 1 := by rw [ιQ_apply]; exact vfam_poly_le_one hg0 B i D
  have hout3 : ∀ j, (j < a ∨ a + w - 1 < j) → vfam hg0 B j (P.coeff 0) = 1 ∧
      vfam hg0 B j (P.coeff (m + 1)) = 1 ∧ vfam hg0 B j c' = 1 := fun j hj =>
    ⟨(hout j (by omega)).1, (hout j (by omega)).2, hc'unit B hB j⟩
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
    rw [Finset.prod_eq_one fun l _ => hc'unit B hB _, one_mul, ← ht] at h1
    exact le_trans (mul_le_mul_right (hle.trans h1) _) hL
  · have h2 := (pole_bounds_vfam hg B hB hP h0 hn hc'0 a (a + w - 1) hout3 hsol' hu'0 (w - t)).2
    rw [show a + (w : ℤ) - 1 + 1 - ((w - t : ℕ) : ℤ) = i by omega,
      Finset.prod_congr rfl fun l _ => by rw [hc'unit B hB _, one_mul]] at h2
    exact le_trans (mul_le_mul_right (hle.trans h2) _) hR

/-- A local growth witness on the chosen family suffices; it is transported
to any other point of the same orbit before constructing the global gauge. -/
theorem finOrbit_core_of_growth_families (hg : g ≠ 0 ∧ g ≠ 1 ∧ g ≠ -1) {P : Dg g} {m s : ℕ} (hP : PolyCoeffs P)
    (h0 : P.coeff 0 ≠ 0) (hn : P.coeff (m + 1) ≠ 0) {c : QRat ℚ g} (hc : c ≠ 0)
    {u : Incr s (m + 1) → QRat ℚ g} (hsol : IsSol P (m + 1) s c u) (hu : ∃ I, u I ≠ 0) (D : ℚ[X])
    (hfam : ∀ ρ : HeightOneSpectrum ℚ[X], X ∉ ρ.asIdeal → ∃ B : HeightOneSpectrum ℚ[X], ∃ i a : ℤ, ∃ w : ℕ,
      X ∉ B.asIdeal ∧ ρ = orbitPrime hg.1 B i ∧
      (∀ j, (j < a ∨ a + w ≤ j) → vfam hg.1 B j (P.coeff 0) = 1 ∧ vfam hg.1 B j (P.coeff (m + 1)) = 1) ∧
      ZeroOrbitGrowth hg.1 B c ∧
      ∀ t : ℕ, i = a + t → 0 < t → t < w →
        vfam hg.1 B i (ιQ g D) * ∏ l ∈ Finset.range t, (vfam hg.1 B (a + l) (P.coeff (m + 1)))⁻¹ ≤ 1 ∨
        vfam hg.1 B i (ιQ g D) * ∏ l ∈ Finset.range (w - t), (vfam hg.1 B (a + w - 1 - l) (P.coeff 0))⁻¹ ≤ 1) :
    ∃ F : QRat ℚ g, F ≠ 0 ∧ (∃ z : ℚ, ∃ e : ℤ, c * σF F / F = algebraMap ℚ (QRat ℚ g) z * xQ ^ e) ∧
      ∀ I, ∃ N : ℕ, ∃ p : ℚ[X], xQ ^ N * (ιQ g D * u I / F) = ιQ g p := by
  apply finOrbit_core_of_actual_growth hg hP h0 hn hc hsol hu
  · intro ρ hρ
    obtain ⟨B,i,a,w,hB,he,hout,hgrowth,hpole⟩ := hfam ρ hρ
    rw [he]
    exact hgrowth.orbitPrime hg.1 B c i
  · intro ρ hρ
    obtain ⟨B,i,a,w,hB,he,hout,hgrowth,hpole⟩ := hfam ρ hρ
    exact ⟨B,i,a,w,hB,he,hout,hpole⟩

end JonesRec.Ore.Sys
#print axioms JonesRec.Ore.Sys.finOrbit_core_of_actual_growth

#print axioms JonesRec.Ore.Sys.finOrbit_core_of_growth_families

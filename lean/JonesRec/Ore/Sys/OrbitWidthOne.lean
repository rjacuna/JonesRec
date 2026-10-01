import JonesRec.Ore.Sys.OrbitGrowthPolynomial

/-! Width-one finite-orbit windows need no pole divisor. Singular places are
used as representatives, so the source and the signed divisor are units at
every other point of each orbit. The original companion-system identity and
actual growth products remain explicit hypotheses. -/
namespace JonesRec.Ore.Sys
open Polynomial IsDedekindDomain WithZero JonesRec.Ore JonesRec.Ore.DCurv Multiplicative
noncomputable section
variable {g : ℚ}

theorem finOrbit_width_one
    (hg : g ≠ 0 ∧ g ≠ 1 ∧ g ≠ -1) {P : Dg g} {m s : ℕ} (hP : PolyCoeffs P)
    (h0 : P.coeff 0 ≠ 0) (hn : P.coeff (m+1) ≠ 0) {c Om : QRat ℚ g}
    (hc : c ≠ 0) (hOm : Om ≠ 0)
    {u : Incr s (m+1) → QRat ℚ g} (hsol : IsSol P (m+1) s c u) (hu : ∃ I, u I ≠ 0)
    (hgrowth : ∀ B : HeightOneSpectrum ℚ[X], X ∉ B.asIdeal → ∃ a : ℤ, ∃ w : ℕ,
      (∀ j, (j<a ∨ a+w≤j) → vfam hg.1 B j c=1 ∧ vfam hg.1 B j Om=1) ∧
      (∏ j ∈ Finset.range w, vfam hg.1 B (a+j) c)=∏ j ∈ Finset.range w, vfam hg.1 B (a+j) Om)
    (hcover : ∀ ρ : HeightOneSpectrum ℚ[X], X ∉ ρ.asIdeal →
      ∃ B : HeightOneSpectrum ℚ[X], ∃ i : ℤ,
        X ∉ B.asIdeal ∧ ρ=orbitPrime hg.1 B i ∧
        ∀ j : ℤ, j ≠ 0 → vfam hg.1 B j (P.coeff 0)=1 ∧
          vfam hg.1 B j (P.coeff (m+1))=1 ∧ vfam hg.1 B j Om=1) :
    ∃ F : QRat ℚ g, F ≠ 0 ∧
      (∃ z : ℚ, ∃ e : ℤ, c*σF F/F=algebraMap ℚ (QRat ℚ g) z*xQ^e*Om) ∧
      ∀ I, ∃ N : ℕ, ∃ p : ℚ[X], xQ^N*(u I/F)=ιQ g p := by
  have hfam : ∀ ρ : HeightOneSpectrum ℚ[X], X ∉ ρ.asIdeal →
      ∃ B : HeightOneSpectrum ℚ[X], ∃ i : ℤ,
        X ∉ B.asIdeal ∧ ρ=orbitPrime hg.1 B i ∧
        ∀ j : ℤ, (j<0 ∨ (1:ℤ)≤j) → vfam hg.1 B j (P.coeff 0)=1 ∧
          vfam hg.1 B j (P.coeff (m+1))=1 ∧ vfam hg.1 B j Om=1 := by
    intro ρ hρ
    obtain ⟨B,i,hB,he,hout⟩ := hcover ρ hρ
    exact ⟨B,i,hB,he,fun j hj => hout j (by omega)⟩
  obtain ⟨F,hF,hgauge,hpoly⟩ := finOrbit_signed_growth_core hg hP h0 hn hc hOm hsol hu 1 hgrowth
    (by
      intro ρ hρ
      obtain ⟨B,i,hB,he,hout⟩ := hfam ρ hρ
      refine ⟨B,i,0,1,hB,he,?_,?_⟩
      · simpa using hout
      · intro t _ ht htw
        omega)
  refine ⟨F,hF,hgauge,?_⟩
  simpa only [map_one,one_mul] using hpoly

/-- A finite supplied representative family plus genuinely regular remaining
orbits gives the width-one cover. No nonzero growth is dropped. -/
theorem width_one_cover_of_finite_representatives {ι : Type*}
    (hg : g ≠ 0) (P : Dg g) (m : ℕ) (Om : QRat ℚ g)
    (I : Finset ι) (B : ι → HeightOneSpectrum ℚ[X])
    (hB : ∀ l ∈ I, X ∉ (B l).asIdeal)
    (hsource : ∀ l ∈ I, ∀ j : ℤ, j ≠ 0 → vfam hg (B l) j (P.coeff 0)=1 ∧
      vfam hg (B l) j (P.coeff (m+1))=1 ∧ vfam hg (B l) j Om=1)
    (hcover : ∀ ρ : HeightOneSpectrum ℚ[X], X ∉ ρ.asIdeal →
      (∃ l ∈ I, ∃ i : ℤ, ρ=orbitPrime hg (B l) i) ∨
      ∀ j : ℤ, vfam hg ρ j (P.coeff 0)=1 ∧
        vfam hg ρ j (P.coeff (m+1))=1 ∧ vfam hg ρ j Om=1) :
    ∀ ρ : HeightOneSpectrum ℚ[X], X ∉ ρ.asIdeal →
      ∃ V : HeightOneSpectrum ℚ[X], ∃ i : ℤ,
        X ∉ V.asIdeal ∧ ρ=orbitPrime hg V i ∧
        ∀ j : ℤ, j ≠ 0 → vfam hg V j (P.coeff 0)=1 ∧
          vfam hg V j (P.coeff (m+1))=1 ∧ vfam hg V j Om=1 := by
  intro ρ hρ
  rcases hcover ρ hρ with ⟨l,hl,i,he⟩ | hregular
  · exact ⟨B l,i,hB l hl,he,hsource l hl⟩
  · exact ⟨ρ,0,hρ,(orbitPrime_zero hg ρ).symm,fun j _ => hregular j⟩
end
end JonesRec.Ore.Sys
#print axioms JonesRec.Ore.Sys.finOrbit_width_one
#print axioms JonesRec.Ore.Sys.width_one_cover_of_finite_representatives

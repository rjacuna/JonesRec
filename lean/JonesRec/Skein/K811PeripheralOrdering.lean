import JonesRec.Skein.K811FusionCirculation
import JonesRec.Skein.K811RelativePeripheralZero

/-! Actual core-only and whole-bundle loop orderings at the fundamental seam.
These are concrete TL coupons, not an assumed peripheral ideal relation. -/
namespace JonesRec.Skein
open JonesRec.TLC
universe u
variable {K : Type*} [Field K]

noncomputable def coreMeridianClosingCoupon811 (T : TLCat.{u} K) (A : K)
    (c : ℕ) : T.End (c+1) :=
  T.comp (negativeBundleTwist T A c 1 ^ 4)
    (T.comp (T.wr (bareEncircling T A c)) (T.ff (c+1) c 1))

noncomputable def coreMeridianReadout811 (T : TLCat.{u} K) (A : K)
    (c : ℕ) : K :=
  T.tr (c+1) (T.comp (raw811Cut T A (c+1))
    (coreMeridianClosingCoupon811 T A c))

/-- The loop encloses the core alone, before adding the fundamental ribbon.
The actual enclosing diagram is evaluated at every core color, including zero. -/
theorem actual811_padded_core_meridian (T : TLCat.{u} K) (A : K)
    (hA : A ≠ 0) (h4 : A^(2 : ℤ)-A^(-2 : ℤ) ≠ 0)
    (hδ : TLCat.HδB T A) (hδ0 : T.δ ≠ 0) (c : ℕ)
    (hΔ : ∀ k ≤ c+1, JW.Δ T.δ k ≠ 0)
    (hq : ∀ i, 1 ≤ i → i ≤ c+2 → Engine.qint A i ≠ 0) :
    T.comp (T.wr (bareEncircling T A c)) (T.ff (c+1) c 1) =
      (-Engine.casimir A c) • T.ff (c+1) c 1 := by
  have hf : T.ff (c+1) c 1 = T.f (c+1) c := by
    unfold TLCat.ff TLCat.fsh
    rw [JW.f_one, mul_one]
  rw [hf, ← T.wr_f c c le_rfl, ← T.wr_comp, bareEncircling_project,
    encirclingDiagram_eq_all T A hA h4 hδ hδ0 c hΔ hq,
    T.wr_smul, T.wr_f c c le_rfl]

/-- The core-only meridian weights the input color rather than the output
fusion channels. This distinguishes the two geometric loop placements. -/
theorem actual811_core_meridian_readout (T : TLCat.{u} K) (A : K)
    (hA : A ≠ 0) (h4 : A^(2 : ℤ)-A^(-2 : ℤ) ≠ 0)
    (hδ : TLCat.HδB T A) (hδ0 : T.δ ≠ 0) (c : ℕ)
    (hΔ : ∀ k ≤ c+1, JW.Δ T.δ k ≠ 0)
    (hq : ∀ i, 1 ≤ i → i ≤ c+2 → Engine.qint A i ≠ 0) :
    coreMeridianReadout811 T A c =
      -Engine.casimir A c * zeroFramed811ParallelReadout T A c 1 := by
  unfold coreMeridianReadout811 coreMeridianClosingCoupon811
    zeroFramed811ParallelReadout
  rw [actual811_padded_core_meridian T A hA h4 hδ hδ0 c hΔ hq,
    T.comp_smul_right, T.comp_smul_right, map_smul, smul_eq_mul]

/-- Formal all-color input-weighted neighboring Jones readout. No
annihilation or equality of the two loop placements is an assumption. -/
theorem formal_actual811_core_meridian_jones (T : TLCat.{u} (RatFunc ℚ))
    (D : TLCat.Dagger T)
    (hδ : T.δ = -((RatFunc.X : RatFunc ℚ)^(2 : ℤ) +
      (RatFunc.X : RatFunc ℚ)^(-2 : ℤ))) (n : ℕ) :
    coreMeridianReadout811 T RatFunc.X (n+1) =
      -Engine.casimir RatFunc.X (n+1) *
        (JW.Δ T.δ n * Holonomic.PlatSymbolic.jones Ore.Check.PlatSources.p811 n +
         JW.Δ T.δ (n+2) * Holonomic.PlatSymbolic.jones Ore.Check.PlatSources.p811 (n+2)) := by
  have hq1 := Recon.Specialise.qint_X_ne (K := ℚ) 1 (by omega)
  have hq2 := Recon.Specialise.qint_X_ne (K := ℚ) 2 (by omega)
  have h4 := h4_of_qint (RatFunc.X : RatFunc ℚ) hq1
  have hδ0 := δ_ne_of_qint (RatFunc.X : RatFunc ℚ) hδ hq1 hq2
  have hΔ := Δ_ne_of_qint (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero hδ (n+2)
    (fun k hk _ => Recon.Specialise.qint_X_ne (K := ℚ) k hk)
  rw [actual811_core_meridian_readout T RatFunc.X RatFunc.X_ne_zero h4 hδ hδ0
    (n+1) hΔ (fun k hk _ => Recon.Specialise.qint_X_ne (K := ℚ) k hk),
    formal_actual811_fundamental_parallel T D hδ n]

#print axioms actual811_padded_core_meridian
#print axioms actual811_core_meridian_readout
#print axioms formal_actual811_core_meridian_jones
end JonesRec.Skein

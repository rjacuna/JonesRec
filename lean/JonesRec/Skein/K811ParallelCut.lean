import JonesRec.Skein.FusedParallelTrace
import JonesRec.Skein.K811PlatNormalization
import JonesRec.Skein.SatelliteBundleFraming

/-! A literal unprojected three-block cut of the stored 8_11 four-plat.
The cut has no global f_(a+b): inserting that projector would erase the
lower fusion channel of the a-colored plus b-colored satellite.

The two-channel trace theorem is actual TL evaluation. Still required:
transport each fusion coupon around the component (using IsPlatKnot),
identify the resulting cut with the lower-color cut, and normalize its
full-bundle framing. No peripheral or annihilation premise is used here. -/
namespace JonesRec.Skein
open JonesRec.TLC
universe u
variable {K : Type*} [Field K]

/-- Delete the standard left cup and its matching cap, retaining the
right return ribbon as the trace boundary. The word is unchanged. -/
noncomputable def raw811Cut (T : TLCat.{u} K) (A : K) (n : ℕ) : T.End n :=
  T.comp (T.capsG n 0 n)
    (T.comp (T.eqH (by omega : n+n+n = n+2*n))
      (T.comp (T.cable A n K811BoundaryWord.word)
        (T.comp (T.eqH (by omega : n+2*n = n+n+n)) (T.cupsG n 0 n))))

theorem raw811Cut_zero (T : TLCat.{u} K) (A : K) :
    raw811Cut T A 0 = T.id 0 := by
  have hc : ∀ w : List ℤ, T.cable A 0 w = 1 := by
    intro w; induction w with
    | nil => rfl
    | cons l w ih => simp [TLCat.cable, ih, TLCat.cross, TLCat.Xab_zero]
  simp only [raw811Cut, hc, Nat.zero_add, Nat.mul_zero, TLCat.cupsG_zero,
    TLCat.capsG_zero, T.eqH_self, T.one_def, T.comp_id]

/-- Actual two-box insertion at the cut. This defines a diagram readout,
not a claim that a meridian or longitude equals an individual shift. -/
noncomputable def raw811ParallelReadout (T : TLCat.{u} K) (A : K) (a b : ℕ) : K :=
  T.tr (a+b) (T.comp (raw811Cut T A (a+b)) (T.ff (a+b) a b))

theorem actual811_parallel_channels (T : TLCat.{u} K) (A : K) (hδ0 : T.δ ≠ 0)
    (n : ℕ) (hΔ : ∀ k ≤ n+2, JW.Δ T.δ k ≠ 0) :
    raw811ParallelReadout T A (n+1) 1 =
      (JW.Δ T.δ n / T.θg (n+1) 1 n) *
        T.tr n (T.comp (T.Vsg (n+1) 1 n)
          (T.comp (raw811Cut T A (n+1+1)) (T.Vg (n+1) 1 n))) +
      (JW.Δ T.δ (n+2) / T.θg (n+1) 1 (n+2)) *
        T.tr (n+2) (T.comp (T.Vsg (n+1) 1 (n+2))
          (T.comp (raw811Cut T A (n+1+1)) (T.Vg (n+1) 1 (n+2)))) := by
  exact actual_fundamental_parallel_readout T hδ0 n hΔ (raw811Cut T A (n+1+1))

theorem actual811_parallel_color_zero (T : TLCat.{u} K) (A : K) :
    raw811ParallelReadout T A 0 1 = T.tr 1 (raw811Cut T A 1) := by
  exact actual_fundamental_parallel_zero T (raw811Cut T A 1)

/-- Four negative full twists on the entire parallel bundle are placed at
its cut. This retains mutual ribbon framing until after channel reduction. -/
noncomputable def zeroFramed811ParallelReadout (T : TLCat.{u} K) (A : K)
    (a b : ℕ) : K :=
  T.tr (a+b) (T.comp (raw811Cut T A (a+b))
    (T.comp (negativeBundleTwist T A a b ^ 4) (T.ff (a+b) a b)))

theorem actual811_zero_framed_channel (T : TLCat.{u} K) (A : K) (hA : A ≠ 0)
    (hδ : TLCat.HδB T A) (a b c : ℕ) (ha : TLCat.Adm a b c)
    (hΔ : ∀ j ≤ a+b, JW.Δ T.δ j ≠ 0) :
    T.tr c (T.comp (T.Vsg a b c)
      (T.comp (T.comp (raw811Cut T A (a+b)) (negativeBundleTwist T A a b ^ 4))
        (T.Vg a b c))) =
      ((ribbonScalar A c)⁻¹)^4 *
        T.tr c (T.comp (T.Vsg a b c)
          (T.comp (raw811Cut T A (a+b)) (T.Vg a b c))) := by
  rw [T.comp_assoc, actual_negative_bundle_framing_pow T A hA hδ a b c 4 ha hΔ,
    T.comp_smul_right, T.comp_smul_right, map_smul]
  rfl

theorem actual811_zero_framed_color_zero (T : TLCat.{u} K) (A : K) :
    zeroFramed811ParallelReadout T A 0 1 =
      ((ribbonScalar A 1)⁻¹)^4 * T.tr 1 (raw811Cut T A 1) := by
  have hm : ribbonScalar A 0 = 1 := by simp [ribbonScalar]
  have hb : negativeBundleTwist T A 0 1 = (ribbonScalar A 1)⁻¹ • T.id 1 := by
    simp only [negativeBundleTwist, hm, one_mul, Nat.zero_add, T.Xab_zero_right,
      T.Xab_zero, T.one_def, T.comp_id]
  unfold zeroFramed811ParallelReadout
  simp only [Nat.zero_add, hb, ← T.one_def, smul_pow, one_pow]
  have hf : T.ff 1 0 1 = T.id 1 := by change (1 : T.End 1)*1=1; simp
  rw [hf, T.one_def, T.comp_smul_left, T.comp_id, T.comp_smul_right, T.comp_id, map_smul]
  rfl

#print axioms actual811_zero_framed_color_zero
/-- This is the precise remaining coupon-circulation expression. It is
left explicit, without replacing it by a lower-color Jones value. -/
theorem actual811_zero_framed_channels (T : TLCat.{u} K) (A : K) (hA : A ≠ 0)
    (hδ : TLCat.HδB T A) (hδ0 : T.δ ≠ 0)
    (n : ℕ) (hΔ : ∀ k ≤ n+2, JW.Δ T.δ k ≠ 0) :
    zeroFramed811ParallelReadout T A (n+1) 1 =
      (JW.Δ T.δ n / T.θg (n+1) 1 n) * ((ribbonScalar A n)⁻¹)^4 *
        T.tr n (T.comp (T.Vsg (n+1) 1 n)
          (T.comp (raw811Cut T A (n+1+1)) (T.Vg (n+1) 1 n))) +
      (JW.Δ T.δ (n+2) / T.θg (n+1) 1 (n+2)) * ((ribbonScalar A (n+2))⁻¹)^4 *
        T.tr (n+2) (T.comp (T.Vsg (n+1) 1 (n+2))
          (T.comp (raw811Cut T A (n+1+1)) (T.Vg (n+1) 1 (n+2)))) := by
  unfold zeroFramed811ParallelReadout
  rw [← T.comp_assoc, actual_fundamental_parallel_readout T hδ0 n hΔ]
  rw [actual811_zero_framed_channel T A hA hδ (n+1) 1 n (by unfold TLCat.Adm; omega)
      (fun j hj => hΔ j (by omega)),
    actual811_zero_framed_channel T A hA hδ (n+1) 1 (n+2)
      (by unfold TLCat.Adm; omega) (fun j hj => hΔ j (by omega))]
  ring

#print axioms actual811_zero_framed_channels
#print axioms actual811_parallel_channels
#print axioms actual811_parallel_color_zero
end JonesRec.Skein

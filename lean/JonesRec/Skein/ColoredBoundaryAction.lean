import JonesRec.Skein.TLCBraidLinearEquiv
import JonesRec.Skein.ColoredBraidInvariant
import Mathlib.Algebra.Module.Submodule.Equiv

/-! Actual block crossings as equivalences of the actual colored boundary
space. Existing Mathlib restriction is reused, retaining both forward and
inverse preservation. This lets the stored-word DAG use ordinary algebraic
conjugation without extending a projected-space identity to arbitrary tangles. -/
namespace JonesRec.Skein
open JonesRec.TLC
universe u
variable {K : Type*} [Field K]

theorem invariant_submodule_map_eq {M : Type*} [AddCommGroup M] [Module K M]
    (e : M ≃ₗ[K] M) (P : Submodule K M)
    (hf : ∀ x ∈ P, e x ∈ P) (hi : ∀ x ∈ P, e.symm x ∈ P) :
    P.map e.toLinearMap = P := by
  apply le_antisymm
  · rintro x ⟨y, hy, rfl⟩
    exact hf y hy
  · intro x hx
    exact ⟨e.symm x, hi x hx, e.apply_symm_apply x⟩

noncomputable def coloredBlockCrossEquiv (T : TLCat.{u} K) (A : K)
    (hA : A ≠ 0) (hδ : TLCat.HδB T A) (hδ0 : T.δ ≠ 0) (n : ℕ)
    (hΔ : ∀ k ≤ 3 * n, JW.Δ T.δ k ≠ 0) (l : ℤ) (hl : 0 < l) :
    T.Vsand n n n ≃ₗ[K] T.Vsand n n n :=
  (blockCrossEquiv T A hA hδ n n l hl).ofSubmodules _ _
    (invariant_submodule_map_eq _ _
      (fun x hx => by
        change T.comp (T.cross A n l) x ∈ T.Vsand n n n
        unfold TLCat.cross
        rw [if_pos hl]
        split_ifs
        · exact lastCross_mem_Vsand T A hA hδ hδ0 n hΔ hx
        · exact firstCross_mem_Vsand T A hA hδ hδ0 n hΔ hx)
      (fun x hx => by
        change T.comp (T.cross A n (-l)) x ∈ T.Vsand n n n
        unfold TLCat.cross
        rw [if_neg (show ¬ (0 : ℤ) < -l by omega), Int.natAbs_neg]
        split_ifs
        · exact lastCross_mem_Vsand T A⁻¹ (inv_ne_zero hA) hδ.inv hδ0 n hΔ hx
        · exact firstCross_mem_Vsand T A⁻¹ (inv_ne_zero hA) hδ.inv hδ0 n hΔ hx))

theorem coloredBlockCrossEquiv_apply (T : TLCat.{u} K) (A : K)
    (hA : A ≠ 0) (hδ : TLCat.HδB T A) (hδ0 : T.δ ≠ 0) (n : ℕ)
    (hΔ : ∀ k ≤ 3 * n, JW.Δ T.δ k ≠ 0) (l : ℤ) (hl : 0 < l)
    (w : T.Vsand n n n) :
    (coloredBlockCrossEquiv T A hA hδ hδ0 n hΔ l hl w : T.Hom n (n + n + n)) =
      T.comp (T.cross A n l) w := rfl

theorem coloredBlockCrossEquiv_symm_apply (T : TLCat.{u} K) (A : K)
    (hA : A ≠ 0) (hδ : TLCat.HδB T A) (hδ0 : T.δ ≠ 0) (n : ℕ)
    (hΔ : ∀ k ≤ 3 * n, JW.Δ T.δ k ≠ 0) (l : ℤ) (hl : 0 < l)
    (w : T.Vsand n n n) :
    ((coloredBlockCrossEquiv T A hA hδ hδ0 n hΔ l hl).symm w : T.Hom n (n + n + n)) =
      T.comp (T.cross A n (-l)) w := rfl

#print axioms coloredBlockCrossEquiv
end JonesRec.Skein

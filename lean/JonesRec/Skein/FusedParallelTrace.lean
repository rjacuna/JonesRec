import JonesRec.Skein.EncirclingEvaluation

/-! Exact local color-changing fusion trace for an arbitrary genuine TL
tangle. This is not a Hopf-specific evaluation. Identifying the tangle
with a framed longitude satellite of the stored knot remains geometric
work; no sequence or candidate annihilation premise occurs here. -/
namespace JonesRec.Skein
open JonesRec.TLC
universe u
variable {K : Type*} [Field K]

theorem actual_fusion_readout (T : TLCat.{u} K) (hδ0 : T.δ ≠ 0)
    (a b : ℕ) (hΔ : ∀ k ≤ a + b, JW.Δ T.δ k ≠ 0)
    (Z : T.End (a + b)) :
    T.tr (a + b) (T.comp Z (T.ff (a + b) a b)) =
      ∑ c ∈ Finset.range (a + b + 1),
        (JW.Δ T.δ c / T.θg a b c) *
          T.tr c (T.comp (T.Vsg a b c) (T.comp Z (T.Vg a b c))) := by
  let L : T.End (a + b) →ₗ[K] K := {
    toFun := fun x => T.tr (a + b) (T.comp Z x)
    map_add' := by intro x y; rw [T.comp_add_right, map_add]
    map_smul' := by intro r x; rw [T.comp_smul_right, map_smul]; rfl }
  change L (T.ff (a + b) a b) = _
  rw [T.fusion hδ0 a b hΔ, map_sum]
  apply Finset.sum_congr rfl
  intro c hc
  rw [map_smul]
  change (JW.Δ T.δ c / T.θg a b c) *
    T.tr (a + b) (T.comp Z (T.comp (T.Vg a b c) (T.Vsg a b c))) = _
  rw [← T.comp_assoc, T.tr_comp]

/-- Inserting a genuine color-one parallel projector changes the local
fusion channel only by one. The actual tangle Z need not be a double braid. -/
theorem actual_fundamental_parallel_readout (T : TLCat.{u} K) (hδ0 : T.δ ≠ 0)
    (n : ℕ) (hΔ : ∀ k ≤ n + 2, JW.Δ T.δ k ≠ 0) (Z : T.End (n + 1 + 1)) :
    T.tr (n + 1 + 1) (T.comp Z (T.ff (n + 1 + 1) (n + 1) 1)) =
      (JW.Δ T.δ n / T.θg (n + 1) 1 n) *
        T.tr n (T.comp (T.Vsg (n + 1) 1 n) (T.comp Z (T.Vg (n + 1) 1 n))) +
      (JW.Δ T.δ (n + 2) / T.θg (n + 1) 1 (n + 2)) *
        T.tr (n + 2) (T.comp (T.Vsg (n + 1) 1 (n + 2))
          (T.comp Z (T.Vg (n + 1) 1 (n + 2)))) := by
  classical
  rw [actual_fusion_readout T hδ0 (n + 1) 1 (fun k hk => hΔ k (by omega))]
  let f := fun c => (JW.Δ T.δ c / T.θg (n + 1) 1 c) *
    T.tr c (T.comp (T.Vsg (n + 1) 1 c) (T.comp Z (T.Vg (n + 1) 1 c)))
  have hs : (∑ c ∈ Finset.range (n + 1 + 1 + 1), f c) =
      ∑ c ∈ Finset.range (n + 3), if TLCat.Adm (n + 1) 1 c then f c else 0 := by
    have he : n + 1 + 1 + 1 = n + 3 := by omega
    rw [he]
    apply Finset.sum_congr rfl
    intro c hc
    by_cases ha : TLCat.Adm (n + 1) 1 c
    · rw [if_pos ha]
    · rw [if_neg ha]
      dsimp only [f]
      rw [T.Vg_eq_zero ha, T.comp_zero, T.comp_zero, map_zero, mul_zero]
  change (∑ c ∈ Finset.range (n + 1 + 1 + 1), f c) = f n + f (n + 2)
  rw [hs, unit_channel_sum]

#print axioms actual_fundamental_parallel_readout

/-- The color-zero endpoint has only the color-one channel. The actual
projectors reduce to the identity; no positive-color extrapolation is used. -/
theorem actual_fundamental_parallel_zero (T : TLCat.{u} K) (Z : T.End 1) :
    T.tr 1 (T.comp Z (T.ff 1 0 1)) = T.tr 1 Z := by
  have hf : T.ff 1 0 1 = T.id 1 := by
    change (1 : T.End 1) * 1 = 1
    simp
  rw [hf, T.comp_id]

#print axioms actual_fundamental_parallel_zero
end JonesRec.Skein

import JonesRec.TL.Words

/-!
# Schur's lemma for generated morphisms (N2)

For `x ∈ Gen z z'`, the sandwich `f_{z'} ∘ x ∘ f_z` is `0` when `z ≠ z'` (`schur_ne`) and a scalar multiple
of `f_z` when `z = z'` (`schur_eq`). By `gen_le_NFs` it suffices to treat a normal word `U ∘ D`: a cup word
with at least one cup is killed by `f` on its target (`f_cupW`), a cap word with at least one cap kills `f` on
its source (`capW_f`), and an empty word is the identity (`CupW.eq_id`, `CapW.eq_id`).
-/

namespace JonesRec
namespace TLC
universe u
namespace TLCat
variable {K : Type*} [Field K] (T : TLCat.{u} K)

theorem CupW.le {n m : ℕ} {U : T.Hom n m} (h : T.CupW n m U) : n ≤ m := by
  induction h with
  | id => exact le_rfl
  | cup i hi _ ih => omega

theorem CapW.le {n m : ℕ} {D : T.Hom n m} (h : T.CapW n m D) : m ≤ n := by
  induction h with
  | id => exact le_rfl
  | cap i hi _ ih => omega

theorem CupW.eq_id {n : ℕ} {U : T.Hom n n} (h : T.CupW n n U) : U = T.id n := by
  cases h with
  | id => rfl
  | cup i hi h' => have := CupW.le T h'; omega

theorem CapW.eq_id {n : ℕ} {D : T.Hom n n} (h : T.CapW n n D) : D = T.id n := by
  cases h with
  | id => rfl
  | cap i hi h' => have := CapW.le T h'; omega

/-- A cup word with at least one cup is killed by `f` on its target. -/
theorem f_cupW (hδ : T.δ ≠ 0) {n m : ℕ} {U : T.Hom n m} (hU : T.CupW n m U)
    (hΔ : ∀ k < m, JW.Δ T.δ k ≠ 0) : T.comp (T.f m m) U = 0 ∨ n = m := by
  induction hU with
  | id => exact Or.inr rfl
  | @cup M₀ i hi U₀ _ _ =>
    left
    rw [← T.comp_assoc, T.f_cup_eq_zero M₀ i (M₀ + 2) hδ (by omega) le_rfl hi (fun k hk => hΔ k hk),
      T.zero_comp]

/-- A cap word with at least one cap kills `f` on its source. -/
theorem capW_f (hδ : T.δ ≠ 0) {n m : ℕ} {D : T.Hom n m} (hD : T.CapW n m D)
    (hΔ : ∀ k < n, JW.Δ T.δ k ≠ 0) : T.comp D (T.f n n) = 0 ∨ n = m := by
  induction hD with
  | id => exact Or.inr rfl
  | @cap m' k i hi x _ _ =>
    left
    rw [T.comp_assoc, T.cap_f_eq_zero m' i (m' + 2) hδ (by omega) le_rfl hi (fun k hk => hΔ k hk),
      T.comp_zero]

/-- The sandwich of a normal word: zero, or (when `z = z'`) the word is the identity. -/
theorem sandwich_NF (hδ : T.δ ≠ 0) {z z' : ℕ} (hΔ : ∀ k < max z z', JW.Δ T.δ k ≠ 0) {x : T.Hom z z'}
    (hx : x ∈ T.NF z z') : T.comp x (T.f z z) = 0 ∨ T.comp (T.f z' z') x = 0 ∨ ∃ h : z = z', h ▸ x = T.id z := by
  obtain ⟨l, U, D, hU, hD, rfl⟩ := hx
  rcases T.capW_f hδ hD (fun k hk => hΔ k (by omega)) with h | rfl
  · left; rw [T.comp_assoc, h, T.comp_zero]
  rw [CapW.eq_id T hD, T.comp_id]
  rcases T.f_cupW hδ hU (fun k hk => hΔ k (by omega)) with h | rfl
  · right; left; exact h
  · right; right; exact ⟨rfl, CupW.eq_id T hU⟩

/-- **Schur, off the diagonal.** -/
theorem schur_ne (hδ : T.δ ≠ 0) {z z' : ℕ} (hΔ : ∀ k < max z z', JW.Δ T.δ k ≠ 0) (hzz : z ≠ z')
    {x : T.Hom z z'} (hx : x ∈ T.Gen z z') : T.comp (T.f z' z') (T.comp x (T.f z z)) = 0 := by
  have hx' := T.gen_le_NFs z z' hx
  clear hx
  induction hx' using Submodule.span_induction with
  | mem x hx =>
    rcases T.sandwich_NF hδ hΔ hx with h | h | ⟨h, _⟩
    · rw [h, T.comp_zero]
    · rw [← T.comp_assoc, h, T.zero_comp]
    · exact absurd h hzz
  | zero => rw [T.zero_comp, T.comp_zero]
  | add x y _ _ hx hy => rw [T.comp_add_left, T.comp_add_right, hx, hy, add_zero]
  | smul c x _ hx => rw [T.comp_smul_left, T.comp_smul_right, hx, smul_zero]

/-- **Schur, on the diagonal**: the sandwich is a multiple of `f z`. -/
theorem schur_eq (hδ : T.δ ≠ 0) {z : ℕ} (hΔ : ∀ k < z, JW.Δ T.δ k ≠ 0) {x : T.Hom z z} (hx : x ∈ T.Gen z z) :
    ∃ c : K, T.comp (T.f z z) (T.comp x (T.f z z)) = c • T.f z z := by
  have hx' := T.gen_le_NFs z z hx
  clear hx
  induction hx' using Submodule.span_induction with
  | mem x hx =>
    rcases T.sandwich_NF hδ (by simpa using hΔ) hx with h | h | ⟨h, hid⟩
    · exact ⟨0, by rw [h, T.comp_zero, zero_smul]⟩
    · exact ⟨0, by rw [← T.comp_assoc, h, T.zero_comp, zero_smul]⟩
    · refine ⟨1, ?_⟩
      have hid' : x = T.id z := hid
      rw [hid', T.id_comp, one_smul, ← T.mul_def, JW.idem (T.tl z) z le_rfl (fun k hk => hΔ k hk)]
  | zero => exact ⟨0, by rw [T.zero_comp, T.comp_zero, zero_smul]⟩
  | add x y _ _ hx hy =>
    obtain ⟨c, hc⟩ := hx; obtain ⟨d, hd⟩ := hy
    exact ⟨c + d, by rw [T.comp_add_left, T.comp_add_right, hc, hd, add_smul]⟩
  | smul a x _ hx =>
    obtain ⟨c, hc⟩ := hx
    exact ⟨a * c, by rw [T.comp_smul_left, T.comp_smul_right, hc, smul_smul]⟩

end TLCat
end TLC
end JonesRec

#print axioms JonesRec.TLC.TLCat.sandwich_NF
#print axioms JonesRec.TLC.TLCat.schur_ne
#print axioms JonesRec.TLC.TLCat.schur_eq

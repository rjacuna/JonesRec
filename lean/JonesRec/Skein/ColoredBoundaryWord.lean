import JonesRec.Skein.ColoredBoundaryOperators
import JonesRec.Skein.K811AttachingVacuum

/-! The preserved colored boundary equivalence is bound to the literal
stored cable and its literal inverse. This is the remaining word-action
seam after local polynomial conjugacy; no closed-knot or Ann claim follows. -/
namespace JonesRec.Skein
open JonesRec.TLC
universe u
variable {K : Type*} [Field K]

noncomputable def coloredStoredLetter (T : TLCat.{u} K) (A : K) (hA : A ≠ 0)
    (hδ : TLCat.HδB T A) (hδ0 : T.δ ≠ 0) (n : ℕ)
    (hΔ : ∀ k ≤ 3 * n, JW.Δ T.δ k ≠ 0) (l : ℤ) :
    T.Vsand n n n ≃ₗ[K] T.Vsand n n n :=
  if l = 2 then coloredBlockCrossEquiv T A hA hδ hδ0 n hΔ 2 (by decide)
  else (coloredBlockCrossEquiv T A hA hδ hδ0 n hΔ 1 (by decide)).symm

noncomputable def coloredStoredWord (T : TLCat.{u} K) (A : K) (hA : A ≠ 0)
    (hδ : TLCat.HδB T A) (hδ0 : T.δ ≠ 0) (n : ℕ)
    (hΔ : ∀ k ≤ 3 * n, JW.Δ T.δ k ≠ 0) :
    List ℤ → T.Vsand n n n ≃ₗ[K] T.Vsand n n n
  | [] => LinearEquiv.refl K _
  | l :: w => (coloredStoredLetter T A hA hδ hδ0 n hΔ l).trans
      (coloredStoredWord T A hA hδ hδ0 n hΔ w)

theorem coloredStoredLetter_apply (T : TLCat.{u} K) (A : K) (hA : A ≠ 0)
    (hδ : TLCat.HδB T A) (hδ0 : T.δ ≠ 0) (n : ℕ)
    (hΔ : ∀ k ≤ 3 * n, JW.Δ T.δ k ≠ 0) (l : ℤ) (hl : l = 2 ∨ l = -1)
    (w : T.Vsand n n n) :
    (coloredStoredLetter T A hA hδ hδ0 n hΔ l w : T.Hom n (n + n + n)) =
      T.comp (T.cross A n l) w.val := by
  rcases hl with rfl | rfl
  · simp only [coloredStoredLetter, if_pos rfl]
    rfl
  · simp only [coloredStoredLetter, show (-1 : ℤ) ≠ 2 by decide, if_false]
    rfl

theorem coloredStoredWord_apply (T : TLCat.{u} K) (A : K) (hA : A ≠ 0)
    (hδ : TLCat.HδB T A) (hδ0 : T.δ ≠ 0) (n : ℕ)
    (hΔ : ∀ k ≤ 3 * n, JW.Δ T.δ k ≠ 0) (w : List ℤ)
    (hl : ∀ l ∈ w, l = 2 ∨ l = -1) (t : T.Vsand n n n) :
    (coloredStoredWord T A hA hδ hδ0 n hΔ w t : T.Hom n (n + n + n)) =
      T.comp (T.cable A n w) t.val := by
  induction w generalizing t with
  | nil =>
    change t.val = T.comp (1 : T.End (n + n + n)) t.val
    rw [T.one_def, T.id_comp]
  | cons l w ih =>
    change (coloredStoredWord T A hA hδ hδ0 n hΔ w
      (coloredStoredLetter T A hA hδ hδ0 n hΔ l t) : T.Hom n (n + n + n)) = _
    rw [ih (fun k hk => hl k (List.mem_cons_of_mem l hk)),
      coloredStoredLetter_apply T A hA hδ hδ0 n hΔ l (hl l List.mem_cons_self) t,
      TLCat.cable, T.mul_def, T.comp_assoc]

theorem colored811Word_symm_apply (T : TLCat.{u} K) (A : K) (hA : A ≠ 0)
    (hδ : TLCat.HδB T A) (hδ0 : T.δ ≠ 0) (n : ℕ)
    (hΔ : ∀ k ≤ 3 * n, JW.Δ T.δ k ≠ 0) (t : T.Vsand n n n) :
    ((coloredStoredWord T A hA hδ hδ0 n hΔ K811BoundaryWord.word).symm t :
      T.Hom n (n + n + n)) =
      T.comp (T.cable A n K811BoundaryWord.inverseWord) t.val := by
  let e := coloredStoredWord T A hA hδ hδ0 n hΔ K811BoundaryWord.word
  have hl : ∀ l ∈ K811BoundaryWord.word, l = 2 ∨ l = -1 := by
    intro l hl
    simp [K811BoundaryWord.word] at hl
    omega
  have he : T.comp (T.cable A n K811BoundaryWord.word) (e.symm t).val = t.val := by
    rw [← coloredStoredWord_apply T A hA hδ hδ0 n hΔ _ hl]
    exact congrArg Subtype.val (e.apply_symm_apply t)
  have hi : T.comp (T.cable A n K811BoundaryWord.inverseWord)
      (T.cable A n K811BoundaryWord.word) = T.id _ := by
    simpa only [T.mul_def, T.one_def] using K811AttachingVacuum.inverse_cable T A hA hδ n
  have h := congrArg (fun z => T.comp (T.cable A n K811BoundaryWord.inverseWord) z) he
  rw [← T.comp_assoc, hi, T.id_comp] at h
  exact h

#print axioms coloredStoredWord_apply
#print axioms colored811Word_symm_apply

/-- The genuine restricted conjugation is the literal forward transported
cup-loop diagram, on every generated projected colored tangle. -/
theorem colored811CupLoop_conj_apply (T : TLCat.{u} K) (D : TLCat.Dagger T)
    (A : K) (hA : A ≠ 0) (h4 : A ^ (2 : ℤ) - A ^ (-2 : ℤ) ≠ 0)
    (hδ : TLCat.HδB T A) (hδ0 : T.δ ≠ 0) (n : ℕ)
    (hΔ : ∀ k ≤ 3 * n + 1, JW.Δ T.δ k ≠ 0)
    (hq : ∀ k, 1 ≤ k → k ≤ 2 * n + 2 → Engine.qint A k ≠ 0)
    (t : T.Vsand n n n) :
    let e := coloredStoredWord T A hA hδ hδ0 n (fun k hk => hΔ k (by omega))
      K811BoundaryWord.word
    let X := coloredFirstPairLoop T D A hA h4 hδ hδ0 n hΔ hq
    (((e.conjAlgEquiv K) X) t : T.Hom n (n + n + n)) =
      T.comp (K811AttachingVacuum.lowerCupLoop T A n) t.val := by
  let hd : ∀ k ≤ 3 * n, JW.Δ T.δ k ≠ 0 :=
    fun k hk => hΔ k (show k ≤ 3 * n + 1 by omega)
  let e := coloredStoredWord T A hA hδ hδ0 n hd K811BoundaryWord.word
  let X := coloredFirstPairLoop T D A hA h4 hδ hδ0 n hΔ hq
  have hl : ∀ l ∈ K811BoundaryWord.word, l = 2 ∨ l = -1 := by
    intro l hl
    simp [K811BoundaryWord.word] at hl
    omega
  change (e (X (e.symm t)) : T.Hom n (n + n + n)) = _
  rw [coloredStoredWord_apply T A hA hδ hδ0 n hd _ hl]
  change T.comp (T.cable A n K811BoundaryWord.word)
    (T.comp (firstPairLoop T A n) (e.symm t).val) = _
  rw [colored811Word_symm_apply T A hA hδ hδ0 n hd]
  simp only [K811AttachingVacuum.lowerCupLoop, T.comp_assoc]

#print axioms colored811CupLoop_conj_apply
end JonesRec.Skein

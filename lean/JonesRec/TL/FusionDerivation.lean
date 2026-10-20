import JonesRec.TL.GeneralRecoupling

/-! Finite fusion derivations inside arbitrary linear tangle contexts.
Local steps are the derived arbitrary-colour TL recoupling theorem; there is
no constructor accepting an unproved equality. Closure under addition and
scalar multiplication handles expansions of weighted trees, while transitivity
handles any finite sequence of local changes of association.
-/
namespace JonesRec.TLC
universe u
variable {K M : Type*} [Field K] [AddCommGroup M] [Module K M]

inductive FusionDerivation (T : TLCat.{u} K) : M → M → Prop where
  | refl (a : M) : FusionDerivation T a a
  | trans {a b c : M} : FusionDerivation T a b → FusionDerivation T b c → FusionDerivation T a c
  | add {a a' b b' : M} : FusionDerivation T a a' → FusionDerivation T b b' →
      FusionDerivation T (a+b) (a'+b')
  | smul (k : K) {a b : M} : FusionDerivation T a b → FusionDerivation T (k • a) (k • b)
  | recouple (D : T.Dagger) (hδ : T.δ ≠ 0) (x b c z y : ℕ)
      (hΔ : ∀ k ≤ max (x+b+c) z, JonesRec.JW.Δ T.δ k ≠ 0) (hy : y ≤ x+b)
      (hregular : ∀ e ≤ b+c, T.treeRight hδ x b c z e = 0 ∨
        T.rightTreeNorm hδ x b c z e ≠ 0)
      (context : T.Hom z (x+b+c) →ₗ[K] M) :
      FusionDerivation T (context (T.treeLeft x b c z y))
        (∑ e ∈ Finset.range (b+c+1),
          (T.tetNet hδ y x z e c b / T.rightTreeNorm hδ x b c z e) •
            context (T.treeRight hδ x b c z e))

/-- Every finite weighted fusion derivation preserves its actual TL denotation. -/
theorem FusionDerivation.sound {T : TLCat.{u} K} {a b : M}
    (h : FusionDerivation T a b) : a=b := by
  induction h with
  | refl => rfl
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | add _ _ ih₁ ih₂ => rw [ih₁, ih₂]
  | smul _ _ ih => rw [ih]
  | recouple D hδ x b c z y hΔ hy hregular context =>
    exact T.recouple_general_in_context D hδ x b c z y hΔ hy hregular context

/-- A completed finite derivation may be reused as a checkpoint without
repeating the recoupling mathematics. -/
theorem FusionDerivation.resume {T : TLCat.{u} K} {a b c : M}
    (first : FusionDerivation T a b) (remaining : FusionDerivation T b c) : a=c :=
  (first.trans remaining).sound

end JonesRec.TLC
#print axioms JonesRec.TLC.FusionDerivation.sound
#print axioms JonesRec.TLC.FusionDerivation.resume

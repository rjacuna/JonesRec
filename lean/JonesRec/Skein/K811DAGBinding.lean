import JonesRec.Skein.K811DAGQuote
import JonesRec.Skein.ColoredBoundaryWord

/-! The corrected certificate is bound to the actual stored cup-loop
diagram. Every identity remains restricted to the preserved colored space.
This does not identify an internal pair loop with a peripheral longitude. -/
namespace JonesRec.Skein
open JonesRec.TLC
universe u
variable {K : Type*} [Field K]

theorem actual_conjAlgEquiv_trans {M : Type*} [AddCommGroup M] [Module K M]
    (e f : M ≃ₗ[K] M) :
    (e.conjAlgEquiv K).trans (f.conjAlgEquiv K) = (e.trans f).conjAlgEquiv K := by
  ext Z t
  rfl

theorem coloredStoredWord_conjAlgEquiv (T : TLCat.{u} K) (A : K) (hA : A ≠ 0)
    (hδ : TLCat.HδB T A) (hδ0 : T.δ ≠ 0) (n : ℕ)
    (hΔ : ∀ k ≤ 3 * n, JW.Δ T.δ k ≠ 0) (w : List ℤ) :
    let e₁ := coloredBlockCrossEquiv T A hA hδ hδ0 n hΔ 1 (by decide)
    let e₂ := coloredBlockCrossEquiv T A hA hδ hδ0 n hΔ 2 (by decide)
    BoundaryExpr.physicalWordEquiv (boundaryStoredCross (e₁.conjAlgEquiv K)
      (e₂.conjAlgEquiv K)) w = (coloredStoredWord T A hA hδ hδ0 n hΔ w).conjAlgEquiv K := by
  dsimp only
  induction w with
  | nil =>
    ext Z t
    rfl
  | cons l w ih =>
    rw [BoundaryExpr.physicalWordEquiv, coloredStoredWord, ih]
    have hl : boundaryStoredCross
        ((coloredBlockCrossEquiv T A hA hδ hδ0 n hΔ 1 (by decide)).conjAlgEquiv K)
        ((coloredBlockCrossEquiv T A hA hδ hδ0 n hΔ 2 (by decide)).conjAlgEquiv K) l =
        (coloredStoredLetter T A hA hδ hδ0 n hΔ l).conjAlgEquiv K := by
      unfold boundaryStoredCross coloredStoredLetter
      split_ifs <;> rfl
    rw [hl, actual_conjAlgEquiv_trans]

/-- The first root of the quoted 38-node DAG is the actual forward cup-loop
conjugation, at every color, with explicit coefficient guards. -/
theorem corrected811DAG_actual_first_root [DecidableEq K] (T : TLCat.{u} K)
    (D : TLCat.Dagger T) (A : K) (hA : A ≠ 0) [Ore.QGeneric (A ^ 2)]
    (h4 : A ^ (2 : ℤ) - A ^ (-2 : ℤ) ≠ 0) (hδ : TLCat.HδB T A)
    (hδ0 : T.δ ≠ 0) {L : ℕ} (hg : QSeries.Generic (A ^ 2) L)
    (n : ℕ) (hL : 18 * n + 8 ≤ L)
    (hΔ : ∀ k ≤ 3 * n + 1, JW.Δ T.δ k ≠ 0)
    (hq : ∀ k, 1 ≤ k → k ≤ 2 * n + 2 → Engine.qint A k ≠ 0) :
    let e₁ := coloredBlockCrossEquiv T A hA hδ hδ0 n (fun k hk => hΔ k (by omega)) 1 (by decide)
    let X := coloredFirstPairLoop T D A hA h4 hδ hδ0 n hΔ hq
    let Y := coloredLastPairLoop T D A hA h4 hδ hδ0 n hΔ hq
    BoundaryExpr.eval ![X,Y,(e₁.conjAlgEquiv K) Y]
      (corrected811DAG (A ^ 2) (-Engine.casimir A n) 0) =
      ((coloredStoredWord T A hA hδ hδ0 n (fun k hk => hΔ k (by omega))
        K811BoundaryWord.word).conjAlgEquiv K) X := by
  dsimp only
  rw [corrected811DAG_eq_physicalWordImage]
  have h := boundaryStoredWord_bound
    ((coloredBlockCrossEquiv T A hA hδ hδ0 n (fun k hk => hΔ k (by omega)) 1 (by decide)).conjAlgEquiv K)
    ((coloredBlockCrossEquiv T A hA hδ hδ0 n (fun k hk => hΔ k (by omega)) 2 (by decide)).conjAlgEquiv K)
    (coloredFirstPairLoop T D A hA h4 hδ hδ0 n hΔ hq)
    (coloredLastPairLoop T D A hA h4 hδ hδ0 n hΔ hq) (A ^ 2) (-Engine.casimir A n)
    (actual_boundary_dag_local_maps T D A hA h4 hδ hδ0 hg n hL hΔ hq) 0
  simpa only [coloredStoredWord_conjAlgEquiv, Matrix.cons_val_zero] using h

theorem corrected811DAG_actual_cupLoop [DecidableEq K] (T : TLCat.{u} K)
    (D : TLCat.Dagger T) (A : K) (hA : A ≠ 0) [Ore.QGeneric (A ^ 2)]
    (h4 : A ^ (2 : ℤ) - A ^ (-2 : ℤ) ≠ 0) (hδ : TLCat.HδB T A)
    (hδ0 : T.δ ≠ 0) {L : ℕ} (hg : QSeries.Generic (A ^ 2) L)
    (n : ℕ) (hL : 18 * n + 8 ≤ L)
    (hΔ : ∀ k ≤ 3 * n + 1, JW.Δ T.δ k ≠ 0)
    (hq : ∀ k, 1 ≤ k → k ≤ 2 * n + 2 → Engine.qint A k ≠ 0)
    (t : T.Vsand n n n) :
    let e₁ := coloredBlockCrossEquiv T A hA hδ hδ0 n (fun k hk => hΔ k (by omega)) 1 (by decide)
    let X := coloredFirstPairLoop T D A hA h4 hδ hδ0 n hΔ hq
    let Y := coloredLastPairLoop T D A hA h4 hδ hδ0 n hΔ hq
    (BoundaryExpr.eval ![X,Y,(e₁.conjAlgEquiv K) Y]
      (corrected811DAG (A ^ 2) (-Engine.casimir A n) 0) t : T.Hom n (n + n + n)) =
      T.comp (K811AttachingVacuum.lowerCupLoop T A n) t.val := by
  dsimp only
  rw [corrected811DAG_actual_first_root T D A hA h4 hδ hδ0 hg n hL hΔ hq]
  exact colored811CupLoop_conj_apply T D A hA h4 hδ hδ0 n hΔ hq t

#print axioms corrected811DAG_actual_cupLoop

theorem actual811_lowerVacuum_mem (T : TLCat.{u} K) (A : K) (hA : A ≠ 0)
    (hδ : TLCat.HδB T A) (hδ0 : T.δ ≠ 0) (n : ℕ)
    (hΔ : ∀ k ≤ 3 * n, JW.Δ T.δ k ≠ 0) :
    K811AttachingVacuum.lowerVacuum T A n ∈ T.Vsand n n n := by
  let t0 : T.Vsand n n n := ⟨T.vY n n n 0,
    T.vY_mem n n n 0 (fun k hk => hΔ k (by omega))
      (fun k hk => hΔ k (by omega)) (by omega)⟩
  let e := coloredStoredWord T A hA hδ hδ0 n hΔ K811BoundaryWord.word
  have hl : ∀ l ∈ K811BoundaryWord.word, l = 2 ∨ l = -1 := by
    intro l hl
    simp [K811BoundaryWord.word] at hl
    omega
  have he : (e t0 : T.Hom n (n + n + n)) = K811AttachingVacuum.lowerVacuum T A n :=
    coloredStoredWord_apply T A hA hδ hδ0 n hΔ _ hl t0
  rw [← he]
  exact (e t0).property

/-- A genuine all-color certificate relation on the actual knot-specific
vacuum. The vacuum identity is used only on this vector, not as an algebra
quotient. Peripheral/color-shift and closed-readout bindings remain separate. -/
theorem corrected811DAG_actual_vacuum [DecidableEq K] (T : TLCat.{u} K)
    (D : TLCat.Dagger T) (A : K) (hA : A ≠ 0) [Ore.QGeneric (A ^ 2)]
    (h4 : A ^ (2 : ℤ) - A ^ (-2 : ℤ) ≠ 0) (hδ : TLCat.HδB T A)
    (hδ0 : T.δ ≠ 0) {L : ℕ} (hg : QSeries.Generic (A ^ 2) L)
    (n : ℕ) (hL : 18 * n + 8 ≤ L)
    (hΔ : ∀ k ≤ 3 * n + 1, JW.Δ T.δ k ≠ 0)
    (hq : ∀ k, 1 ≤ k → k ≤ 2 * n + 2 → Engine.qint A k ≠ 0) :
    let e₁ := coloredBlockCrossEquiv T A hA hδ hδ0 n (fun k hk => hΔ k (by omega)) 1 (by decide)
    let X := coloredFirstPairLoop T D A hA h4 hδ hδ0 n hΔ hq
    let Y := coloredLastPairLoop T D A hA h4 hδ hδ0 n hΔ hq
    let vacuum : T.Vsand n n n := ⟨K811AttachingVacuum.lowerVacuum T A n,
      actual811_lowerVacuum_mem T A hA hδ hδ0 n (fun k hk => hΔ k (by omega))⟩
    (BoundaryExpr.eval ![X,Y,(e₁.conjAlgEquiv K) Y]
      (corrected811DAG (A ^ 2) (-Engine.casimir A n) 0) vacuum : T.Hom n (n + n + n)) =
      T.δ • K811AttachingVacuum.lowerVacuum T A n := by
  dsimp only
  rw [corrected811DAG_actual_cupLoop T D A hA h4 hδ hδ0 hg n hL hΔ hq]
  exact K811AttachingVacuum.lowerCupLoop_vacuum T D A hA h4 hδ hδ0 n
    (fun k hk => hΔ k (by omega)) (fun k hk hb => hq k hk (by omega))

#print axioms corrected811DAG_actual_vacuum
end JonesRec.Skein

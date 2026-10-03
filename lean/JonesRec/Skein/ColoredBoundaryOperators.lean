import JonesRec.Skein.ColoredBoundaryAction
import JonesRec.Skein.ColoredLoopHalfTwist
import JonesRec.Skein.PhysicalInverseLoopConjugacy
import JonesRec.Skein.PairLoopBraidNaturality

/-! Actual pair loops as endomorphisms of the preserved colored boundary
space. No quotient by a vacuum relation is taken. The loop preservation
proofs use the independently proved geometric eigenvalues and tree spans. -/
namespace JonesRec.Skein
open JonesRec.TLC
universe u
variable {K : Type*} [Field K]

theorem firstPairLoop_mem_Vsand (T : TLCat.{u} K) (D : TLCat.Dagger T)
    (A : K) (hA : A ≠ 0) (h4 : A ^ (2 : ℤ) - A ^ (-2 : ℤ) ≠ 0)
    (hδ : TLCat.HδB T A) (hδ0 : T.δ ≠ 0) (n : ℕ)
    (hΔ : ∀ k ≤ 3 * n + 1, JW.Δ T.δ k ≠ 0)
    (hq : ∀ k, 1 ≤ k → k ≤ 2 * n + 2 → Engine.qint A k ≠ 0)
    {w : T.Hom n (n + n + n)} (hw : w ∈ T.Vsand n n n) :
    T.comp (firstPairLoop T A n) w ∈ T.Vsand n n n := by
  obtain ⟨u, hu, rfl⟩ := hw
  obtain ⟨c, hc⟩ := T.spanY_core hδ0 n n n (fun k hk => hΔ k (by omega)) hu
  change (T.compL (firstPairLoop T A n)) (T.sw n n n u) ∈ _
  rw [hc, map_sum]
  apply Submodule.sum_mem
  intro y hy
  have hyb : y ≤ 2 * n := by have h := Finset.mem_range.mp hy; omega
  rw [map_smul]
  apply Submodule.smul_mem
  change T.comp (firstPairLoop T A n) (T.vY n n n y) ∈ _
  rw [firstPairLoop_vY T D A hA h4 hδ hδ0 n n y
    (fun k hk => hΔ k (by omega)) (fun k hk hb => hq k hk (by omega))]
  apply Submodule.smul_mem
  exact T.vY_mem n n n y (fun k hk => hΔ k (by omega))
    (fun k hk => hΔ k (by omega)) (by omega)

theorem lastPairLoop_mem_Vsand (T : TLCat.{u} K) (D : TLCat.Dagger T)
    (A : K) (hA : A ≠ 0) (h4 : A ^ (2 : ℤ) - A ^ (-2 : ℤ) ≠ 0)
    (hδ : TLCat.HδB T A) (hδ0 : T.δ ≠ 0) (n : ℕ)
    (hΔ : ∀ k ≤ 3 * n + 1, JW.Δ T.δ k ≠ 0)
    (hq : ∀ k, 1 ≤ k → k ≤ 2 * n + 2 → Engine.qint A k ≠ 0)
    {w : T.Hom n (n + n + n)} (hw : w ∈ T.Vsand n n n) :
    T.comp (lastPairLoop T hδ0 A n) w ∈ T.Vsand n n n := by
  obtain ⟨u, hu, rfl⟩ := hw
  obtain ⟨c, hc⟩ := T.spanE_core hδ0 n n n (fun k hk => hΔ k (by omega)) hu
  change (T.compL (lastPairLoop T hδ0 A n)) (T.sw n n n u) ∈ _
  rw [hc, map_sum]
  apply Submodule.sum_mem
  intro y hy
  have hyb : y ≤ 2 * n := by have h := Finset.mem_range.mp hy; omega
  rw [map_smul]
  apply Submodule.smul_mem
  change T.comp (lastPairLoop T hδ0 A n) (T.vE hδ0 n n n y) ∈ _
  rw [lastPairLoop_vE T D hδ0 A hA h4 hδ n n y
    (fun k hk => hΔ k (by omega)) (fun k hk hb => hq k hk (by omega))]
  apply Submodule.smul_mem
  exact T.vE_mem hδ0 n n n y (fun k hk => hΔ k (by omega))
    (fun k hk => hΔ k (by omega)) (by omega)

noncomputable def coloredFirstPairLoop (T : TLCat.{u} K) (D : TLCat.Dagger T)
    (A : K) (hA : A ≠ 0) (h4 : A ^ (2 : ℤ) - A ^ (-2 : ℤ) ≠ 0)
    (hδ : TLCat.HδB T A) (hδ0 : T.δ ≠ 0) (n : ℕ)
    (hΔ : ∀ k ≤ 3 * n + 1, JW.Δ T.δ k ≠ 0)
    (hq : ∀ k, 1 ≤ k → k ≤ 2 * n + 2 → Engine.qint A k ≠ 0) :
    Module.End K (T.Vsand n n n) :=
  (T.compL (firstPairLoop T A n)).restrict
    (fun _ hw => firstPairLoop_mem_Vsand T D A hA h4 hδ hδ0 n hΔ hq hw)

noncomputable def coloredLastPairLoop (T : TLCat.{u} K) (D : TLCat.Dagger T)
    (A : K) (hA : A ≠ 0) (h4 : A ^ (2 : ℤ) - A ^ (-2 : ℤ) ≠ 0)
    (hδ : TLCat.HδB T A) (hδ0 : T.δ ≠ 0) (n : ℕ)
    (hΔ : ∀ k ≤ 3 * n + 1, JW.Δ T.δ k ≠ 0)
    (hq : ∀ k, 1 ≤ k → k ≤ 2 * n + 2 → Engine.qint A k ≠ 0) :
    Module.End K (T.Vsand n n n) :=
  (T.compL (lastPairLoop T hδ0 A n)).restrict
    (fun _ hw => lastPairLoop_mem_Vsand T D A hA h4 hδ hδ0 n hΔ hq hw)

#print axioms coloredFirstPairLoop
#print axioms coloredLastPairLoop

/-- Both sides are genuine algebra conjugations of actual restricted loop
operators. This is the positive second-generator seed for the word DAG. -/
theorem colored_pairLoop_conjugacy (T : TLCat.{u} K) (D : TLCat.Dagger T)
    (A : K) (hA : A ≠ 0) [Ore.QGeneric (A ^ 2)]
    (h4 : A ^ (2 : ℤ) - A ^ (-2 : ℤ) ≠ 0)
    (hδ : TLCat.HδB T A) (hδ0 : T.δ ≠ 0) (n : ℕ)
    (hΔ : ∀ k ≤ 3 * n + 1, JW.Δ T.δ k ≠ 0)
    (hq : ∀ k, 1 ≤ k → k ≤ 2 * n + 2 → Engine.qint A k ≠ 0) :
    let e₁ := coloredBlockCrossEquiv T A hA hδ hδ0 n (fun k hk => hΔ k (by omega)) 1 (by decide)
    let e₂ := coloredBlockCrossEquiv T A hA hδ hδ0 n (fun k hk => hΔ k (by omega)) 2 (by decide)
    let X := coloredFirstPairLoop T D A hA h4 hδ hδ0 n hΔ hq
    let Y := coloredLastPairLoop T D A hA h4 hδ hδ0 n hΔ hq
    (e₁.conjAlgEquiv K) Y = (e₂.symm.conjAlgEquiv K) X := by
  dsimp only
  ext w
  change T.comp (T.cross A n 1)
      (T.comp (lastPairLoop T hδ0 A n) (T.comp (T.cross A n (-1)) w.val)) =
    T.comp (T.cross A n (-2))
      (T.comp (firstPairLoop T A n) (T.comp (T.cross A n 2) w.val))
  exact physical_pairLoop_conjugacy T D A hA h4 hδ hδ0 n hΔ hq w w.property

theorem colored_inverse_pairLoop_conjugacy (T : TLCat.{u} K) (D : TLCat.Dagger T)
    (A : K) (hA : A ≠ 0) [Ore.QGeneric (A ^ 2)]
    (h4 : A ^ (2 : ℤ) - A ^ (-2 : ℤ) ≠ 0)
    (hδ : TLCat.HδB T A) (hδ0 : T.δ ≠ 0) (n : ℕ)
    (hΔ : ∀ k ≤ 3 * n + 1, JW.Δ T.δ k ≠ 0)
    (hq : ∀ k, 1 ≤ k → k ≤ 2 * n + 2 → Engine.qint A k ≠ 0) :
    let e₁ := coloredBlockCrossEquiv T A hA hδ hδ0 n (fun k hk => hΔ k (by omega)) 1 (by decide)
    let e₂ := coloredBlockCrossEquiv T A hA hδ hδ0 n (fun k hk => hΔ k (by omega)) 2 (by decide)
    let X := coloredFirstPairLoop T D A hA h4 hδ hδ0 n hΔ hq
    let Y := coloredLastPairLoop T D A hA h4 hδ hδ0 n hΔ hq
    (e₁.symm.conjAlgEquiv K) Y = (e₂.conjAlgEquiv K) X := by
  dsimp only
  ext w
  change T.comp (T.cross A n (-1))
      (T.comp (lastPairLoop T hδ0 A n) (T.comp (T.cross A n 1) w.val)) =
    T.comp (T.cross A n 2)
      (T.comp (firstPairLoop T A n) (T.comp (T.cross A n (-2)) w.val))
  exact physical_inverse_pairLoop_conjugacy T D A hA h4 hδ hδ0 n hΔ hq w w.property

#print axioms colored_pairLoop_conjugacy
#print axioms colored_inverse_pairLoop_conjugacy

/-- The actual first local DAG polynomial, as an identity in the endomorphism
algebra of the actual colored boundary space. -/
theorem colored_pairLoop_halfTwist [DecidableEq K] (T : TLCat.{u} K) (D : TLCat.Dagger T)
    (A : K) (hA : A ≠ 0) (h4 : A ^ (2 : ℤ) - A ^ (-2 : ℤ) ≠ 0)
    (hδ : TLCat.HδB T A) (hδ0 : T.δ ≠ 0) {L : ℕ}
    (hg : QSeries.Generic (A ^ 2) L) (n : ℕ) (hL : 18 * n + 8 ≤ L)
    (hΔ : ∀ k ≤ 3 * n + 1, JW.Δ T.δ k ≠ 0)
    (hq : ∀ k, 1 ≤ k → k ≤ 2 * n + 2 → Engine.qint A k ≠ 0) :
    let e₁ := coloredBlockCrossEquiv T A hA hδ hδ0 n (fun k hk => hΔ k (by omega)) 1 (by decide)
    let X := coloredFirstPairLoop T D A hA h4 hδ hδ0 n hΔ hq
    let Y := coloredLastPairLoop T D A hA h4 hδ hδ0 n hΔ hq
    (e₁.conjAlgEquiv K) ((e₁.conjAlgEquiv K) Y) =
      (A ^ 2)⁻¹ • (X * (e₁.conjAlgEquiv K) Y) - ((A ^ 2)⁻¹ ^ 2) • Y -
        (2 * (A ^ 2)⁻¹ * (-Engine.casimir A n) ^ 2) •
          (1 : Module.End K (T.Vsand n n n)) := by
  dsimp only
  ext w
  change T.comp (T.cross A n 1)
      (T.comp (T.cross A n 1) (T.comp (lastPairLoop T hδ0 A n)
        (T.comp (T.cross A n (-1)) (T.comp (T.cross A n (-1)) w.val)))) =
    (A ^ 2)⁻¹ • T.comp (firstPairLoop T A n)
      (T.comp (T.cross A n 1) (T.comp (lastPairLoop T hδ0 A n)
        (T.comp (T.cross A n (-1)) w.val))) -
      ((A ^ 2)⁻¹ ^ 2) • T.comp (lastPairLoop T hδ0 A n) w.val -
      (2 * (A ^ 2)⁻¹ * (-Engine.casimir A n) ^ 2) • (w : T.Hom n (n + n + n))
  exact actual_pairLoop_halfTwist_Vsand T D A hA h4 hδ hδ0 hg n hL hΔ hq w w.property

#print axioms colored_pairLoop_halfTwist

theorem conjugation_fixed_of_pointwise_commutes {M : Type*} [AddCommGroup M]
    [Module K M] (e : M ≃ₗ[K] M) (X : Module.End K M)
    (h : ∀ w, e (X w) = X (e w)) : (e.conjAlgEquiv K) X = X := by
  ext w
  change e (X (e.symm w)) = X w
  rw [h, e.apply_symm_apply]

/-- The two fixed generators are actual loop naturality, rather than an
assumed sphere-algebra relation. Both act on the preserved colored space. -/
theorem colored_pairLoop_fixed (T : TLCat.{u} K) (D : TLCat.Dagger T)
    (A : K) (hA : A ≠ 0) (h4 : A ^ (2 : ℤ) - A ^ (-2 : ℤ) ≠ 0)
    (hδ : TLCat.HδB T A) (hδ0 : T.δ ≠ 0) (n : ℕ)
    (hΔ : ∀ k ≤ 3 * n + 1, JW.Δ T.δ k ≠ 0)
    (hq : ∀ k, 1 ≤ k → k ≤ 2 * n + 2 → Engine.qint A k ≠ 0) :
    let e₁ := coloredBlockCrossEquiv T A hA hδ hδ0 n (fun k hk => hΔ k (by omega)) 1 (by decide)
    let e₂ := coloredBlockCrossEquiv T A hA hδ hδ0 n (fun k hk => hΔ k (by omega)) 2 (by decide)
    let X := coloredFirstPairLoop T D A hA h4 hδ hδ0 n hΔ hq
    let Y := coloredLastPairLoop T D A hA h4 hδ hδ0 n hΔ hq
    (e₁.conjAlgEquiv K) X = X ∧ (e₂.conjAlgEquiv K) Y = Y := by
  dsimp only
  constructor
  · apply conjugation_fixed_of_pointwise_commutes
    intro w
    apply Subtype.ext
    change T.comp (T.cross A n 1) (T.comp (firstPairLoop T A n) w.val) =
      T.comp (firstPairLoop T A n) (T.comp (T.cross A n 1) w.val)
    simp only [← T.comp_assoc]
    rw [firstPairLoop_commutes_positiveCross T D A hA hδ n]
  · apply conjugation_fixed_of_pointwise_commutes
    intro w
    apply Subtype.ext
    change T.comp (T.cross A n 2) (T.comp (lastPairLoop T hδ0 A n) w.val) =
      T.comp (lastPairLoop T hδ0 A n) (T.comp (T.cross A n 2) w.val)
    simp only [← T.comp_assoc]
    rw [lastPairLoop_commutes_positiveCross T D A hA hδ hδ0 n]

#print axioms colored_pairLoop_fixed
end JonesRec.Skein

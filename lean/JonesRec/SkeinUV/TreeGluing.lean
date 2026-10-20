import JonesRec.TL.FusionTreeFamily
import JonesRec.SkeinUV.Gluing

/-! Close two actual fusion-tree expansions in their common rooted family.
The diagonal Gram identity is derived from the TL tree induction; the caller
does not provide an assumed diagonal pairing or a finished-tree norm.
-/
namespace JonesRec.SkeinUV
open JonesRec.TLC
universe u
variable {K I : Type*} [Field K] [Fintype I] [DecidableEq I]

noncomputable def treeBasis (s : FusionShape) (z : ℕ) (labels : I → s.Rooted z)
    (T : TLCat.{u} K) (hδ : T.δ ≠ 0) (i : I) : T.Hom z s.width :=
  s.evalRooted z (labels i) T hδ

noncomputable def closedTreeNorm (s : FusionShape) (z : ℕ) (labels : I → s.Rooted z)
    (T : TLCat.{u} K) (hδ : T.δ ≠ 0) (i : I) : K :=
  s.norm (labels i).val T hδ * JonesRec.JW.Δ T.δ z

theorem tree_pairing_diagonal (s : FusionShape) (z : ℕ) (labels : I → s.Rooted z)
    (hinj : Function.Injective labels) (T : TLCat.{u} K) (D : T.Dagger) (hδ : T.δ ≠ 0)
    (ha : ∀ i, s.Admissible (labels i).val)
    (hΔ : ∀ k ≤ s.width, JonesRec.JW.Δ T.δ k ≠ 0) (i j : I) :
    T.pairH D z s.width (treeBasis s z labels T hδ i) (treeBasis s z labels T hδ j) =
      if i=j then closedTreeNorm s z labels T hδ i else 0 := by
  unfold treeBasis closedTreeNorm
  rw [s.rooted_pairing z (labels i) (labels j) T D hδ (ha i) (ha j) hΔ]
  by_cases h : i=j
  · subst j; simp
  · have hne : labels i ≠ labels j := fun heq => h (hinj heq)
    simp [h, hne]

/-- The actual two-half joining formula, including the recursively derived
whole-tree norm, for arbitrary finite sets of distinct admissible labellings. -/
theorem tree_gluing_correct (s : FusionShape) (z : ℕ) (labels : I → s.Rooted z)
    (hinj : Function.Injective labels) (T : TLCat.{u} K) (D : T.Dagger) (hδ : T.δ ≠ 0)
    (ha : ∀ i, s.Admissible (labels i).val)
    (hΔ : ∀ k ≤ s.width, JonesRec.JW.Δ T.δ k ≠ 0) (left right : I → K) :
    T.pairH D z s.width (Gluing.combination (treeBasis s z labels T hδ) left)
      (Gluing.combination (treeBasis s z labels T hδ) right) =
      ∑ i, left i * right i * closedTreeNorm s z labels T hδ i := by
  exact Gluing.diagonal_pairing (treeBasis s z labels T hδ) (T.pairH D z s.width)
    (closedTreeNorm s z labels T hδ) left right
    (tree_pairing_diagonal s z labels hinj T D hδ ha hΔ)

/-- Expand the computed norm into its explicit product of vertex factors. -/
theorem closedTreeNorm_product (s : FusionShape) (z : ℕ) (labels : I → s.Rooted z)
    (T : TLCat.{u} K) (hδ : T.δ ≠ 0) (i : I) :
    closedTreeNorm s z labels T hδ i =
      (s.vertexFactors (labels i).val T hδ).prod * JonesRec.JW.Δ T.δ z := by
  rw [closedTreeNorm, FusionShape.norm_eq_vertex_product]

/-- End-to-end TL soundness of two certified finite fusion sequences followed
by gluing. All local changes in the derivations are the derived general-colour
recoupling move, and the completed-tree norm is computed by tree induction. -/
theorem fusion_and_gluing (s : FusionShape) (z : ℕ) (labels : I → s.Rooted z)
    (hinj : Function.Injective labels) (T : TLCat.{u} K) (D : T.Dagger) (hδ : T.δ ≠ 0)
    (ha : ∀ i, s.Admissible (labels i).val)
    (hΔ : ∀ k ≤ s.width, JonesRec.JW.Δ T.δ k ≠ 0)
    (initialLeft initialRight : T.Hom z s.width) (left right : I → K)
    (leftSteps : FusionDerivation T initialLeft (Gluing.combination (treeBasis s z labels T hδ) left))
    (rightSteps : FusionDerivation T initialRight (Gluing.combination (treeBasis s z labels T hδ) right)) :
    T.pairH D z s.width initialLeft initialRight =
      ∑ i, left i * right i *
        ((s.vertexFactors (labels i).val T hδ).prod * JonesRec.JW.Δ T.δ z) := by
  rw [leftSteps.sound, rightSteps.sound, tree_gluing_correct s z labels hinj T D hδ ha hΔ]
  apply Finset.sum_congr rfl
  intro i _
  rw [closedTreeNorm_product]

/-- Pairing a tree expansion with one basis tree extracts that coefficient
multiplied by its computed norm. -/
theorem tree_pairing_coefficient (s : FusionShape) (z : ℕ) (labels : I → s.Rooted z)
    (hinj : Function.Injective labels) (T : TLCat.{u} K) (D : T.Dagger) (hδ : T.δ ≠ 0)
    (ha : ∀ i, s.Admissible (labels i).val)
    (hΔ : ∀ k ≤ s.width, JonesRec.JW.Δ T.δ k ≠ 0) (coeff : I → K) (j : I) :
    T.pairH D z s.width (Gluing.combination (treeBasis s z labels T hδ) coeff)
      (treeBasis s z labels T hδ j) = coeff j * closedTreeNorm s z labels T hδ j := by
  simp [Gluing.combination, map_sum, map_smul, smul_eq_mul,
    tree_pairing_diagonal s z labels hinj T D hδ ha hΔ]

/-- Nonzero computed norms make the tree coordinates unique. -/
theorem tree_expansion_unique (s : FusionShape) (z : ℕ) (labels : I → s.Rooted z)
    (hinj : Function.Injective labels) (T : TLCat.{u} K) (D : T.Dagger) (hδ : T.δ ≠ 0)
    (ha : ∀ i, s.Admissible (labels i).val)
    (hΔ : ∀ k ≤ s.width, JonesRec.JW.Δ T.δ k ≠ 0)
    (hn : ∀ i, closedTreeNorm s z labels T hδ i ≠ 0) (left right : I → K)
    (heq : Gluing.combination (treeBasis s z labels T hδ) left =
      Gluing.combination (treeBasis s z labels T hδ) right) : left=right := by
  funext j
  have h := congrArg (fun value => T.pairH D z s.width value (treeBasis s z labels T hδ j)) heq
  rw [tree_pairing_coefficient s z labels hinj T D hδ ha hΔ,
    tree_pairing_coefficient s z labels hinj T D hδ ha hΔ] at h
  exact mul_right_cancel₀ (hn j) h

end JonesRec.SkeinUV
#print axioms JonesRec.SkeinUV.tree_pairing_diagonal
#print axioms JonesRec.SkeinUV.tree_gluing_correct
#print axioms JonesRec.SkeinUV.closedTreeNorm_product

#print axioms JonesRec.SkeinUV.fusion_and_gluing

#print axioms JonesRec.SkeinUV.tree_expansion_unique

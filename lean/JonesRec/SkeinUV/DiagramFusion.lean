import JonesRec.SkeinUV.ProductionFusion

/-! Whole-diagram fusion from native prefix morphisms and exterior tangles.
Only the pieces outside the marked block are inputs; all local contexts and
all block vertices are generated. Grouping and collisions preserve the same
linear combination of native TL morphisms. -/
namespace JonesRec.SkeinUV.FusionSequence
open FuseLocal JonesRec.TLC
noncomputable section
universe u
variable {K M : Type*} [Field K] [AddCommGroup M] [Module K M]
variable (T : TLCat.{u} K) (hδ : T.δ ≠ 0)

/-- Native pieces of the diagram outside a marked block. The prefix is
expanded once; exterior can be the actual remaining TL spine and closure. -/
structure DiagramGroup (fallback : ℕ) (block : List ℕ) (outside : Key ℕ) where
  prefixWidth : ℕ
  prefixMorphism : T.Hom (outside.1.getLastD fallback) prefixWidth
  exterior : T.Hom (outside.2.headD fallback)
    (Spine.widthAfter (prefixWidth+block.headD fallback) block.tail) →ₗ[K] M

namespace DiagramGroup
variable {T}

def expandedPrefix {fallback : ℕ} {block : List ℕ} {outside : Key ℕ}
    (g : DiagramGroup (M := M) T fallback block outside) :
    T.Hom (outside.1.getLastD fallback+block.headD fallback)
      (g.prefixWidth+block.headD fallback) := T.wrn (block.headD fallback) g.prefixMorphism

def before {fallback : ℕ} {block : List ℕ} {outside : Key ℕ}
    (g : DiagramGroup (M := M) T fallback block outside) (inner : List ℕ) : M :=
  g.exterior (sourceBasis T g.expandedPrefix block.tail (outside.2.headD fallback) inner)

def after {fallback : ℕ} {block : List ℕ} {outside : Key ℕ}
    (g : DiagramGroup (M := M) T fallback block outside) (inner : List ℕ) : M :=
  g.exterior (targetBasis T hδ g.expandedPrefix block.tail (outside.2.headD fallback) inner)

/-- These are purely local length and triangle conditions on the input tuple.
They contain no presumed equality between input and output tangles. -/
def Supported {fallback : ℕ} {block : List ℕ} {outside : Key ℕ}
    (g : DiagramGroup (M := M) T fallback block outside) (inner : List ℕ) : Prop :=
  ∃ hlen : inner.length=block.tail.length,
    TLCat.Adm (outside.1.getLastD fallback) (block.headD fallback)
      (inner.headD (outside.2.headD fallback)) ∧
    (Spine.fromChannels block.tail inner hlen (outside.2.headD fallback)
      (g.prefixWidth+block.headD fallback)).Valid

end DiagramGroup

/-- Build the exterior from the actual untouched suffix spine, and the prefix
from its native binary fusion tree. The root check is data compatibility. -/
def DiagramGroup.ofTrees {fallback : ℕ} {block : List ℕ} {outside : Key ℕ}
    (prefixTree : BinaryFusionTree)
    (hroot : prefixTree.colour = outside.1.getLastD fallback)
    {r W : ℕ}
    (suffix : Spine (outside.2.headD fallback)
      (Spine.widthAfter (prefixTree.width+block.headD fallback) block.tail) r W) :
    DiagramGroup (M := T.Hom r W) T fallback block outside where
  prefixWidth := prefixTree.width
  prefixMorphism := T.comp (prefixTree.eval T hδ) (T.eqH hroot.symm)
  exterior := suffix.context T

/-- The serial vertices used by the parser are the native binary-tree
vertices, including their leaf projectors. -/
theorem eval_append_leaf (tree : BinaryFusionTree) (c z : ℕ)
    (hΔ : ∀ k, JW.Δ T.δ k ≠ 0) :
    (BinaryFusionTree.join z tree (.leaf c)).eval T hδ =
      Spine.appendVertex T c z (tree.eval T hδ) := by
  change T.comp (T.wrn c (tree.eval T hδ))
    (T.comp ((T.shiftL tree.colour hδ).f c c) (T.Vg tree.colour c z)) = _
  rw [T.shiftL_f tree.colour hδ c c le_rfl, T.fsh_Vg tree.colour c z (fun k _ => hΔ k)]
  rfl

private theorem denote_comp {S : Type*} {N : Type*} [AddCommGroup N] [Module K N]
    (L : N →ₗ[K] M) (basis : S → N) (f : S →₀ K) :
    Frontier.denote (fun s => L (basis s)) f = L (Frontier.denote basis f) := by
  change (Frontier.denote (fun s => L (basis s))) f = (L.comp (Frontier.denote basis)) f
  congr 1
  apply Finsupp.lhom_ext
  intro s c
  simp [Frontier.denote]

private theorem denote_embed (basis : Packed ℕ → M) (outside : Key ℕ) (f : List ℕ →₀ K) :
    Frontier.denote basis (embed outside f) = Frontier.denote (fun inner => basis (outside,inner)) f := by
  change ((Frontier.denote basis).comp (embed outside)) f = _
  congr 1
  apply Finsupp.lhom_ext
  intro inner c
  simp [Frontier.denote, embed]

theorem diagram_group_sound (D : T.Dagger) (A : K) (hA : A ≠ 0)
    (h4 : A^(2:ℤ)-A^(-2:ℤ) ≠ 0) (hδA : T.δ = -(A^(2:ℤ)+A^(-2:ℤ)))
    (hΔ : ∀ k, JW.Δ T.δ k ≠ 0)
    (coefficient : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → K)
    (hc : Coefficients T hδ coefficient)
    (fallback : ℕ) (block : List ℕ) (outside : Key ℕ) (hb : block ≠ [])
    (g : DiagramGroup (M := M) T fallback block outside) (f : List ℕ →₀ K)
    (hs : ∀ inner ∈ f.support, g.Supported inner) :
    Frontier.denote (g.after hδ) (groupMap fallback block outside integerCandidates coefficient f) =
      Frontier.denote g.before f := by
  have hlen : ∀ inner ∈ f.support, inner.length=block.tail.length := fun s h => (hs s h).choose
  have hadm := fun inner hi => (hs inner hi).choose_spec.1
  have hspine : ∀ inner, ∀ hi : inner ∈ f.support,
      (Spine.fromChannels block.tail inner (hlen inner hi) (outside.2.headD fallback)
        (g.prefixWidth+block.headD fallback)).Valid := fun inner hi => (hs inner hi).choose_spec.2
  have hv := group_sound T hδ D A hA h4 hδA hΔ coefficient hc g.expandedPrefix
    block.tail (outside.2.headD fallback) fallback outside rfl rfl f hlen hadm hspine
  have hblock : block.headD fallback :: block.tail = block := by cases block <;> simp_all
  rw [hblock] at hv
  change Frontier.denote (fun inner => g.exterior (targetBasis T hδ g.expandedPrefix block.tail
    (outside.2.headD fallback) inner)) _ =
    Frontier.denote (fun inner => g.exterior (sourceBasis T g.expandedPrefix block.tail
    (outside.2.headD fallback) inner)) f
  rw [denote_comp, denote_comp, hv]

def beforePacked (fallback : ℕ) (block : List ℕ)
    (g : ∀ outside, DiagramGroup (M := M) T fallback block outside) (s : Packed ℕ) : M :=
  (g s.1).before s.2

def afterPacked (fallback : ℕ) (block : List ℕ)
    (g : ∀ outside, DiagramGroup (M := M) T fallback block outside) (s : Packed ℕ) : M :=
  (g s.1).after hδ s.2

/-- The complete grouped production loop preserves the native diagram,
including arbitrary sparse source weights and cross-source collisions. -/
theorem grouped_diagram_sound (D : T.Dagger) (A : K) (hA : A ≠ 0)
    (h4 : A^(2:ℤ)-A^(-2:ℤ) ≠ 0) (hδA : T.δ = -(A^(2:ℤ)+A^(-2:ℤ)))
    (hΔ : ∀ k, JW.Δ T.δ k ≠ 0)
    (coefficient : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → K)
    (hc : Coefficients T hδ coefficient)
    (fallback : ℕ) (block : List ℕ) (hb : block ≠ [])
    (g : ∀ outside, DiagramGroup (M := M) T fallback block outside) (f : Packed ℕ →₀ K)
    (hs : ∀ s ∈ f.support, (g s.1).Supported s.2) :
    Frontier.denote (afterPacked T hδ fallback block g)
      (grouped (fun outside => groupMap fallback block outside integerCandidates coefficient) f) =
      Frontier.denote (beforePacked T fallback block g) f := by
  classical
  rw [grouped_eq_direct]
  let L := (Frontier.denote (afterPacked T hδ fallback block g)).comp
    (direct (fun outside => groupMap fallback block outside integerCandidates coefficient))
  have he := linear_expansion L f
  change L f = _
  rw [he]
  unfold Frontier.denote
  rw [Finsupp.linearCombination_apply]
  apply Finset.sum_congr rfl
  intro s hmem
  have hsingle : ∀ inner ∈ (Finsupp.single s.2 (1:K)).support,
      (g s.1).Supported inner := by
    intro inner hi
    have hh : inner=s.2 := by simpa using Finsupp.support_single_subset hi
    simpa [hh] using hs s hmem
  have hg := diagram_group_sound T hδ D A hA h4 hδA hΔ coefficient hc
    fallback block s.1 hb (g s.1) (Finsupp.single s.2 1) hsingle
  have hL : L (Finsupp.single s 1) = (g s.1).before s.2 := by
    simp only [L, LinearMap.comp_apply, direct, Finsupp.linearCombination_single, one_smul]
    rw [denote_embed]
    change Frontier.denote ((g s.1).after hδ)
      (groupMap fallback block s.1 integerCandidates coefficient (Finsupp.single s.2 1)) = _
    rw [hg]
    simp [Frontier.denote]
  simpa only [beforePacked] using congrArg (fun v => f s • v) hL

/-- Packed groups retain the slice lengths needed for lossless ungrouping. -/
theorem grouped_fixed_layout (fallback before : ℕ) (block : List ℕ)
    (coefficient : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → K) (f : Packed ℕ →₀ K)
    (hf : ∀ s ∈ f.support, s.1.1.length=before ∧ s.2.length=block.length-1) :
    ∀ s ∈ (grouped (fun outside => groupMap fallback block outside integerCandidates coefficient) f).support,
      s.1.1.length=before ∧ s.2.length=block.length-1 := by
  classical
  rw [grouped_eq_direct]
  let allowed : Set (Packed ℕ) := {s | s.1.1.length=before ∧ s.2.length=block.length-1}
  change direct _ f ∈ Finsupp.supported K K allowed
  apply step_supported allowed _ _ f hf
  intro s hs result hresult
  change result ∈ (Finsupp.mapDomain (Prod.mk s.1)
    (groupMap fallback block s.1 integerCandidates coefficient (Finsupp.single s.2 1))).support at hresult
  obtain ⟨inner,hi,rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hresult)
  refine ⟨hs.1,?_⟩
  apply groupMap_preserves_length fallback block s.1 integerCandidates coefficient
    (Finsupp.single s.2 1) _ inner hi
  intro source hsource
  have heq : source=s.2 := by simpa using Finsupp.support_single_subset hsource
  simpa [heq] using hs.2

private theorem denote_mapDomain {S R : Type*} (basis : R → M) (map : S → R) (f : S →₀ K) :
    Frontier.denote basis (Finsupp.mapDomain map f) = Frontier.denote (fun s => basis (map s)) f := by
  change ((Frontier.denote basis).comp (Finsupp.lmapDomain K K map)) f = _
  congr 1
  apply Finsupp.lhom_ext
  intro s c
  simp [Frontier.denote]

/-- Literal `fuseLocal`, including split/group/stages/join, preserves the
native diagram interpretation. The native prefix and exterior data describe
only the unchanged pieces; every fusion-stage context is constructed. -/
theorem fuseLocal_diagram_sound (D : T.Dagger) (A : K) (hA : A ≠ 0)
    (h4 : A^(2:ℤ)-A^(-2:ℤ) ≠ 0) (hδA : T.δ = -(A^(2:ℤ)+A^(-2:ℤ)))
    (hΔ : ∀ k, JW.Δ T.δ k ≠ 0)
    (coefficient : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → K)
    (hc : Coefficients T hδ coefficient)
    (fallback : ℕ) (colors : List ℕ) (p n : ℕ)
    (hp : 1 ≤ p) (hn : 1 ≤ n) (hblock : p+n ≤ colors.length)
    (g : ∀ outside, DiagramGroup (M := M) T (colors.headD fallback) ((colors.drop p).take n) outside)
    (f : List ℕ →₀ K) (hlen : ∀ s ∈ f.support, s.length=colors.length-1)
    (hs : ∀ s ∈ (Finsupp.mapDomain (split (p-1) (n-1)) f).support, (g s.1).Supported s.2) :
    Frontier.denote (fun s => afterPacked T hδ (colors.headD fallback) ((colors.drop p).take n) g
      (split (p-1) (n-1) s))
      (fuseLocal fallback colors p n integerCandidates coefficient f) =
    Frontier.denote (fun s => beforePacked T (colors.headD fallback) ((colors.drop p).take n) g
      (split (p-1) (n-1) s)) f := by
  classical
  let packed := Finsupp.mapDomain (split (p-1) (n-1)) f
  let block := (colors.drop p).take n
  let maps := fun outside => groupMap (colors.headD fallback) block outside integerCandidates coefficient
  have hbn : block.length=n := block_length colors p n hblock
  have hb : block ≠ [] := by intro he; simp [he] at hbn; omega
  have hpacked : ∀ s ∈ packed.support, s.1.1.length=p-1 ∧ s.2.length=block.length-1 := by
    intro s hmem
    obtain ⟨raw,hraw,rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hmem)
    have hh := split_lengths raw (p-1) (n-1) (by rw [hlen raw hraw]; omega)
    exact ⟨hh.1, by simpa [hbn] using hh.2.1⟩
  have hout := grouped_fixed_layout (colors.headD fallback) (p-1) block coefficient packed hpacked
  have he := grouped_diagram_sound T hδ D A hA h4 hδA hΔ coefficient hc
    (colors.headD fallback) block hb g packed hs
  unfold fuseLocal
  rw [denote_mapDomain, ← denote_mapDomain (beforePacked T (colors.headD fallback) block g)]
  change Frontier.denote (fun s => afterPacked T hδ (colors.headD fallback) block g
    (split (p-1) (n-1) (join s))) (grouped maps packed) = _
  rw [← he]
  unfold Frontier.denote
  rw [Finsupp.linearCombination_apply, Finsupp.linearCombination_apply]
  apply Finset.sum_congr rfl
  intro s hmem
  have hh := hout s hmem
  have hr : split (p-1) (n-1) (join s)=s := by
    have hi : s.2.length=n-1 := hh.2.trans (congrArg (fun n : ℕ => n-1) hbn)
    rw [← hh.1, ← hi]
    exact split_join s.1 s.2
  dsimp only
  rw [hr]

end
end JonesRec.SkeinUV.FusionSequence
#print axioms JonesRec.SkeinUV.FusionSequence.grouped_diagram_sound

#print axioms JonesRec.SkeinUV.FusionSequence.fuseLocal_diagram_sound

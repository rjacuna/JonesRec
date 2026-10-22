import JonesRec.SkeinUV.SweepNative
import JonesRec.SkeinUV.SweepBandIsotopy

/-! Actual ambient isotopies of spatial sets, with pointwise fixed subsets.
The local topological normalization theorem is an explicit parameter in the
next module; composition and extension over fixed sets are proved here. -/
namespace JonesRec.SkeinUV.Projection
open SweepBandIsotopy

noncomputable section

structure AmbientMotion (fixed source target : Set RealPoint) where
  map : I → (RealPoint ≃ₜ RealPoint)
  continuous : Continuous (fun p : I × RealPoint => map p.1 p.2)
  inverse_continuous : Continuous (fun p : I × RealPoint => (map p.1).symm p.2)
  starts : ∀ x, map zero x=x
  finishes : map one '' source=target
  fixes : ∀ t x, x∈fixed → map t x=x

def AmbientRel (fixed source target : Set RealPoint) : Prop :=
  Nonempty (AmbientMotion fixed source target)

namespace AmbientMotion

def refl (fixed source : Set RealPoint) : AmbientMotion fixed source source where
  map := fun _ => Homeomorph.refl _
  continuous := continuous_snd
  inverse_continuous := continuous_snd
  starts := fun _ => rfl
  finishes := by simp
  fixes := fun _ _ _ => rfl

def weaken {fixed fixed' a b : Set RealPoint} (h : AmbientMotion fixed a b)
    (hf : fixed'⊆fixed) : AmbientMotion fixed' a b :=
  {h with fixes := fun t x hx => h.fixes t x (hf hx)}

def trans {fixed a b c : Set RealPoint} (h : AmbientMotion fixed a b)
    (g : AmbientMotion fixed b c) : AmbientMotion fixed a c where
  map := fun t => (h.map t).trans (g.map t)
  continuous := g.continuous.comp (continuous_fst.prodMk h.continuous)
  inverse_continuous := h.inverse_continuous.comp (continuous_fst.prodMk g.inverse_continuous)
  starts := by intro x; simp only [Homeomorph.trans_apply,h.starts,g.starts]
  finishes := by
    change (fun x => g.map one (h.map one x)) '' a=c
    rw [← Set.image_image,h.finishes,g.finishes]
  fixes := by intro t x hx; simp only [Homeomorph.trans_apply,h.fixes t x hx,g.fixes t x hx]

def union_right {fixed a b c : Set RealPoint} (h : AmbientMotion fixed a b)
    (hc : c⊆fixed) : AmbientMotion fixed (a∪c) (b∪c) :=
  { h with
    finishes := by
      have he : h.map one '' c=c := by
        ext x
        constructor
        · rintro ⟨y,hy,rfl⟩
          simpa only [h.fixes one y (hc hy)] using hy
        · intro hx
          exact ⟨x,hx,h.fixes one x (hc hx)⟩
      rw [Set.image_union,h.finishes,he] }

end AmbientMotion

namespace AmbientRel

theorem refl (fixed a : Set RealPoint) : AmbientRel fixed a a := ⟨AmbientMotion.refl fixed a⟩

theorem weaken {fixed fixed' a b : Set RealPoint} (h : AmbientRel fixed a b) (hf : fixed'⊆fixed) :
    AmbientRel fixed' a b := h.map (fun h => h.weaken hf)

theorem trans {fixed a b c : Set RealPoint} (h : AmbientRel fixed a b) (g : AmbientRel fixed b c) :
    AmbientRel fixed a c := by
  obtain ⟨h⟩ := h
  obtain ⟨g⟩ := g
  exact ⟨h.trans g⟩

theorem union_right {fixed a b c : Set RealPoint} (h : AmbientRel fixed a b) (hc : c⊆fixed) :
    AmbientRel fixed (a∪c) (b∪c) := h.map (fun h => h.union_right hc)

end AmbientRel

/-- The punctures are fixed pointwise, including when moving strands cross
their projections. The exterior and both horizontal cut planes are fixed. -/
def fixedExterior (lo hi : ℚ) : Set RealPoint :=
  {p | p.2.2≤(lo:ℝ) ∨ (hi:ℝ)≤ p.2.2 ∨
    (p.1=1 ∧ p.2.1=1) ∨ (p.1=5 ∧ p.2.1=1)}

def heightSlab (lo hi : ℚ) : Set RealPoint :=
  {p | (lo:ℝ)≤ p.2.2 ∧ p.2.2≤(hi:ℝ)}

theorem fixedExterior_mono {lo hi lower upper : ℚ} (hl : lo≤ lower) (hh : upper≤ hi) :
    fixedExterior lo hi⊆fixedExterior lower upper := by
  intro p hp
  have hl' : (lo:ℝ)≤(lower:ℝ) := by exact_mod_cast hl
  have hh' : (upper:ℝ)≤(hi:ℝ) := by exact_mod_cast hh
  rcases hp with hp|hp|hp|hp
  · exact Or.inl (le_trans hp hl')
  · exact Or.inr (Or.inl (le_trans hh' hp))
  · exact Or.inr (Or.inr (Or.inl hp))
  · exact Or.inr (Or.inr (Or.inr hp))

theorem AmbientRel.target_in_slab {lo hi : ℚ} {a b : Set RealPoint}
    (h : AmbientRel (fixedExterior lo hi) a b) (ha : a⊆heightSlab lo hi) : b⊆heightSlab lo hi := by
  obtain ⟨h⟩ := h
  intro x hx
  rw [← h.finishes] at hx
  obtain ⟨y,hy,he⟩ := hx
  by_contra hn
  have hxfix : x∈fixedExterior lo hi := by
    by_cases hlo : (lo:ℝ)≤ x.2.2
    · have hhi : (hi:ℝ)< x.2.2 := lt_of_not_ge (fun hhi => hn ⟨hlo,hhi⟩)
      exact Or.inr (Or.inl hhi.le)
    · exact Or.inl (lt_of_not_ge hlo).le
  have heq : y=x := (h.map one).injective (he.trans (h.fixes one x hxfix).symm)
  subst y
  exact hn (ha hy)

/-- This is purely finite gluing, not a literature assumption. -/
theorem ambient_glue {lo mid hi : ℚ} {a b c d : Set RealPoint}
    (hl : lo≤ mid) (hh : mid≤ hi)
    (ha : a⊆heightSlab lo mid) (hc : c⊆heightSlab mid hi)
    (hleft : AmbientRel (fixedExterior lo mid) a b)
    (hright : AmbientRel (fixedExterior mid hi) c d) :
    AmbientRel (fixedExterior lo hi) (a∪c) (b∪d) := by
  have hb := hleft.target_in_slab ha
  have leftFixed : c⊆fixedExterior lo mid := by
    intro p hp; exact Or.inr (Or.inl (hc hp).1)
  have rightFixed : b⊆fixedExterior mid hi := by
    intro p hp; exact Or.inl (hb hp).2
  have h1 := (hleft.union_right leftFixed).weaken (fixedExterior_mono (le_refl lo) hh)
  have h2 := (hright.union_right rightFixed).weaken (fixedExterior_mono hl (le_refl hi))
  have h2' : AmbientRel (fixedExterior lo hi) (b∪c) (b∪d) := by
    simpa only [Set.union_comm] using h2
  exact h1.trans h2'

end
end JonesRec.SkeinUV.Projection
#print axioms JonesRec.SkeinUV.Projection.ambient_glue

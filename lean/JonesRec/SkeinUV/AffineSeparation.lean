import JonesRec.SkeinUV.AffineChannelEnumeration

/-! Finite affine label sets specialize injectively in a derived chamber.
This is the equality-test and denominator-support obligation: distinct
symbolic labels must not silently coalesce at an integer specialization. -/
namespace JonesRec.SkeinUV.Producer.Affine
noncomputable section

def separationGuard (x y : Label) : Label :=
  (if le x y then sub y x else sub x y).add (Label.constant (-1))

theorem separationGuard_nonnegative (x y : Label) (hne : x≠y) :
    (separationGuard x y).LexNonnegative := by
  by_cases h : le x y=true
  · have hl := (le_iff x y).mp h
    rcases x with ⟨xa,xb,xc⟩
    rcases y with ⟨ya,yb,yc⟩
    simp only [ne_eq,Label.mk.injEq] at hne
    simp only [sub,Label.add,Label.neg,Label.LexNonnegative] at hl
    simp only [separationGuard,h,if_true,sub,Label.add,Label.neg,
      Label.constant,Label.LexNonnegative]
    omega
  · simpa [separationGuard,h,orderGuard] using orderGuard_nonnegative x y

theorem separationGuard_at (x y : Label) (a b : ℤ)
    (hg : 0≤(separationGuard x y).evaluate a b) :
    x.evaluate a b≠y.evaluate a b := by
  unfold separationGuard at hg
  split at hg <;> simp only [Label.evaluate_add,Label.evaluate_constant,
    sub,Label.evaluate_neg] at hg <;> omega

/-- No injectivity premise is required: each finite set supplies its own
separating inequalities, all of which are automatically lexicographically
nonnegative. This works for negative exponents as well as color labels. -/
theorem labels_separate_eventually (labels : List Label) :
    ∃ B : ℤ, ∀ b ≥ B, ∃ low : ℤ, ∀ a ≥ low,
      ∀ x ∈ labels, ∀ y ∈ labels, x.evaluate a b=y.evaluate a b → x=y := by
  let guards := labels.flatMap fun x =>
    (labels.filter (fun y => y≠x)).map (separationGuard x)
  have hg : ∀ g ∈ guards.toFinset, g.LexNonnegative := by
    intro g hg
    simp only [guards,List.mem_toFinset,List.mem_flatMap,List.mem_map,
      List.mem_filter,decide_eq_true_eq] at hg
    obtain ⟨x,hx,y,⟨hy,hne⟩,rfl⟩ := hg
    exact separationGuard_nonnegative x y (Ne.symm hne)
  obtain ⟨B,hB⟩ := Label.finite_nonnegative_in_chamber guards.toFinset id hg
  refine ⟨B,fun b hb => ?_⟩
  obtain ⟨low,hlow⟩ := hB b hb
  refine ⟨low,fun a ha x hx y hy he => ?_⟩
  by_contra hne
  have hm : separationGuard x y ∈ guards.toFinset := by
    simp only [guards,List.mem_toFinset,List.mem_flatMap,List.mem_map,
      List.mem_filter,decide_eq_true_eq]
    exact ⟨x,hx,y,⟨hy,Ne.symm hne⟩,rfl⟩
  exact separationGuard_at x y a b (hlow a ha _ hm) he

end
end JonesRec.SkeinUV.Producer.Affine
#print axioms JonesRec.SkeinUV.Producer.Affine.labels_separate_eventually

import JonesRec.SkeinUV.AffineFusionSupport

namespace JonesRec.SkeinUV.Producer.Affine
noncomputable section

def IsConstant (l : Label) : Prop := l.a=0 ∧ l.b=0
instance (l : Label) : Decidable (IsConstant l) := inferInstanceAs (Decidable (l.a=0 ∧ l.b=0))

def variableCount (colors : List Label) : ℕ := colors.countP (fun l => !decide (IsConstant l))

theorem admissible_constant {a b c : Label} (ha : IsConstant a) (hb : IsConstant b)
    (hc : admissible a b c=true) : IsConstant c := by
  have ht := admissible_triangleAccepted a b c hc
  have hn := (admissible_nonnegative a b c hc).2.2
  rcases a with ⟨aa,ab,ac⟩
  rcases b with ⟨ba,bb,bc⟩
  rcases c with ⟨ca,cb,cc⟩
  simp only [IsConstant] at ha hb ⊢
  have hupper := ht.2.1
  simp only [AffineRacah.sub,Label.add,Label.neg,Label.LexNonnegative,ha.1,ha.2,hb.1,hb.2] at hupper hn
  omega

theorem compress_variableCount (a b c : Label) (rest : List Label)
    (h : admissible a b c=true) : variableCount (c::rest)≤variableCount (a::b::rest) := by
  by_cases ha : IsConstant a <;> by_cases hb : IsConstant b <;> by_cases hc : IsConstant c
  all_goals simp [variableCount,ha,hb,hc]
  all_goals first | omega | exact False.elim (hc (admissible_constant ha hb h))

theorem three_have_constant (a b c : Label) (rest : List Label)
    (h : variableCount (a::b::c::rest)≤2) : IsConstant a ∨ IsConstant b ∨ IsConstant c := by
  by_contra hn
  push_neg at hn
  simp [variableCount,hn.1,hn.2.1,hn.2.2] at h

/-- The runtime's fallback handles every position of the constant leg. -/
theorem intersect_exists (a b c d : Label)
    (h : IsConstant a ∨ IsConstant b ∨ IsConstant c ∨ IsConstant d) :
    ∃ out, intersect a b c d=some out := by
  have channels_some (x y : Label) (hc : IsConstant x ∨ IsConstant y) :
      ∃ out, channels x y=some out := by
    unfold channels
    rcases hc with hc | hc
    · simp only [IsConstant] at hc
      simp [hc.1,hc.2]
    · simp only [IsConstant] at hc
      split
      · simp
      · simp [hc.1,hc.2]
  unfold intersect
  rcases h with ha | hb | hc | hd
  · obtain ⟨out,he⟩ := channels_some a b (Or.inl ha)
    simp [he]
  · obtain ⟨out,he⟩ := channels_some a b (Or.inr hb)
    simp [he]
  · obtain ⟨out,he⟩ := channels_some c d (Or.inl hc)
    cases hf : channels a b <;> simp [hf,he]
  · obtain ⟨out,he⟩ := channels_some c d (Or.inr hd)
    cases hf : channels a b <;> simp [hf,he]

/-- The two old triangles force the quartet parity needed for completeness;
no parity assumption is required from an exporter. -/
theorem recoupling_parity (u b y c z : Label)
    (h1 : admissible u b y=true) (h2 : admissible y c z=true) :
    (((b.add c).add u).add z).AllEven := by
  have he1 := (admissible_triangleAccepted _ _ _ h1).1
  have he2 := (admissible_triangleAccepted _ _ _ h2).1
  rcases u with ⟨ua,ub,uc⟩
  rcases b with ⟨ba,bb,bc⟩
  rcases y with ⟨ya,yb,yc⟩
  rcases c with ⟨ca,cb,cc⟩
  rcases z with ⟨za,zb,zc⟩
  rcases he1 with ⟨⟨p,hp⟩,⟨q,hq⟩,⟨r,hr⟩⟩
  rcases he2 with ⟨⟨s,hs⟩,⟨t,ht⟩,⟨v,hv⟩⟩
  refine ⟨⟨p+s-ya,?_⟩,⟨q+t-yb,?_⟩,⟨r+v-yc,?_⟩⟩ <;>
    simp only [Label.add] at * <;> omega

/-- Every next recoupling has a finite exhaustive channel list. The budget
counts nonconstant boundary colours, not support size or running time. -/
theorem recoupling_candidates_eventually (u b y c z : Label) (rest : List Label)
    (budget : variableCount (u::b::c::rest)≤2)
    (h1 : admissible u b y=true) (h2 : admissible y c z=true) :
    ∃ result, intersect b c u z=some result ∧
      ∃ B : ℤ, ∀ bv≥B, ∃ low : ℤ, ∀ av≥low,
        (result.map (fun l => AffineRacah.natAt l av bv)).Perm
          (FuseLocal.integerCandidates (AffineRacah.natAt b av bv) (AffineRacah.natAt c av bv)
            (AffineRacah.natAt u av bv) (AffineRacah.natAt z av bv)) := by
  have hc := three_have_constant u b c rest budget
  obtain ⟨result,he⟩ := intersect_exists b c u z (by tauto)
  refine ⟨result,he,?_⟩
  obtain ⟨hu,hb,hy⟩ := admissible_nonnegative _ _ _ h1
  obtain ⟨_,hc,hz⟩ := admissible_nonnegative _ _ _ h2
  exact intersect_eventually b c u z result he hb hc hu hz (recoupling_parity u b y c z h1 h2)

end
end JonesRec.SkeinUV.Producer.Affine
#print axioms JonesRec.SkeinUV.Producer.Affine.recoupling_candidates_eventually

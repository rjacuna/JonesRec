import JonesRec.SkeinUV.AffineChannelEnumeration

/-! The source-pinned scalar selector, rather than a replacement coefficient
function, specializes to the native coefficient. Chamber bounds come from
accepted affine data and are derived here, not supplied by the caller. -/
namespace JonesRec.SkeinUV.Producer.Affine
noncomputable section
open AffineNorm

 theorem admissible_triangleAccepted (x y z : Label) (h : admissible x y z=true) :
    AffineRacah.triangleAccepted x y z := by
  simp only [admissible,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨hp,hl⟩,hh⟩ := h
  have hlo := (le_iff _ _).mp hl
  have hhi := (le_iff _ _).mp hh
  refine ⟨hp,hhi,?_,?_⟩ <;>
    by_cases hsign : (sub (sub x y) (Label.constant 0)).LexNonnegative
  all_goals
    have hc := le_iff (Label.constant 0) (sub x y)
    simp only [abs,hc,hsign,if_true,if_false] at hlo
    rcases x with ⟨xa,xb,xc⟩
    rcases y with ⟨ya,yb,yc⟩
    rcases z with ⟨za,zb,zc⟩
    simp only [sub,AffineRacah.sub,Label.add,Label.neg,Label.constant,
      Label.LexNonnegative] at *
    omega

private theorem evenFaces_of_admitted (s : AffineRacah.Input)
    (h : s.Admitted) : s.EvenFaces := by
  rcases s with ⟨a,b,i,c,d,j⟩
  rcases h with ⟨h1,h2,h3,h4⟩
  have he1 := h1.1
  have he2 := h2.1
  have he3 := h3.1
  have he4 := h4.1
  have perm2 : ((d.add c).add i).AllEven := by
    simpa only [Label.AllEven,Label.add,add_comm] using he2
  have perm4 : ((c.add b).add j).AllEven := by
    simpa only [Label.AllEven,Label.add,add_comm] using he4
  refine ⟨he1,perm2,he3,perm4,?_,?_,?_⟩
  all_goals
    rcases a with ⟨aa,ab,ac⟩
    rcases b with ⟨ba,bb,bc⟩
    rcases i with ⟨ia,ib,ic⟩
    rcases c with ⟨ca,cb,cc⟩
    rcases d with ⟨da,db,dc⟩
    rcases j with ⟨ja,jb,jc⟩
    simp only [Label.AllEven,Label.add] at *
    rcases he1 with ⟨⟨p,hp⟩,⟨q,hq⟩,⟨r,hr⟩⟩
    rcases he2 with ⟨⟨s,hs⟩,⟨t,ht⟩,⟨u,hu⟩⟩
    rcases he3 with ⟨⟨v,hv⟩,⟨w,hw⟩,⟨x,hx⟩⟩
    rcases he4 with ⟨⟨y,hy⟩,⟨z,hz⟩,⟨o,ho⟩⟩
  · exact ⟨⟨p+v-aa,by omega⟩,⟨q+w-ab,by omega⟩,⟨r+x-ac,by omega⟩⟩
  · exact ⟨⟨p+y-ba,by omega⟩,⟨q+z-bb,by omega⟩,⟨r+o-bc,by omega⟩⟩
  · exact ⟨⟨p+s-ia,by omega⟩,⟨q+t-ib,by omega⟩,⟨r+u-ic,by omega⟩⟩

theorem chamber_and (P Q : ℤ → ℤ → Prop)
    (hp : ∃ B, ∀ b ≥ B, ∃ A, ∀ a ≥ A, P a b)
    (hq : ∃ B, ∀ b ≥ B, ∃ A, ∀ a ≥ A, Q a b) :
    ∃ B, ∀ b ≥ B, ∃ A, ∀ a ≥ A, P a b ∧ Q a b := by
  obtain ⟨Bp,hp⟩ := hp
  obtain ⟨Bq,hq⟩ := hq
  refine ⟨max Bp Bq,fun b hb => ?_⟩
  obtain ⟨Ap,hp⟩ := hp b ((le_max_left _ _).trans hb)
  obtain ⟨Aq,hq⟩ := hq b ((le_max_right _ _).trans hb)
  exact ⟨max Ap Aq,fun a ha => ⟨hp a ((le_max_left _ _).trans ha),hq a ((le_max_right _ _).trans ha)⟩⟩

/-- Every successful, admissible source recoupling lookup has its native
meaning throughout a derived chamber. The complete Racah sum, its source
bounds and all Counter factors are retained. -/
theorem recouple_spec_eventually {K : Type*} [Field K]
    (s : AffineRacah.Input) (r : AffineRacah.Bounds s) (color root : Label)
    (bounds : BoundsTable) (out : RationalReplay.Expr)
    (hbound : bounds s.a s.b s.i s.c s.d s.j=some r)
    (hadm : (admissible s.a s.b s.i && admissible s.c s.d s.i &&
      admissible s.a s.d s.j && admissible s.b s.c s.j)=true)
    (hsource : spec color root bounds (.recouple s.a s.b s.i s.c s.d s.j)=some out)
    (hn : ∀ l ∈ s.colors, l.LexNonnegative)
    (f : ℚ →+* K) (A : Kˣ)
    (hq : ∀ n, quantumFactorial A n ≠ 0)
    (hden : (A:K)^2-(A:K)^(-2:ℤ) ≠ 0)
    (hf : ∀ n : ℕ, 1≤n → balanced A n ≠ 0) :
    ∃ B : ℤ, ∀ b ≥ B, ∃ low : ℤ, ∀ a ≥ low,
      out.eval (RationalReplay.evalPoly f A (A^a) (A^b)) =
        Engine.recouple (A:K) (AffineRacah.natAt s.a a b) (AffineRacah.natAt s.b a b)
          (AffineRacah.natAt s.i a b) (AffineRacah.natAt s.c a b)
          (AffineRacah.natAt s.d a b) (AffineRacah.natAt s.j a b) := by
  have ha : s.Admitted := by
    simp only [Bool.and_eq_true] at hadm
    exact ⟨admissible_triangleAccepted _ _ _ hadm.1.1.1,
      admissible_triangleAccepted _ _ _ hadm.1.1.2,
      admissible_triangleAccepted _ _ _ hadm.1.2,
      admissible_triangleAccepted _ _ _ hadm.2⟩
  have he := evenFaces_of_admitted s ha
  have hs : (∀ p ∈ AffineRacah.programs s r, programAccepted p) ∧
      AffineExpression.racah s r=out := by
    simpa [spec,hadm,hbound] using hsource
  have hp := hs.1
  have hout : out=AffineExpression.racah s r := hs.2.symm
  subst out
  have ht := chamber_and _ _ (AffineRacah.triangle_eventually _ _ _ ha.1)
    (chamber_and _ _ (AffineRacah.triangle_eventually _ _ _ ha.2.1)
      (chamber_and _ _ (AffineRacah.triangle_eventually _ _ _ ha.2.2.1)
        (AffineRacah.triangle_eventually _ _ _ ha.2.2.2)))
  have hn' := Label.finite_nonnegative_in_chamber s.colors.toFinset id
    (by simpa only [List.mem_toFinset,id_eq] using hn)
  let orders := (AffineRacah.programs s r).flatMap fun p => p.facts.support.toList
  have ho : ∀ l ∈ orders.toFinset, l.LexNonnegative := by
    intro l hl
    simp only [orders,List.mem_toFinset,List.mem_flatMap,Finset.mem_toList] at hl
    obtain ⟨p,hp',hl⟩ := hl
    exact (hp p hp').2.2 l hl
  have ho' := Label.finite_nonnegative_in_chamber orders.toFinset id ho
  obtain ⟨B,hB⟩ := chamber_and _ _ ht (chamber_and _ _ hn'
    (chamber_and _ _ r.eventually_chamber ho'))
  refine ⟨B,fun b hb => ?_⟩
  obtain ⟨low,hlow⟩ := hB b hb
  refine ⟨low,fun a ha' => ?_⟩
  obtain ⟨⟨ht1,ht2,ht3,ht4⟩,hn',hch,ho'⟩ := hlow a ha'
  rw [AffineExpression.eval_racah]
  apply AffineRacah.value_specialize s r a b A he
    (by simpa only [List.mem_toFinset,id_eq] using hn') hch ht1 ht2 ht3 ht4 hq hden
    (fun p hm => (hp p hm).1) (fun p hm => (hp p hm).2.1) _ hf
  intro p hm l hl
  exact ho' l (by simp only [List.mem_toFinset,orders,List.mem_flatMap,Finset.mem_toList]; exact ⟨p,hm,hl⟩)

end
end JonesRec.SkeinUV.Producer.Affine
#print axioms JonesRec.SkeinUV.Producer.Affine.recouple_spec_eventually

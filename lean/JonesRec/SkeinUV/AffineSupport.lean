import JonesRec.SkeinUV.ProducerAffineScalar
import JonesRec.SkeinUV.SerialInvariant

/-! Affine tree support. All conditions concern the actual colour labels and
triangles; none asserts a coefficient or a completed-program equality. -/
namespace JonesRec.SkeinUV.Producer.Affine
noncomputable section

private theorem cone_add (x y : Label) (hx : x.LexNonnegative) (hy : y.LexNonnegative) :
    (x.add y).LexNonnegative := by
  rcases x with ⟨xa,xb,xc⟩
  rcases y with ⟨ya,yb,yc⟩
  simp only [Label.LexNonnegative,Label.add] at *
  omega

private theorem cone_double (x : Label) (h : (x.add x).LexNonnegative) : x.LexNonnegative := by
  rcases x with ⟨xa,xb,xc⟩
  simp only [Label.LexNonnegative,Label.add] at *
  omega

/-- Accepted affine triangles have nonnegative colours, not just a
nonnegative total. This also covers the smallest and zero-colour cases. -/
theorem admissible_nonnegative (x y z : Label) (h : admissible x y z=true) :
    x.LexNonnegative ∧ y.LexNonnegative ∧ z.LexNonnegative := by
  have ht := admissible_triangleAccepted x y z h
  have hx := cone_add _ _ ht.2.1 ht.2.2.2
  have hy := cone_add _ _ ht.2.1 ht.2.2.1
  have hz := cone_add _ _ ht.2.2.1 ht.2.2.2
  have ex : (AffineRacah.sub (x.add y) z).add (AffineRacah.sub (x.add z) y)=x.add x := by
    cases x; cases y; cases z
    simp [AffineRacah.sub,Label.add,Label.neg]
    <;> congr 1 <;> omega
  have ey : (AffineRacah.sub (x.add y) z).add (AffineRacah.sub (y.add z) x)=y.add y := by
    cases x; cases y; cases z
    simp [AffineRacah.sub,Label.add,Label.neg]
    <;> congr 1 <;> omega
  have ez : (AffineRacah.sub (y.add z) x).add (AffineRacah.sub (x.add z) y)=z.add z := by
    cases x; cases y; cases z
    simp [AffineRacah.sub,Label.add,Label.neg]
    <;> congr 1 <;> omega
  exact ⟨cone_double x (ex ▸ hx),cone_double y (ey ▸ hy),cone_double z (ez ▸ hz)⟩


theorem triangleAccepted_admissible (x y z : Label)
    (h : AffineRacah.triangleAccepted x y z) : admissible x y z=true := by
  have hp := h.1
  have hhi := h.2.1
  have hleft := h.2.2.1
  have hright := h.2.2.2
  simp only [admissible,Bool.and_eq_true,decide_eq_true_eq]
  refine ⟨⟨hp,?_⟩,(le_iff _ _).mpr hhi⟩
  apply (le_iff _ _).mpr
  unfold abs
  split
  · rcases x with ⟨xa,xb,xc⟩
    rcases y with ⟨ya,yb,yc⟩
    rcases z with ⟨za,zb,zc⟩
    simp only [sub,AffineRacah.sub,Label.add,Label.neg,Label.LexNonnegative] at hleft ⊢
    omega
  · rcases x with ⟨xa,xb,xc⟩
    rcases y with ⟨ya,yb,yc⟩
    rcases z with ⟨za,zb,zc⟩
    simp only [sub,AffineRacah.sub,Label.add,Label.neg,Label.LexNonnegative] at hright ⊢
    omega

theorem admissible_rotate (x y z : Label) (h : admissible x y z=true) :
    admissible z x y=true := by
  apply triangleAccepted_admissible
  have ht := admissible_triangleAccepted x y z h
  refine ⟨?_,?_,?_,?_⟩
  · simpa only [Label.AllEven,Label.add,add_comm,add_left_comm,add_assoc] using ht.1
  · simpa only [AffineRacah.sub,Label.add,add_comm,add_left_comm,add_assoc] using ht.2.2.2
  · exact ht.2.1
  · simpa only [AffineRacah.sub,Label.add,add_comm,add_left_comm,add_assoc] using ht.2.2.1

theorem admissible_zero_left (x : Label) (hx : x.LexNonnegative) :
    admissible (Label.constant 0) x x=true := by
  apply triangleAccepted_admissible
  refine ⟨?_,?_,?_,?_⟩
  · refine ⟨⟨x.a,?_⟩,⟨x.b,?_⟩,⟨x.c,?_⟩⟩ <;> simp [Label.add,Label.constant] <;> omega
  · rcases x with ⟨a,b,c⟩
    simp [AffineRacah.sub,Label.add,Label.neg,Label.constant,Label.LexNonnegative]
  · simpa only [AffineRacah.sub,Label.add,Label.neg,Label.constant,
      add_zero,neg_zero] using cone_add x x hx hx
  · rcases x with ⟨a,b,c⟩
    simp [AffineRacah.sub,Label.add,Label.neg,Label.constant,Label.LexNonnegative]

theorem admissible_zero_cancel (x y : Label)
    (h : admissible (Label.constant 0) x y=true) : x=y := by
  have ht := admissible_triangleAccepted _ _ _ h
  rcases x with ⟨xa,xb,xc⟩
  rcases y with ⟨ya,yb,yc⟩
  have h1 := ht.2.1
  have h2 := ht.2.2.2
  simp only [AffineRacah.sub,Label.add,Label.neg,Label.constant,Label.LexNonnegative] at h1 h2
  congr 1 <;> omega

/-- A listed destination satisfies both of the actual source filters,
including when the second pair supplied the finite enumeration. -/
theorem candidate_admissible (x y z w e : Label)
    (h : e∈geometry.candidates x y z w) :
    admissible x y e=true ∧ admissible z w e=true := by
  have channel (a b : Label) (es : List Label) (he : channels a b=some es)
      (hm : e∈es) : admissible a b e=true := by
    unfold channels at he
    split at he
    · cases Option.some.inj he
      exact (List.mem_filter.mp hm).2
    · split at he
      · cases Option.some.inj he
        exact (List.mem_filter.mp hm).2
      · contradiction
  change e∈(intersect x y z w).getD [] at h
  unfold intersect at h
  cases hc : channels x y with
  | some es =>
    simp only [hc,Option.getD_some,List.mem_filter] at h
    exact ⟨channel x y es hc h.1,h.2⟩
  | none =>
    cases hd : channels z w with
    | none => simp [hc,hd] at h
    | some es =>
      simp only [hc,hd,Option.map_some,Option.getD_some,List.mem_filter] at h
      exact ⟨h.2,channel z w es hd h.1⟩

/-- The original serial tree, before specialization. -/
inductive Chain : Label → List Label → List Label → Label → Prop where
  | nil (x : Label) : Chain x [] [] x
  | cons {x c i z : Label} {cs ns : List Label}
      (adm : admissible x c i=true) (tail : Chain i cs ns z) :
      Chain x (c::cs) (i::ns) z

namespace Chain

theorem length {x z : Label} {cs ns : List Label} (h : Chain x cs ns z) : cs.length=ns.length := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simpa using ih

theorem append {x y z : Label} {cs ds ns ms : List Label}
    (h : Chain x cs ns y) (k : Chain y ds ms z) : Chain x (cs++ds) (ns++ms) z := by
  induction h with
  | nil => exact k
  | cons ha _ ih => exact .cons ha (ih k)

theorem split {x z : Label} {cs ds ns : List Label} (h : Chain x (cs++ds) ns z) :
    ∃ y pre post, ns=pre++post ∧ Chain x cs pre y ∧ Chain y ds post z := by
  induction cs generalizing x ns with
  | nil => exact ⟨x,[],ns,rfl,.nil x,h⟩
  | cons c cs ih =>
    cases h with
    | cons ha ht =>
      obtain ⟨y,pre,post,he,hp,hq⟩ := ih ht
      exact ⟨y,_::pre,post,by simp [he],.cons ha hp,hq⟩

/-- Every finite affine tree admits one common specialization chamber.
This proves all native triangles simultaneously, with no intermediate
native-support certificate supplied by the caller. -/
theorem native_eventually {x z : Label} {cs ns : List Label} (h : Chain x cs ns z) :
    ∃ B : ℤ, ∀ b ≥ B, ∃ low : ℤ, ∀ a ≥ low,
      Serial.Chain (AffineRacah.natAt x a b) (cs.map (fun c => AffineRacah.natAt c a b))
        (ns.map (fun c => AffineRacah.natAt c a b)) (AffineRacah.natAt z a b) := by
  induction h with
  | nil x => exact ⟨0,fun _ _ => ⟨0,fun _ _ => .nil _⟩⟩
  | @cons x c i z cs ns hadm tail ih =>
    have ht := AffineRacah.triangle_eventually x c i (admissible_triangleAccepted x c i hadm)
    obtain ⟨B,hB⟩ := chamber_and _ _ ht ih
    refine ⟨B,fun b hb => ?_⟩
    obtain ⟨low,hlow⟩ := hB b hb
    refine ⟨low,fun a ha => ?_⟩
    have hh := (hlow a ha).1
    refine .cons ?_ (hlow a ha).2
    dsimp only [TLC.TLCat.Adm]
    rw [← Engine.adm_iff]
    exact AffineRacah.triangle_adm x c i a b hh

end Chain
end
end JonesRec.SkeinUV.Producer.Affine
#print axioms JonesRec.SkeinUV.Producer.Affine.Chain.native_eventually

import JonesRec.SkeinUV.AffineFusionNonnegative

namespace JonesRec.SkeinUV.Producer
noncomputable section
variable {C K : Type*} [DecidableEq C] [Field K]

theorem moment_permutation (g : Geometry C) (s : Scalars C K) (cs : List C) (p n : ℕ)
    (xs ys us vs : Paths C K) (hx : xs.Perm ys) (hu : us.Perm vs) (framing : ℤ) (power : ℕ) :
    moment g s cs p n xs us framing power=moment g s cs p n ys vs framing power := by
  unfold moment
  apply List.Perm.sum_eq
  exact (List.Perm.flatMap_left xs (fun row _ => hu.map _)).trans (hx.flatMap_right _)

end
end JonesRec.SkeinUV.Producer

namespace JonesRec.SkeinUV.Producer.Affine
noncomputable section
variable {K : Type*} [Field K]

private theorem map_eq_iff_on {C D : Type*} (f : C → D) (keys : List C)
    (hinj : ∀ x∈keys, ∀ y∈keys, f x=f y → x=y)
    (xs ys : List C) (hx : ∀ x∈xs, x∈keys) (hy : ∀ y∈ys, y∈keys) :
    xs.map f=ys.map f ↔ xs=ys := by
  constructor
  · intro h
    induction xs generalizing ys with
    | nil => cases ys <;> simpa using h
    | cons x xs ih =>
      cases ys with
      | nil => simp at h
      | cons y ys =>
        simp only [List.map_cons,List.cons.injEq] at h
        have he := hinj x (hx x (by simp)) y (hy y (by simp)) h.1
        subst y
        exact congrArg (List.cons x) (ih ys (fun z hz => hx z (by simp [hz]))
          (fun z hz => hy z (by simp [hz])) h.2)
  · rintro rfl; rfl

/-- The final equality test uses injectivity only on the finite generated
support. No global injectivity of affine specialization is assumed. -/
theorem moment_transport (cs : List Label) (position count : ℕ)
    (keys : List (List Label)) (nonnegative : ∀ k∈keys, ∀ l∈k, l.LexNonnegative) :
    ∃ B : ℤ, ∀ bv≥B, ∃ low : ℤ, ∀ av≥low,
      ∀ (t : Scalars ℕ K) (left right : Paths Label K) (framing : ℤ) (power : ℕ),
      (∀ row∈left, row.1∈keys) → (∀ row∈right, row.1∈keys) →
      Producer.moment geometry (lifted av bv t) cs position count left right framing power=
        Producer.moment nativeGeometry t (cs.map (fun l => AffineRacah.natAt l av bv)) position count
          (integerPaths av bv left) (integerPaths av bv right) framing power := by
  have hn : ∀ l∈keys.flatten, l.LexNonnegative := by
    intro l hl
    obtain ⟨k,hk,hl⟩ := List.mem_flatten.mp hl
    exact nonnegative k hk l hl
  obtain ⟨B,hB⟩ := nat_separate_eventually keys.flatten hn
  refine ⟨B,fun bv hb => ?_⟩
  obtain ⟨low,hlow⟩ := hB bv hb
  refine ⟨low,fun av ha t left right framing power hl hr => ?_⟩
  let f := fun l => AffineRacah.natAt l av bv
  have heq (x y : List Label) (hx : x∈keys) (hy : y∈keys) : x.map f=y.map f ↔ x=y :=
    map_eq_iff_on f keys.flatten (hlow av ha) x y
      (fun l h => List.mem_flatten.mpr ⟨x,hx,h⟩) (fun l h => List.mem_flatten.mpr ⟨y,hy,h⟩)
  have hblock (state : List Label) :
      Producer.blockChannel nativeGeometry (cs.map f) (state.map f) position count=
        f (Producer.blockChannel geometry cs state position count) := by
    have hz : f geometry.zero=nativeGeometry.zero := by simp [f,geometry,nativeGeometry,AffineRacah.natAt,Label.evaluate,Label.constant]
    unfold Producer.blockChannel
    split_ifs <;> simp [← hz]
  simp only [Producer.moment,integerPaths,List.flatMap_map,List.map_map,Function.comp_def]
  congr 1
  apply List.flatMap_congr
  intro l hleft
  apply List.map_congr_left
  intro r hright
  have hc := heq l.1 r.1 (hl l hleft) (hr r hright)
  dsimp only [f] at hc hblock
  simp only [hc,hblock]
  rfl

end
end JonesRec.SkeinUV.Producer.Affine
#print axioms JonesRec.SkeinUV.Producer.Affine.moment_transport

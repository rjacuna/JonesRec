import JonesRec.SkeinUV.AffineFiniteChannels

namespace JonesRec.SkeinUV.Producer.Affine
noncomputable section

theorem chamber_forall_list {α : Type*} (xs : List α) (P : α → ℤ → ℤ → Prop)
    (h : ∀ x∈xs, ∃ B : ℤ, ∀ b≥B, ∃ low : ℤ, ∀ a≥low, P x a b) :
    ∃ B : ℤ, ∀ b≥B, ∃ low : ℤ, ∀ a≥low, ∀ x∈xs, P x a b := by
  induction xs with
  | nil => exact ⟨0,fun _ _ => ⟨0,fun _ _ _ hx => by cases hx⟩⟩
  | cons x xs ih =>
    obtain ⟨B,hB⟩ := chamber_and _ _ (h x (by simp))
      (ih (fun y hy => h y (by simp [hy])))
    refine ⟨B,fun b hb => ?_⟩
    obtain ⟨low,hlow⟩ := hB b hb
    refine ⟨low,fun a ha y hy => ?_⟩
    rcases List.mem_cons.mp hy with rfl | hy
    · exact (hlow a ha).1
    · exact (hlow a ha).2 y hy

variable {K : Type*} [Field K]

def integerPaths (a b : ℤ) (paths : Paths Label K) : Paths ℕ K :=
  paths.map fun row => (row.1.map (fun l => AffineRacah.natAt l a b),row.2)

def integerSteps (a b : ℤ) (steps : List (Label × Label)) : List (ℕ × ℕ) :=
  steps.map fun edge => (AffineRacah.natAt edge.1 a b,AffineRacah.natAt edge.2 a b)

def integerCoefficient (a b : ℤ) (co : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → K) :
    Label → Label → Label → Label → Label → Label → K :=
  fun x y i z w j => co (AffineRacah.natAt x a b) (AffineRacah.natAt y a b)
    (AffineRacah.natAt i a b) (AffineRacah.natAt z a b) (AffineRacah.natAt w a b) (AffineRacah.natAt j a b)

/-- Complete channel and tuple transport for every fusion stage in a single
derived chamber. The two-colour bound is a bound on variable leaf colours,
not a cutoff on channels, paths, coefficient size or computation time. The
coefficient function is arbitrary here; native scalar specialization is a
separate arithmetic statement. -/
theorem fusion_rows_transport (u b y finish : Label) (steps : List (Label × Label))
    (join : admissible u b y=true)
    (spine : Chain y (steps.map Prod.fst) (steps.map Prod.snd) finish)
    (budget : variableCount (u::b::steps.map Prod.fst)≤2) :
    ∃ B : ℤ, ∀ bv≥B, ∃ low : ℤ, ∀ av≥low,
      ∀ co : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → K,
        (integerPaths av bv (FusionRecursion.rows geometry.candidates
          (integerCoefficient av bv co) u b y steps)).Perm
        (FusionRecursion.rows FuseLocal.integerCandidates co
          (AffineRacah.natAt u av bv) (AffineRacah.natAt b av bv) (AffineRacah.natAt y av bv)
          (integerSteps av bv steps)) := by
  induction steps generalizing b y with
  | nil => exact ⟨0,fun _ _ => ⟨0,fun _ _ _ => .refl _⟩⟩
  | cons edge steps ih =>
    rcases edge with ⟨c,z⟩
    cases spine with
    | cons hc tail =>
      obtain ⟨result,he,hchannels⟩ := recoupling_candidates_eventually u b y c z
        (steps.map Prod.fst) budget join hc
      have hlist : geometry.candidates b c u z=result := by simp [geometry,he]
      have hbranches : ∀ e∈result, ∃ B : ℤ, ∀ bv≥B, ∃ low : ℤ, ∀ av≥low,
          ∀ co : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → K,
            (integerPaths av bv (FusionRecursion.rows geometry.candidates
              (integerCoefficient av bv co) u e z steps)).Perm
            (FusionRecursion.rows FuseLocal.integerCandidates co
              (AffineRacah.natAt u av bv) (AffineRacah.natAt e av bv)
              (AffineRacah.natAt z av bv) (integerSteps av bv steps)) := by
        intro e he'
        obtain ⟨hb,hu⟩ := candidate_admissible b c u z e (hlist ▸ he')
        have hnext : admissible u e z=true := by
          rw [← admissible_comm e u z]
          exact admissible_rotate u z e hu
        have hn := compress_variableCount b c e (steps.map Prod.fst) hb
        have hnb : variableCount (u::e::steps.map Prod.fst)≤2 := by
          unfold variableCount at *
          simp only [List.map_cons,List.countP_cons] at *
          omega
        exact ih e z hnext tail hnb
      obtain ⟨B,hB⟩ := chamber_and _ _ hchannels (chamber_forall_list result _ hbranches)
      refine ⟨B,fun bv hb => ?_⟩
      obtain ⟨low,hlow⟩ := hB bv hb
      refine ⟨low,fun av ha co => ?_⟩
      have hchannel := (hlow av ha).1
      have hbranch := (hlow av ha).2
      simp only [FusionRecursion.rows,integerPaths,List.map_flatMap,integerSteps,
        List.map_cons,hlist]
      let branch := fun e : ℕ =>
        (FusionRecursion.rows FuseLocal.integerCandidates co
          (AffineRacah.natAt u av bv) e (AffineRacah.natAt z av bv) (integerSteps av bv steps)).map
          (fun row => (e::row.1,co (AffineRacah.natAt u av bv) (AffineRacah.natAt b av bv)
            (AffineRacah.natAt y av bv) (AffineRacah.natAt c av bv) (AffineRacah.natAt z av bv) e*row.2))
      refine (List.Perm.flatMap_left result (g := fun e => branch (AffineRacah.natAt e av bv)) ?_).trans ?_
      · intro e he'
        have hp := (hbranch e he' co).map (fun row =>
          (AffineRacah.natAt e av bv::row.1,
            co (AffineRacah.natAt u av bv) (AffineRacah.natAt b av bv)
              (AffineRacah.natAt y av bv) (AffineRacah.natAt c av bv)
              (AffineRacah.natAt z av bv) (AffineRacah.natAt e av bv)*row.2))
        simpa [integerPaths,integerCoefficient,List.map_map,Function.comp_def,branch] using hp
      · simpa only [List.flatMap_map,Function.comp_def,branch,integerSteps] using hchannel.flatMap_right branch

end
end JonesRec.SkeinUV.Producer.Affine
#print axioms JonesRec.SkeinUV.Producer.Affine.fusion_rows_transport

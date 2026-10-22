import JonesRec.SkeinUV.AffineFusion

/-! Two successive production rotations, with the second using the first
replacement channel. All layout/admissibility computations use the kernel. -/
namespace JonesRec.SkeinUV.FusionSequence.Examples
open JonesRec.TLC FuseLocal

abbrev steps : List (ℕ × ℕ) := [(2,2),(2,2)]
abbrev spine : Spine 2 4 2 8 :=
  Spine.cons 2 2 (Spine.cons 2 2 (Spine.nil 2 8))

example : spine.edges = steps := rfl
theorem spine_valid : spine.Valid := by norm_num [spine, Spine.Valid, TLCat.Adm]
example : oldChannels 2 steps = [2,2] := rfl
example : lastRoot 2 steps = 2 := rfl
example : (Spine.fromChannels [2,2] [2,2] rfl 2 4).edges = steps := rfl
example : replace [0,2] 1 4 = [0,4] := rfl

example {K : Type*} [Field K] (coefficient : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → K) :
    groupMap 2 [2,2,2] ([],[2]) integerCandidates coefficient (Finsupp.single [2,2] 1) =
      Frontier.collect (rows coefficient 2 2 2 steps) :=
  groupMap_eq_rows coefficient 2 2 2 2 steps ([],[2]) rfl rfl

example {K : Type*} [Field K] (T : TLCat K) (D : T.Dagger) (hδ : T.δ ≠ 0)
    (A : K) (hA : A ≠ 0) (h4 : A^(2:ℤ)-A^(-2:ℤ) ≠ 0)
    (hδA : T.δ = -(A^(2:ℤ)+A^(-2:ℤ))) (hΔ : ∀ n, JonesRec.JW.Δ T.δ n ≠ 0) :
    Frontier.denote (target T hδ (T.wrn 2 (T.f 2 2)) spine)
      (groupMap 2 [2,2,2] ([],[2]) integerCandidates
        (IntegerRecoupling.runtimeRecouple A) (Finsupp.single [2,2] 1)) =
      source T (T.wrn 2 (T.f 2 2)) spine := by
  exact tuple_sound T hδ D A hA h4 hδA hΔ (IntegerRecoupling.runtimeRecouple A)
    (runtime_coefficients T hδ A hA h4 hδA hΔ) (T.wrn 2 (T.f 2 2)) spine
    2 ([],[2]) rfl rfl (by decide) spine_valid

end JonesRec.SkeinUV.FusionSequence.Examples

#print axioms JonesRec.SkeinUV.FusionSequence.Examples.spine_valid

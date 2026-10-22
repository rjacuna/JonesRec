import JonesRec.SkeinUV.SerialInsertionReadout

namespace JonesRec.SkeinUV.Serial.InsertionLayout
open JonesRec.TLC FusionSequence
noncomputable section
universe u
variable {K : Type*} [Field K]

theorem cupCast (s : InsertionLayout) : s.sourceColors.sum+2=s.targetColors.sum := by
  simp only [sourceColors,targetColors,List.sum_cons,List.sum_append]
  omega

theorem cup_matrix (T : TLCat.{u} K) (D : T.Dagger) (hδ : T.δ ≠ 0)
    (A : K) (hA : A ≠ 0) (h4 : A^(2:ℤ)-A^(-2:ℤ) ≠ 0) (hδA : T.HδB A)
    (hΔ : ∀ k, JW.Δ T.δ k ≠ 0) (s : InsertionLayout) :
    T.comp (T.eqH s.cupCast) (T.comp (T.cup s.sourceColors.sum s.prefixTree.width)
      (Morse.basis T hδ s.root s.sourceColors s.sourceState)) =
      ∑ i ∈ Finset.range (s.prefixTree.colour+1+1),
        Engine.recouple A 1 1 0 s.prefixTree.colour s.prefixTree.colour i •
          Morse.basis T hδ s.root s.targetColors (s.targetState i) := by
  dsimp only [root]
  calc
    _ = T.comp (T.eqH s.target_width)
        (T.comp (Spine.liftMap T (T.cup s.prefixTree.width s.prefixTree.width) s.suffixEdges)
          (s.sourceNative T hδ)) := by
      erw [s.basis_source T hδ hΔ,Spine.lift_cup T _ _ le_rfl,
        ← T.comp_assoc (T.cup _ _) (T.eqH _),T.cup_eqH]
      simp only [← T.comp_assoc,T.eqH_comp_eqH]
    _ = _ := by
      rw [s.cup_rows_sound T D hδ A hA h4 hδA hΔ]
      change (T.compL (T.eqH s.target_width)) _ = _
      rw [map_sum]
      apply Finset.sum_congr rfl
      intro i hi
      rw [map_smul]
      exact congrArg (fun v => Engine.recouple A 1 1 0 s.prefixTree.colour s.prefixTree.colour i • v)
        (s.basis_target T hδ hΔ i).symm

theorem cap_matrix (T : TLCat.{u} K) (D : T.Dagger) (hδ : T.δ ≠ 0)
    (A : K) (hA : A ≠ 0) (h4 : A^(2:ℤ)-A^(-2:ℤ) ≠ 0) (hδA : T.HδB A)
    (hΔ : ∀ k, JW.Δ T.δ k ≠ 0) (s : InsertionLayout) (i : ℕ)
    (hi : TLCat.Adm s.prefixTree.colour 1 i ∧ TLCat.Adm i 1 s.prefixTree.colour) :
    T.comp (T.cap s.sourceColors.sum s.prefixTree.width)
      (T.comp (T.eqH s.cupCast.symm) (Morse.basis T hδ s.root s.targetColors (s.targetState i))) =
      (Engine.recouple A s.prefixTree.colour 1 i 1 s.prefixTree.colour 0*T.δ) •
        Morse.basis T hδ s.root s.sourceColors s.sourceState := by
  dsimp only [root]
  calc
    _ = T.comp (T.eqH s.source_width)
      (T.comp (Spine.liftMap T (T.cap s.prefixTree.width s.prefixTree.width) s.suffixEdges)
        (s.targetNative T hδ i)) := by
      erw [s.basis_target T hδ hΔ,Spine.lift_cap T _ _ le_rfl]
      simp only [← T.comp_assoc,T.eqH_comp_eqH]
      rw [T.eqH_cap]
      simp only [T.comp_assoc,T.eqH_comp_eqH]
    _ = _ := by
      rw [s.cap_rows_sound T D hδ A hA h4 hδA hΔ i hi,T.comp_smul_right]
      exact congrArg (fun v => (Engine.recouple A s.prefixTree.colour 1 i 1 s.prefixTree.colour 0*T.δ) • v)
        (s.basis_source T hδ hΔ).symm

theorem runtime_cup_sound (T : TLCat.{u} K) (D : T.Dagger) (hδ : T.δ ≠ 0)
    (A : K) (hA : A ≠ 0) (h4 : A^(2:ℤ)-A^(-2:ℤ) ≠ 0) (hδA : T.HδB A)
    (hΔ : ∀ k, JW.Δ T.δ k ≠ 0) (s : InsertionLayout) :
    Frontier.denote (Morse.basis T hδ s.root s.targetColors)
      (kernel A s.sourceColors (.cup s.position) s.sourceState) =
    T.comp (T.eqH s.cupCast) (T.comp (T.cup s.sourceColors.sum s.prefixTree.width)
      (Morse.basis T hδ s.root s.sourceColors s.sourceState)) := by
  rw [kernel,s.rows_cup,FuseLocal.denote_collect,List.map_map]
  have h := congrArg (Frontier.denote (fun i => Morse.basis T hδ s.root s.targetColors (s.targetState i)))
    (cupKernel_filtered A s.prefixTree.colour).symm
  rw [cupKernel,FuseLocal.denote_collect,FuseLocal.denote_collect,List.map_map,List.map_map] at h
  change ((FuseLocal.integerCandidates s.prefixTree.colour 1 s.prefixTree.colour 1).map fun i =>
    Engine.recouple A 1 1 0 s.prefixTree.colour s.prefixTree.colour i • Morse.basis T hδ s.root s.targetColors (s.targetState i)).sum = _
  change ((FuseLocal.integerCandidates s.prefixTree.colour 1 s.prefixTree.colour 1).map fun i =>
    Engine.recouple A 1 1 0 s.prefixTree.colour s.prefixTree.colour i • Morse.basis T hδ s.root s.targetColors (s.targetState i)).sum =
    ((List.range (s.prefixTree.colour+1+1)).map fun i =>
    Engine.recouple A 1 1 0 s.prefixTree.colour s.prefixTree.colour i • Morse.basis T hδ s.root s.targetColors (s.targetState i)).sum at h
  rw [h,FuseLocal.list_range_sum]
  exact (s.cup_matrix T D hδ A hA h4 hδA hΔ).symm

theorem runtime_cap_sound (T : TLCat.{u} K) (D : T.Dagger) (hδ : T.δ ≠ 0)
    (A : K) (hA : A ≠ 0) (h4 : A^(2:ℤ)-A^(-2:ℤ) ≠ 0) (hδA : T.HδB A)
    (hΔ : ∀ k, JW.Δ T.δ k ≠ 0) (s : InsertionLayout) (i : ℕ)
    (hi : TLCat.Adm s.prefixTree.colour 1 i ∧ TLCat.Adm i 1 s.prefixTree.colour) :
    Frontier.denote (Morse.basis T hδ s.root s.sourceColors)
      (kernel A s.targetColors (.cap s.position) (s.targetState i)) =
    T.comp (T.cap s.sourceColors.sum s.prefixTree.width)
      (T.comp (T.eqH s.cupCast.symm) (Morse.basis T hδ s.root s.targetColors (s.targetState i))) := by
  rw [kernel,s.rows_cap,FuseLocal.denote_collect]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero]
  rw [loop_one T A hA h4 hδA]
  exact (s.cap_matrix T D hδ A hA h4 hδA hΔ i hi).symm

end
end JonesRec.SkeinUV.Serial.InsertionLayout
#print axioms JonesRec.SkeinUV.Serial.InsertionLayout.runtime_cup_sound
#print axioms JonesRec.SkeinUV.Serial.InsertionLayout.runtime_cap_sound

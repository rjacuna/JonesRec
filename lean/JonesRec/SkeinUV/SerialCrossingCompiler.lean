import JonesRec.SkeinUV.SerialRuntime

/-! Whole-tuple crossing updates, bound to the original native basis. -/
namespace JonesRec.SkeinUV.Serial.CrossingLayout
open JonesRec.TLC FusionSequence
noncomputable section
universe u
variable {K : Type*} [Field K]

theorem colorCast (s : CrossingLayout) : s.colors.sum=s.swapped.colors.sum := s.width_eq.symm.trans s.swapped_width

theorem native_matrix (T : TLCat.{u} K) (D : T.Dagger) (hδ : T.δ ≠ 0)
    (A : K) (hA : A ≠ 0) (h4 : A^(2:ℤ)-A^(-2:ℤ) ≠ 0) (hδA : T.HδB A)
    (hΔ : ∀ k, JW.Δ T.δ k ≠ 0) (s : CrossingLayout) (i : ℕ) (sign : Bool)
    (hi : TLCat.Adm s.prefixTree.colour s.a i ∧ TLCat.Adm i s.b s.terminal) :
    T.comp (T.eqH s.colorCast)
      (T.comp (T.Xab (if sign then A else A⁻¹) s.colors.sum s.prefixTree.width s.a s.b)
        (Morse.basis T hδ s.root s.colors (s.state i))) =
      ∑ j ∈ Finset.range (s.prefixTree.colour+s.b+1),
        exchange A s.prefixTree.colour s.a s.b s.terminal sign i j •
          Morse.basis T hδ s.root s.swapped.colors (s.state j) := by
  dsimp only [root]
  calc
    _ = T.comp (T.eqH s.swapped_width)
        (T.comp (T.Xab (if sign then A else A⁻¹)
          (FusionSequence.Spine.widthAfter (s.prefixTree.width+s.a+s.b) (s.suffixEdges.map Prod.fst))
          s.prefixTree.width s.a s.b) (s.nativeFamily T hδ i)) := by
      erw [s.basis_nativeFamily T hδ hΔ i,
        ← T.comp_assoc (T.Xab _ _ _ _ _) (T.eqH s.width_eq),T.Xab_eqH]
      simp only [← T.comp_assoc,T.eqH_comp_eqH]
    _ = _ := by
      rw [s.crossing_rows_sound T D hδ A hA h4 hδA hΔ i sign hi]
      change (T.compL (T.eqH s.swapped_width)) _ = _
      rw [map_sum]
      apply Finset.sum_congr rfl
      intro j hj
      rw [map_smul]
      exact congrArg (fun v => exchange A s.prefixTree.colour s.a s.b s.terminal sign i j • v)
        (s.basis_afterFamily T hδ hΔ j).symm

theorem runtime_rows_sound (T : TLCat.{u} K) (D : T.Dagger) (hδ : T.δ ≠ 0)
    (A : K) (hA : A ≠ 0) (h4 : A^(2:ℤ)-A^(-2:ℤ) ≠ 0) (hδA : T.HδB A)
    (hΔ : ∀ k, JW.Δ T.δ k ≠ 0) (s : CrossingLayout) (i : ℕ) (sign : Bool)
    (hi : TLCat.Adm s.prefixTree.colour s.a i ∧ TLCat.Adm i s.b s.terminal) :
    Frontier.denote (Morse.basis T hδ s.root s.swapped.colors)
      (kernel A s.colors (.crossing s.position sign) (s.state i)) =
    T.comp (T.eqH s.colorCast)
      (T.comp (T.Xab (if sign then A else A⁻¹) s.colors.sum s.prefixTree.width s.a s.b)
        (Morse.basis T hδ s.root s.colors (s.state i))) := by
  rw [kernel,s.rows_eq,FuseLocal.denote_collect,List.map_map]
  have h := congrArg (Frontier.denote (fun j => Morse.basis T hδ s.root s.swapped.colors (s.state j)))
    (exchangeKernel_filtered A s.prefixTree.colour s.a s.b s.terminal sign i).symm
  rw [exchangeKernel,FuseLocal.denote_collect,FuseLocal.denote_collect,List.map_map,List.map_map] at h
  change (((FuseLocal.integerCandidates s.prefixTree.colour s.b s.a s.terminal).map fun j =>
    exchange A s.prefixTree.colour s.a s.b s.terminal sign i j • Morse.basis T hδ s.root s.swapped.colors (s.state j)).sum) = _
  change ((FuseLocal.integerCandidates s.prefixTree.colour s.b s.a s.terminal).map fun j =>
    exchange A s.prefixTree.colour s.a s.b s.terminal sign i j • Morse.basis T hδ s.root s.swapped.colors (s.state j)).sum =
    ((List.range (s.prefixTree.colour+s.b+1)).map fun j =>
    exchange A s.prefixTree.colour s.a s.b s.terminal sign i j • Morse.basis T hδ s.root s.swapped.colors (s.state j)).sum at h
  rw [h,FuseLocal.list_range_sum]
  exact (s.native_matrix T D hδ A hA h4 hδA hΔ i sign hi).symm

end
end JonesRec.SkeinUV.Serial.CrossingLayout
#print axioms JonesRec.SkeinUV.Serial.CrossingLayout.runtime_rows_sound

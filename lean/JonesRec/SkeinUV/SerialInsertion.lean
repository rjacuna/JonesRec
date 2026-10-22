import JonesRec.SkeinUV.SerialWhole

/-! Constructed whole-tuple cup/cap contexts and their index updates. -/
namespace JonesRec.SkeinUV.Serial
open JonesRec.TLC FusionSequence
noncomputable section
universe u
variable {K : Type*} [Field K]

structure InsertionLayout where
  first : ℕ
  prefixEdges : List (ℕ × ℕ)
  suffixEdges : List (ℕ × ℕ)
  deriving DecidableEq

namespace InsertionLayout

def prefixTree (s : InsertionLayout) := ProductionTree.chain (.leaf s.first) s.prefixEdges
def sourceState (s : InsertionLayout) := s.prefixEdges.map Prod.snd ++ s.suffixEdges.map Prod.snd
def sourceColors (s : InsertionLayout) := s.first :: (s.prefixEdges.map Prod.fst ++ s.suffixEdges.map Prod.fst)
def targetState (s : InsertionLayout) (i : ℕ) :=
  s.prefixEdges.map Prod.snd ++ i::s.prefixTree.colour::s.suffixEdges.map Prod.snd
def targetColors (s : InsertionLayout) := s.first :: (s.prefixEdges.map Prod.fst ++ 1::1::s.suffixEdges.map Prod.fst)
def position (s : InsertionLayout) := s.prefixEdges.length+1

theorem insertion (s : InsertionLayout) (i : ℕ) :
    (s.sourceState.take (s.position-1)) ++ i::s.prefixTree.colour::s.sourceState.drop (s.position-1) = s.targetState i := by
  have ht : s.sourceState.take s.prefixEdges.length=s.prefixEdges.map Prod.snd := by
    simpa only [sourceState,List.length_map] using
      (List.take_append_length (l₁ := s.prefixEdges.map Prod.snd) (l₂ := s.suffixEdges.map Prod.snd))
  have hd : s.sourceState.drop s.prefixEdges.length=s.suffixEdges.map Prod.snd := by
    simpa only [sourceState,List.length_map] using
      (List.drop_append_length (l₁ := s.prefixEdges.map Prod.snd) (l₂ := s.suffixEdges.map Prod.snd))
  simpa only [position,Nat.add_sub_cancel,ht,hd,targetState]

theorem deletion (s : InsertionLayout) (i : ℕ) :
    (s.targetState i).take (s.position-1) ++ (s.targetState i).drop (s.position+1) = s.sourceState := by
  have ht : (s.targetState i).take s.prefixEdges.length = s.prefixEdges.map Prod.snd := by
    simpa only [targetState,List.length_map] using
      (List.take_append_length (l₁ := s.prefixEdges.map Prod.snd)
        (l₂ := i::s.prefixTree.colour::s.suffixEdges.map Prod.snd))
  have hd : (s.targetState i).drop (s.prefixEdges.length+2) = s.suffixEdges.map Prod.snd := by
    simpa only [targetState,List.length_map,List.drop_succ_cons,List.drop_zero] using
      (List.drop_length_add_append (l₁ := s.prefixEdges.map Prod.snd)
        (l₂ := i::s.prefixTree.colour::s.suffixEdges.map Prod.snd) 2)
  simpa only [position,Nat.add_sub_cancel,Nat.add_assoc,ht,hd,sourceState]

def sourceNative (T : TLCat.{u} K) (hδ : T.δ ≠ 0) (s : InsertionLayout) :=
  (Spine.ofEdges s.prefixTree.colour s.prefixTree.width s.suffixEdges).context T (s.prefixTree.eval T hδ)

def targetContext (T : TLCat.{u} K) (hδ : T.δ ≠ 0) (s : InsertionLayout) :
    T.Hom s.prefixTree.colour (s.prefixTree.colour+1+1) →ₗ[K]
      T.Hom (FusionSequence.Spine.finish s.prefixTree.colour s.suffixEdges)
        (FusionSequence.Spine.widthAfter (s.prefixTree.width+1+1) (s.suffixEdges.map Prod.fst)) :=
  ((Spine.ofEdges s.prefixTree.colour (s.prefixTree.width+1+1) s.suffixEdges).context T).comp
    (T.compL (T.wrn 1 (T.wrn 1 (s.prefixTree.eval T hδ))))

def targetNative (T : TLCat.{u} K) (hδ : T.δ ≠ 0) (s : InsertionLayout) (i : ℕ) :=
  s.targetContext T hδ (T.treeLeft s.prefixTree.colour 1 1 s.prefixTree.colour i)

theorem cup_rows_sound (T : TLCat.{u} K) (D : T.Dagger) (hδ : T.δ ≠ 0)
    (A : K) (hA : A ≠ 0) (h4 : A^(2:ℤ)-A^(-2:ℤ) ≠ 0) (hδA : T.HδB A)
    (hΔ : ∀ k, JW.Δ T.δ k ≠ 0) (s : InsertionLayout) :
    T.comp (Spine.liftMap T (T.cup s.prefixTree.width s.prefixTree.width) s.suffixEdges) (s.sourceNative T hδ) =
      ∑ i ∈ Finset.range (s.prefixTree.colour+1+1),
        Engine.recouple A 1 1 0 s.prefixTree.colour s.prefixTree.colour i • s.targetNative T hδ i := by
  rw [sourceNative,Spine.context_naturality,
    T.prefix_cup _ (s.prefixTree.eval_gen T hδ) (T.binaryTree_projected hδ s.prefixTree hΔ)]
  change s.targetContext T hδ (T.comp (T.cup s.prefixTree.colour s.prefixTree.colour)
    (T.f s.prefixTree.colour s.prefixTree.colour)) = _
  rw [T.cup_serial_local D hδ A hA h4 hδA hΔ,map_sum]
  simp only [map_smul,targetNative]

end InsertionLayout
end
end JonesRec.SkeinUV.Serial
#print axioms JonesRec.SkeinUV.Serial.InsertionLayout.cup_rows_sound

namespace JonesRec.SkeinUV.Serial.InsertionLayout
open JonesRec.TLC
noncomputable section
universe u
variable {K : Type*} [Field K]

theorem cap_rows_sound (T : TLCat.{u} K) (D : T.Dagger) (hδ : T.δ ≠ 0)
    (A : K) (hA : A ≠ 0) (h4 : A^(2:ℤ)-A^(-2:ℤ) ≠ 0) (hδA : T.HδB A)
    (hΔ : ∀ k, JW.Δ T.δ k ≠ 0) (s : InsertionLayout) (i : ℕ)
    (hi : TLCat.Adm s.prefixTree.colour 1 i ∧ TLCat.Adm i 1 s.prefixTree.colour) :
    T.comp (Spine.liftMap T (T.cap s.prefixTree.width s.prefixTree.width) s.suffixEdges)
      (s.targetNative T hδ i) =
      (Engine.recouple A s.prefixTree.colour 1 i 1 s.prefixTree.colour 0 * T.δ) • s.sourceNative T hδ := by
  change T.comp (Spine.liftMap T (T.cap s.prefixTree.width s.prefixTree.width) s.suffixEdges)
    ((Spine.ofEdges s.prefixTree.colour (s.prefixTree.width+1+1) s.suffixEdges).context T
      (T.comp (T.wr (T.wr (s.prefixTree.eval T hδ)))
        (T.treeLeft s.prefixTree.colour 1 1 s.prefixTree.colour i))) = _
  rw [Spine.context_naturality,← T.comp_assoc,
    T.cap_end_gen D (s.prefixTree.eval_gen T hδ),T.comp_assoc,
    T.cap_serial_local D hδ A hA h4 hδA hΔ _ i hi,T.comp_smul_right,
    T.binaryTree_projected hδ s.prefixTree hΔ,map_smul]
  rfl

theorem cap_nonreturning (T : TLCat.{u} K) (D : T.Dagger) (hδ : T.δ ≠ 0)
    (A : K) (hA : A ≠ 0) (h4 : A^(2:ℤ)-A^(-2:ℤ) ≠ 0) (hδA : T.HδB A)
    (hΔ : ∀ k, JW.Δ T.δ k ≠ 0) (s : InsertionLayout) (i y : ℕ)
    (hi : TLCat.Adm s.prefixTree.colour 1 i ∧ TLCat.Adm i 1 y) (hy : y ≠ s.prefixTree.colour) :
    T.comp (Spine.liftMap T (T.cap s.prefixTree.width s.prefixTree.width) s.suffixEdges)
      ((Spine.ofEdges y (s.prefixTree.width+1+1) s.suffixEdges).context T
        (T.comp (T.wr (T.wr (s.prefixTree.eval T hδ)))
          (T.treeLeft s.prefixTree.colour 1 1 y i))) = 0 := by
  rw [Spine.context_naturality,← T.comp_assoc,
    T.cap_end_gen D (s.prefixTree.eval_gen T hδ),T.comp_assoc,
    T.cap_serial_nonreturning D hδ A hA h4 hδA hΔ _ y i hi hy,T.comp_zero,map_zero]

end
end JonesRec.SkeinUV.Serial.InsertionLayout
#print axioms JonesRec.SkeinUV.Serial.InsertionLayout.cap_rows_sound
#print axioms JonesRec.SkeinUV.Serial.InsertionLayout.cap_nonreturning

import JonesRec.SkeinUV.AffineSerialSupport
import JonesRec.SkeinUV.FusionRecursion

namespace JonesRec.SkeinUV.Producer.Affine
open FuseLocal
noncomputable section

/-- Every branch of the complete recoupling recursion has the required new
block tree and external joining triangle. All old channels are overwritten. -/
theorem fusion_rows_preserve {K : Type*} [Field K]
    (coefficient : Label → Label → Label → Label → Label → Label → K)
    (u b y finish : Label) (steps : List (Label × Label))
    (join : admissible u b y=true)
    (spine : Chain y (steps.map Prod.fst) (steps.map Prod.snd) finish)
    (row : List Label × K)
    (member : row∈FusionRecursion.rows geometry.candidates coefficient u b y steps) :
    ∃ blockRoot, Chain b (steps.map Prod.fst) row.1 blockRoot ∧
      admissible u blockRoot finish=true := by
  induction steps generalizing b y row with
  | nil =>
    cases spine
    simp only [FusionRecursion.rows,List.mem_singleton] at member
    subst row
    exact ⟨b,.nil b,join⟩
  | cons edge steps ih =>
    rcases edge with ⟨c,z⟩
    cases spine with
    | cons hc tail =>
      simp only [FusionRecursion.rows,List.mem_flatMap,List.mem_map] at member
      obtain ⟨e,he,next,hn,rfl⟩ := member
      obtain ⟨hblock,hext⟩ := candidate_admissible b c u z e he
      have hnext : admissible u e z=true := by
        rw [← admissible_comm e u z]
        exact admissible_rotate u z e hext
      obtain ⟨root,hroot,hend⟩ := ih e z hnext tail next hn
      exact ⟨root,.cons hblock hroot,hend⟩

/-- Exactly the recoupling requests reached by this finite recursion. This
list does not supply coefficients or any claimed semantic equality. -/
def fusionQueries (u b y : Label) : List (Label × Label) → List (Syntax.Query Label)
  | [] => []
  | (c,z)::rest => (geometry.candidates b c u z).flatMap fun e =>
      .recouple u b y c z e :: fusionQueries u e z rest

def RecouplingSupported : Syntax.Query Label → Prop
  | .recouple a b i c d j => admissible a b i=true ∧ admissible c d i=true ∧
      admissible a d j=true ∧ admissible b c j=true
  | _ => False

/-- Support hypotheses for every scalar call are derived through all fusion
stages. No per-stage support trace or scalar equality is assumed. -/
theorem fusion_queries_supported (u b y finish : Label) (steps : List (Label × Label))
    (join : admissible u b y=true)
    (spine : Chain y (steps.map Prod.fst) (steps.map Prod.snd) finish) :
    ∀ q∈fusionQueries u b y steps, RecouplingSupported q := by
  induction steps generalizing b y with
  | nil => simp [fusionQueries]
  | cons edge steps ih =>
    rcases edge with ⟨c,z⟩
    cases spine with
    | cons hc tail =>
      intro q hq
      simp only [fusionQueries,List.mem_flatMap,List.mem_cons] at hq
      obtain ⟨e,he,hq⟩ := hq
      obtain ⟨hblock,hext⟩ := candidate_admissible b c u z e he
      have hnext : admissible u e z=true := by
        rw [← admissible_comm e u z]
        exact admissible_rotate u z e hext
      rcases hq with rfl | hq
      · exact ⟨join,admissible_rotate _ _ _ (admissible_rotate _ _ _ hc),hext,hblock⟩
      · exact ih e z hnext tail q hq

end
end JonesRec.SkeinUV.Producer.Affine
#print axioms JonesRec.SkeinUV.Producer.Affine.fusion_rows_preserve
#print axioms JonesRec.SkeinUV.Producer.Affine.fusion_queries_supported

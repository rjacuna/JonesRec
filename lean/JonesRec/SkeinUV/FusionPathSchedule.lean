import JonesRec.SkeinUV.FusionRecursion

namespace JonesRec.SkeinUV.Producer
open FuseLocal
noncomputable section
variable {C K : Type*} [DecidableEq C] [Field K]

theorem fusionStages_flatMap (g : Geometry C) (s : Scalars C K) (fallback : C)
    (block : List C) (outside : Key C) (stages : List ℕ)
    (xs : List α) (f : α → Paths C K) :
    fusionStages g s fallback block outside stages (xs.flatMap f)=
      xs.flatMap (fun x => fusionStages g s fallback block outside stages (f x)) := by
  induction stages generalizing xs f with
  | nil => rfl
  | cons n stages ih =>
    simpa only [fusionStages,expand,List.flatMap_assoc] using
      ih xs (fun x => expand (fusionRow g s fallback block outside n) (f x))

theorem fusionStages_scale (g : Geometry C) (s : Scalars C K) (fallback : C)
    (block : List C) (outside : Key C) (stages : List ℕ) (xs : Paths C K) (weight : K) :
    fusionStages g s fallback block outside stages
      (xs.map fun row => (row.1,weight*row.2))=
      (fusionStages g s fallback block outside stages xs).map fun row => (row.1,weight*row.2) := by
  induction stages generalizing xs with
  | nil => rfl
  | cons n stages ih =>
    simp only [fusionStages]
    rw [← ih]
    congr 1
    simp [expand,List.flatMap_map,List.map_flatMap,List.map_map,Function.comp_def,mul_assoc]

/-- The full in-place loop expands exactly the recursive rows, with the
processed prefix, untouched channels, and input coefficient all preserved. -/
theorem fusionStages_recursive (g : Geometry C) (s : Scalars C K)
    (fallback u b y : C) (steps : List (C × C))
    (before done : List C) (outside : Key C) (weight : K)
    (hlen : before.length=done.length+1)
    (hu : outside.1.getLastD fallback=u)
    (hz : outside.2.headD fallback=FusionRecursion.lastRoot y steps)
    (hb : (if done.length=0 then before.headD fallback
      else done.getD (done.length-1) fallback)=b) :
    fusionStages g s fallback (before++steps.map Prod.fst) outside
      (List.range' done.length steps.length) [(done++FusionRecursion.oldChannels y steps,weight)]=
    (FusionRecursion.rows g.candidates s.recouple u b y steps).map
      (fun row => (done++row.1,weight*row.2)) := by
  induction steps generalizing before done b y weight with
  | nil => simp [fusionStages,FusionRecursion.rows,FusionRecursion.oldChannels]
  | cons edge rest ih =>
    rcases edge with ⟨c,z⟩
    simp only [List.length_cons,List.range'_succ,fusionStages,expand,List.flatMap_cons,
      List.flatMap_nil,List.append_nil,List.map_cons,FusionRecursion.oldChannels]
    rw [fusionRow,FusionRecursion.cursor_parameters fallback u b y c z before done rest outside hlen hu hz hb]
    simp only [List.map_map,Function.comp_def]
    simp_rw [FusionRecursion.cursor_replace]
    rw [List.map_eq_flatMap (l := g.candidates b c u z)
      (f := fun e => ((done++[e])++FusionRecursion.oldChannels z rest,weight*s.recouple u b y c z e))]
    rw [fusionStages_flatMap]
    have heach : ∀ e, fusionStages g s fallback (before++c::rest.map Prod.fst) outside
        (List.range' (done.length+1) rest.length)
        [((done++[e])++FusionRecursion.oldChannels z rest,weight*s.recouple u b y c z e)] =
      (FusionRecursion.rows g.candidates s.recouple u e z rest).map
        (fun row => ((done++[e])++row.1,(weight*s.recouple u b y c z e)*row.2)) := by
      intro e
      have hn : (before++[c]).length=(done++[e]).length+1 := by simp [hlen]
      have hp : (if (done++[e]).length=0 then (before++[c]).headD fallback
          else (done++[e]).getD ((done++[e]).length-1) fallback)=e := by
        simp [List.length_append]
      simpa only [List.length_append,List.length_singleton,List.append_assoc,List.singleton_append] using
        ih e z (before++[c]) (done++[e]) (weight*s.recouple u b y c z e) hn hz hp
    simp_rw [heach]
    simp [FusionRecursion.rows,List.map_flatMap,List.map_map,Function.comp_def,List.append_assoc,mul_assoc]

end
end JonesRec.SkeinUV.Producer
#print axioms JonesRec.SkeinUV.Producer.fusionStages_recursive

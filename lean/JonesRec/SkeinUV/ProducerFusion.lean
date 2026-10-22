import JonesRec.SkeinUV.ProducerNative

namespace JonesRec.SkeinUV.Producer
open FusionSequence FuseLocal
noncomputable section
variable {C K : Type*} [DecidableEq C] [Field K]

theorem collect_fusionStages (g : Geometry C) (s : Scalars C K) (fallback : C)
    (block : List C) (outside : Key C) (stages : List ℕ) (paths : Paths C K) :
    Frontier.collect (fusionStages g s fallback block outside stages paths)=
      sequenceMap (stages.map (stageKernel fallback block outside g.candidates s.recouple))
        (Frontier.collect paths) := by
  induction stages generalizing paths with
  | nil => rfl
  | cons stage stages ih =>
    simp only [fusionStages,List.map_cons,sequenceMap_cons]
    rw [ih]
    have he := Frontier.expand_correct (fusionRow g s fallback block outside stage) paths
    change Frontier.collect (expand _ paths)=_ at he
    rw [he]
    rfl

theorem collect_mapState {S T : Type*} (f : S → T) (rows : List (S×K)) :
    Frontier.collect (rows.map fun row => (f row.1,row.2))=Finsupp.mapDomain f (Frontier.collect rows) := by
  induction rows with
  | nil => simp
  | cons row rows ih => simp [Frontier.collect_cons,ih,Finsupp.mapDomain_add]

/-- Packing, all fusion stages and unpacking are the literal `fuseLocal`
linear map. Duplicate paths are accumulated rather than assumed absent. -/
theorem fuse_collect (g : Geometry C) (s : Scalars C K) (colors : List C)
    (p n : ℕ) (paths : Paths C K)
    (hblock : ((colors.drop p).take n).length=n) :
    Frontier.collect (fuse g s colors p n paths)=
      fuseLocal g.zero colors p n g.candidates s.recouple (Frontier.collect paths) := by
  rw [fuseLocal_correspondence]
  let block := (colors.drop p).take n
  let L : (List C →₀ K) →ₗ[K] (List C →₀ K) :=
    (Finsupp.lmapDomain K K join).comp
      ((direct (fun outside => groupMap (colors.headD g.zero) block outside g.candidates s.recouple)).comp
        (Finsupp.lmapDomain K K (split (p-1) (n-1))))
  change Frontier.collect (fuse g s colors p n paths)=L (Frontier.collect paths)
  induction paths with
  | nil => simp [fuse]
  | cons row rows ih =>
    simp only [fuse,List.flatMap_cons,Frontier.collect_append,Frontier.collect_cons,map_add] at *
    rw [ih]
    congr 1
    rw [collect_mapState (fun inner => join ((split (p-1) (n-1) row.1).1,inner)),collect_fusionStages]
    simp only [Frontier.collect_cons,Frontier.collect_nil,add_zero]
    change Finsupp.mapDomain (fun inner => join ((split (p-1) (n-1) row.1).1,inner))
      (sequenceMap ((List.range (n-1)).map
        (stageKernel (colors.headD g.zero) block (split (p-1) (n-1) row.1).1 g.candidates s.recouple))
        (Finsupp.single (split (p-1) (n-1) row.1).2 row.2)) = _
    have hlen : block.length=n := hblock
    simp only [L,LinearMap.comp_apply,Finsupp.lmapDomain_apply,Finsupp.mapDomain_single,
      direct,Finsupp.linearCombination_single,embed,groupMap,hlen]
    rw [Finsupp.mapDomain_smul, ← Finsupp.mapDomain_comp]
    rw [← Finsupp.smul_single_one (split (p-1) (n-1) row.1).2 row.2, map_smul]
    simp only [Finsupp.mapDomain_smul, Function.comp_def]

end
end JonesRec.SkeinUV.Producer
#print axioms JonesRec.SkeinUV.Producer.fuse_collect

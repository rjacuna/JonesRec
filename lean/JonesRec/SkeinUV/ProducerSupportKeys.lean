import JonesRec.SkeinUV.ColourTransport

namespace JonesRec.SkeinUV.Producer
open FuseLocal
noncomputable section
variable {C R S : Type*} [DecidableEq C] [CommRing R] [CommRing S]

def zeroScalars (C : Type*) : Scalars C ℚ :=
  ⟨fun _ _ _ _ _ _ => 0,fun _ _ _ _ => 0,fun _ => 0,fun _ _ _ _ => 0,fun _ => 0,fun _ => 0⟩

theorem serialRows_keys (g : Geometry C) (s : Scalars C R) (t : Scalars C S)
    (colors state : List C) (event : Morse.Event) :
    (serialRows g s colors state event).map Prod.fst=(serialRows g t colors state event).map Prod.fst := by
  cases event with
  | crossing k sign => simp only [serialRows]; split_ifs <;> simp [List.map_map,Function.comp_def]
  | cup p => simp only [serialRows]; split_ifs <;> simp [List.map_map,Function.comp_def]
  | cap p => simp only [serialRows]; split_ifs <;> simp [List.map_map,Function.comp_def]
  | block _ _ => rfl

theorem expand_keys {f : List C → Paths C R} {g : List C → Paths C S}
    {xs : Paths C R} {ys : Paths C S}
    (hk : ∀ k, (f k).map Prod.fst=(g k).map Prod.fst)
    (hxy : xs.map Prod.fst=ys.map Prod.fst) :
    (expand f xs).map Prod.fst=(expand g ys).map Prod.fst := by
  simp only [expand,List.map_flatMap,List.map_map,Function.comp_def]
  simp_rw [hk]
  have h := congrArg (fun keys => keys.flatMap (fun k => (g k).map Prod.fst)) hxy
  simpa only [List.flatMap_map,Function.comp_def,List.map_map] using h

theorem serial_keys (g : Geometry C) (s : Scalars C R) (t : Scalars C S)
    (colors : List C) (events : List Morse.Event) (xs : Paths C R) (ys : Paths C S)
    (hxy : xs.map Prod.fst=ys.map Prod.fst) :
    (serial g s colors events xs).1=(serial g t colors events ys).1 ∧
    (serial g s colors events xs).2.map Prod.fst=(serial g t colors events ys).2.map Prod.fst := by
  induction events generalizing colors xs ys with
  | nil => exact ⟨rfl,hxy⟩
  | cons e es ih => exact ih _ _ _ (expand_keys (fun k => serialRows_keys g s t colors k e) hxy)

theorem fusionRow_keys (g : Geometry C) (s : Scalars C R) (t : Scalars C S)
    (fallback : C) (block : List C) (outside : Key C) (stage : ℕ) (state : List C) :
    (fusionRow g s fallback block outside stage state).map Prod.fst=
      (fusionRow g t fallback block outside stage state).map Prod.fst := by
  simp [fusionRow,List.map_map,Function.comp_def]

theorem fusionStages_keys (g : Geometry C) (s : Scalars C R) (t : Scalars C S)
    (fallback : C) (block : List C) (outside : Key C) (stages : List ℕ)
    (xs : Paths C R) (ys : Paths C S) (hxy : xs.map Prod.fst=ys.map Prod.fst) :
    (fusionStages g s fallback block outside stages xs).map Prod.fst=
      (fusionStages g t fallback block outside stages ys).map Prod.fst := by
  induction stages generalizing xs ys with
  | nil => exact hxy
  | cons n ns ih => exact ih _ _ (expand_keys (fun k => fusionRow_keys g s t fallback block outside n k) hxy)

theorem fuse_keys (g : Geometry C) (s : Scalars C R) (t : Scalars C S)
    (colors : List C) (p n : ℕ) (xs : Paths C R) (ys : Paths C S)
    (hxy : xs.map Prod.fst=ys.map Prod.fst) :
    (fuse g s colors p n xs).map Prod.fst=(fuse g t colors p n ys).map Prod.fst := by
  let branchR := fun state =>
    (fusionStages g s (colors.headD g.zero) ((colors.drop p).take n) (split (p-1) (n-1) state).1
      (List.range (n-1)) [((split (p-1) (n-1) state).2,(1:R))]).map
        (fun row => (join ((split (p-1) (n-1) state).1,row.1),row.2))
  let branchS := fun state =>
    (fusionStages g t (colors.headD g.zero) ((colors.drop p).take n) (split (p-1) (n-1) state).1
      (List.range (n-1)) [((split (p-1) (n-1) state).2,(1:S))]).map
        (fun row => (join ((split (p-1) (n-1) state).1,row.1),row.2))
  have hsR (row : List C × R) :
      ((fusionStages g s (colors.headD g.zero) ((colors.drop p).take n) (split (p-1) (n-1) row.1).1
        (List.range (n-1)) [((split (p-1) (n-1) row.1).2,row.2)]).map
          (fun dest => (join ((split (p-1) (n-1) row.1).1,dest.1),dest.2))).map Prod.fst=
        (branchR row.1).map Prod.fst := by
    have h := fusionStages_keys g s s (colors.headD g.zero) ((colors.drop p).take n)
      (split (p-1) (n-1) row.1).1 (List.range (n-1))
      [((split (p-1) (n-1) row.1).2,row.2)] [((split (p-1) (n-1) row.1).2,1)] rfl
    simpa only [branchR,List.map_map,Function.comp_def] using congrArg
      (List.map (fun state => join ((split (p-1) (n-1) row.1).1,state))) h
  have hsS (row : List C × S) :
      ((fusionStages g t (colors.headD g.zero) ((colors.drop p).take n) (split (p-1) (n-1) row.1).1
        (List.range (n-1)) [((split (p-1) (n-1) row.1).2,row.2)]).map
          (fun dest => (join ((split (p-1) (n-1) row.1).1,dest.1),dest.2))).map Prod.fst=
        (branchS row.1).map Prod.fst := by
    have h := fusionStages_keys g t t (colors.headD g.zero) ((colors.drop p).take n)
      (split (p-1) (n-1) row.1).1 (List.range (n-1))
      [((split (p-1) (n-1) row.1).2,row.2)] [((split (p-1) (n-1) row.1).2,1)] rfl
    simpa only [branchS,List.map_map,Function.comp_def] using congrArg
      (List.map (fun state => join ((split (p-1) (n-1) row.1).1,state))) h
  have hbranch (state : List C) : (branchR state).map Prod.fst=(branchS state).map Prod.fst := by
    have h := fusionStages_keys g s t (colors.headD g.zero) ((colors.drop p).take n)
      (split (p-1) (n-1) state).1 (List.range (n-1))
      [((split (p-1) (n-1) state).2,1)] [((split (p-1) (n-1) state).2,1)] rfl
    simpa only [branchR,branchS,List.map_map,Function.comp_def] using congrArg
      (List.map (fun key => join ((split (p-1) (n-1) state).1,key))) h
  simp only [fuse,List.map_flatMap]
  simp_rw [hsR,hsS,hbranch]
  simpa only [List.flatMap_map,Function.comp_def] using congrArg
    (fun keys => keys.flatMap (fun key => (branchS key).map Prod.fst)) hxy

end
end JonesRec.SkeinUV.Producer
#print axioms JonesRec.SkeinUV.Producer.fuse_keys

import JonesRec.SkeinUV.AffineMomentTransport

namespace JonesRec.SkeinUV.Producer
noncomputable section
variable {C K : Type*} [DecidableEq C] [Field K]
theorem fuse_permutation (g : Geometry C) (s : Scalars C K) (cs : List C) (p n : ℕ)
    {xs ys : Paths C K} (h : xs.Perm ys) :
    (fuse g s cs p n xs).Perm (fuse g s cs p n ys) := h.flatMap_right _
end
end JonesRec.SkeinUV.Producer

namespace JonesRec.SkeinUV.Producer.Affine
noncomputable section
variable {K : Type*} [Field K]

/-- Complete affine-to-integer control-flow transport: both accepted serial
programs, exhaustive fusion, duplicate paths and the final diagonal pairing.
The scalar argument is uniformly arbitrary; its interpretation is independent
of, and cannot substitute for, this channel-completeness theorem. -/
theorem columns_transport (left right : List Morse.Event) (cs : List Label)
    (hl : boundary [colour,colour] left=some cs)
    (hr : boundary [colour,colour] right=some cs)
    (position count moments : ℕ) (framing : ℤ)
    (shape : 1≤position ∧ 1≤count ∧ position+count≤cs.length) :
    ∃ B : ℤ, ∀ bv≥B, ∃ low : ℤ, ∀ av≥low, ∀ t : Scalars ℕ K,
      Producer.columns geometry (lifted av bv t) [colour,colour] left right root position count framing moments=
        Producer.columns nativeGeometry t ([colour,colour].map (fun l => AffineRacah.natAt l av bv))
          left right (AffineRacah.natAt root av bv) position count framing moments := by
  let sl := Producer.serial geometry (Producer.zeroScalars Label) [colour,colour] left [([root],1)]
  let sr := Producer.serial geometry (Producer.zeroScalars Label) [colour,colour] right [([root],1)]
  let fl := Producer.fuse geometry (Producer.zeroScalars Label) cs position count sl.2
  let fr := Producer.fuse geometry (Producer.zeroScalars Label) cs position count sr.2
  have vsl := initial_serial_support (Producer.zeroScalars Label) left cs hl
  have vsr := initial_serial_support (Producer.zeroScalars Label) right cs hr
  have hkl : ∀ ns∈sl.2.map Prod.fst, Valid root cs ns := by
    intro ns hn
    obtain ⟨row,hrow,rfl⟩ := List.mem_map.mp hn
    exact vsl.2.2 row hrow
  have hkr : ∀ ns∈sr.2.map Prod.fst, Valid root cs ns := by
    intro ns hn
    obtain ⟨row,hrow,rfl⟩ := List.mem_map.mp hn
    exact vsr.2.2 row hrow
  have hnon : ∀ ns∈(fl++fr).map Prod.fst, ∀ l∈ns, l.LexNonnegative := by
    intro ns hn
    obtain ⟨row,hrow,rfl⟩ := List.mem_map.mp hn
    rcases List.mem_append.mp hrow with hrow | hrow
    · exact fuse_frontier_nonnegative _ root cs position count sl.2 vsl.2.2 shape row hrow
    · exact fuse_frontier_nonnegative _ root cs position count sr.2 vsr.2.2 shape row hrow
  have hinit : ∀ ns∈[[root]], Valid root [colour,colour] ns := by
    intro ns hn
    simp only [List.mem_singleton] at hn
    subst ns
    exact initial_support
  obtain ⟨B,hB⟩ := chamber_and _ _
    (chamber_and _ _
      (serial_transport (K := K) left [[root]] hl hinit initial_budget)
      (serial_transport (K := K) right [[root]] hr hinit initial_budget))
    (chamber_and _ _
      (chamber_and _ _
        (fuse_transport (K := K) root cs position count (sl.2.map Prod.fst) hkl vsl.2.1 shape)
        (fuse_transport (K := K) root cs position count (sr.2.map Prod.fst) hkr vsr.2.1 shape))
      (moment_transport (K := K) cs position count ((fl++fr).map Prod.fst) hnon))
  refine ⟨B,fun bv hb => ?_⟩
  obtain ⟨low,hlow⟩ := hB bv hb
  refine ⟨low,fun av ha t => ?_⟩
  let sal := Producer.serial geometry (lifted av bv t) [colour,colour] left [([root],1)]
  let sar := Producer.serial geometry (lifted av bv t) [colour,colour] right [([root],1)]
  have hsal := initial_serial_support (lifted av bv t) left cs hl
  have hsar := initial_serial_support (lifted av bv t) right cs hr
  have keyL : sal.2.map Prod.fst=sl.2.map Prod.fst :=
    (Producer.serial_keys geometry (lifted av bv t) (Producer.zeroScalars Label) _ left _ _ rfl).2
  have keyR : sar.2.map Prod.fst=sr.2.map Prod.fst :=
    (Producer.serial_keys geometry (lifted av bv t) (Producer.zeroScalars Label) _ right _ _ rfl).2
  have hinL : ∀ row∈sal.2, row.1∈sl.2.map Prod.fst := by
    intro row hrow
    rw [← keyL]
    exact List.mem_map.mpr ⟨row,hrow,rfl⟩
  have hinR : ∀ row∈sar.2, row.1∈sr.2.map Prod.fst := by
    intro row hrow
    rw [← keyR]
    exact List.mem_map.mpr ⟨row,hrow,rfl⟩
  have hi : ∀ row∈([([root],(1:K))] : Paths Label K), row.1∈[[root]] := by simp
  obtain ⟨hbl,hpl⟩ := (hlow av ha).1.1 t _ hi
  obtain ⟨hbr,hpr⟩ := (hlow av ha).1.2 t _ hi
  have hfl := (hlow av ha).2.1.1 t sal.2 hinL
  have hfr := (hlow av ha).2.1.2 t sar.2 hinR
  have inclL : ∀ row∈Producer.fuse geometry (lifted av bv t) cs position count sal.2,
      row.1∈(fl++fr).map Prod.fst := by
    intro row hrow
    apply List.mem_map.mpr
    have hkeys := Producer.fuse_keys geometry (lifted av bv t) (Producer.zeroScalars Label) cs position count sal.2 sl.2 keyL
    have hm : row.1∈fl.map Prod.fst := hkeys ▸ List.mem_map.mpr ⟨row,hrow,rfl⟩
    obtain ⟨old,ho,he⟩ := List.mem_map.mp hm
    exact ⟨old,List.mem_append_left _ ho,he⟩
  have inclR : ∀ row∈Producer.fuse geometry (lifted av bv t) cs position count sar.2,
      row.1∈(fl++fr).map Prod.fst := by
    intro row hrow
    apply List.mem_map.mpr
    have hkeys := Producer.fuse_keys geometry (lifted av bv t) (Producer.zeroScalars Label) cs position count sar.2 sr.2 keyR
    have hm : row.1∈fr.map Prod.fst := hkeys ▸ List.mem_map.mpr ⟨row,hrow,rfl⟩
    obtain ⟨old,ho,he⟩ := List.mem_map.mp hm
    exact ⟨old,List.mem_append_right _ ho,he⟩
  simp only [integerPaths,List.map_cons,List.map_nil] at hpl hpr hbl hbr
  unfold Producer.columns
  change (List.range moments).map (fun power => Producer.moment geometry (lifted av bv t) sal.1 position count
    (Producer.fuse geometry (lifted av bv t) sal.1 position count sal.2)
    (Producer.fuse geometry (lifted av bv t) sar.1 position count sar.2) framing power)=_
  dsimp only
  simp only [List.map_cons,List.map_nil]
  rw [hsal.1,hsar.1,hbl,hbr]
  apply List.map_congr_left
  intro power _
  rw [(hlow av ha).2.2 t _ _ framing power inclL inclR]
  exact Producer.moment_permutation nativeGeometry t _ position count _ _ _ _
    (hfl.trans (Producer.fuse_permutation nativeGeometry t _ position count hpl))
    (hfr.trans (Producer.fuse_permutation nativeGeometry t _ position count hpr)) framing power

end
end JonesRec.SkeinUV.Producer.Affine
#print axioms JonesRec.SkeinUV.Producer.Affine.columns_transport

import JonesRec.SkeinUV.FusionLayoutSchedule
import JonesRec.SkeinUV.AffineSerialTransport

namespace JonesRec.SkeinUV.FusionLayout
variable {C D : Type*}
@[simp] theorem firstChannel_map (f : C → D) (ps : List (C × C)) (terminal : C) :
    firstChannel (ps.map fun p => (f p.1,f p.2)) (f terminal)=f (firstChannel ps terminal) := by
  cases ps <;> rfl
@[simp] theorem shifted_map (f : C → D) (ps : List (C × C)) (terminal : C) :
    shifted (ps.map fun p => (f p.1,f p.2)) (f terminal)=
      (shifted ps terminal).map fun p => (f p.1,f p.2) := by
  induction ps with
  | nil => rfl
  | cons p ps ih => cases p; simp only [List.map_cons,shifted,firstChannel_map,ih]
end JonesRec.SkeinUV.FusionLayout

namespace JonesRec.SkeinUV.Producer.Affine
open FusionLayout
noncomputable section
variable {K : Type*} [Field K]

/-- Every complete fusion stage is transported using the support inherited
from the serial output. All channels are enumerated; there is no path cap. -/
theorem fuse_layout_transport (root : Label) (s : FusionLayout Label)
    (valid : Valid root s.colors s.state) (budget : variableCount s.colors≤2) :
    ∃ B : ℤ, ∀ bv≥B, ∃ low : ℤ, ∀ av≥low,
      ∀ (t : Scalars ℕ K) (weight : K),
      (integerPaths av bv (Producer.fuse geometry (lifted av bv t) s.colors s.position s.size [(s.state,weight)])).Perm
        (Producer.fuse nativeGeometry t ((s.map (fun l => AffineRacah.natAt l av bv)).colors)
          s.position s.size [((s.map (fun l => AffineRacah.natAt l av bv)).state,weight)]) := by
  obtain ⟨u,hpre,hjoin,hspine,_⟩ := layout_spine root s valid
  have hu := hpre.getLastD
  have hb : variableCount (u::s.blockFirst::(shifted s.block s.terminal).map Prod.fst)≤2 := by
    have hh := hpre.variableCount (s.blockFirst::s.block.map Prod.fst++s.suffix.map Prod.fst)
    have hfull : variableCount (s.first::s.pre.map Prod.fst++s.blockFirst::s.block.map Prod.fst++s.suffix.map Prod.fst)≤2 := by
      simpa only [colors,List.append_assoc,List.cons_append] using budget
    rw [shifted_first]
    unfold variableCount at *
    simp only [List.countP_cons,List.countP_append,List.cons_append] at *
    omega
  obtain ⟨B,hB⟩ := fusion_rows_transport (K := K) u s.blockFirst (firstChannel s.block s.terminal)
    s.terminal (shifted s.block s.terminal) hjoin hspine hb
  refine ⟨B,fun bv hbv => ?_⟩
  obtain ⟨low,hlow⟩ := hB bv hbv
  refine ⟨low,fun av hav t weight => ?_⟩
  let f := fun l => AffineRacah.natAt l av bv
  have hp := (hlow av hav t.recouple).map (fun row =>
    ((s.pre.map Prod.snd).map f++row.1++f s.terminal::(s.suffix.map Prod.snd).map f,weight*row.2))
  rw [Producer.fuse_layout]
  have he := Producer.fuse_layout nativeGeometry t (s.map f) weight
  simp only [map_position,map_size] at he
  rw [he]
  have hget : (List.map (fun x : Label × Label => f x.2) s.pre).getLastD (f s.first)=f u := by
    have hh : ((s.pre.map Prod.snd).map f).getLastD (f s.first)=f u := by
      rw [List.getLastD_map,hu]
    simpa only [List.map_map,Function.comp_def] using hh
  have hfc := firstChannel_map f s.block s.terminal
  have hshift := shifted_map f s.block s.terminal
  dsimp only [f] at hfc hshift hget
  simp only [integerPaths,List.map_map,Function.comp_def,List.map_append,List.map_cons,
    FusionLayout.map,integerCoefficient,lifted,Producer.liftScalars,integerSteps,
    List.getLastD_map,firstChannel_map,shifted_map,hu,nativeGeometry,hget,f,integerCoefficient,hfc,hshift] at hp ⊢
  convert hp using 1
  rfl

/-- A valid full tuple supplies its own fusion layout; callers supply only
the accepted position/count bounds, never local index-update witnesses. -/
theorem fuse_single_transport (root : Label) (cs ns : List Label) (position count : ℕ)
    (valid : Valid root cs ns) (budget : variableCount cs≤2)
    (shape : 1≤position ∧ 1≤count ∧ position+count≤cs.length) :
    ∃ B : ℤ, ∀ bv≥B, ∃ low : ℤ, ∀ av≥low,
      ∀ (t : Scalars ℕ K) (weight : K),
      (integerPaths av bv (Producer.fuse geometry (lifted av bv t) cs position count [(ns,weight)])).Perm
        (Producer.fuse nativeGeometry t (cs.map (fun l => AffineRacah.natAt l av bv))
          position count [(ns.map (fun l => AffineRacah.natAt l av bv),weight)]) := by
  have hlen : ns.length+1=cs.length := by
    cases valid with
    | empty => simp at shape; omega
    | cons _ chain => simpa using congrArg Nat.succ chain.length.symm
  obtain ⟨s,hc,hn,hp,hs⟩ := FusionLayout.exists_of_lengths cs ns position count shape.1 shape.2.1 shape.2.2 hlen
  have hv : Valid root s.colors s.state := by simpa [hc,hn] using valid
  have hb : variableCount s.colors≤2 := by simpa [hc] using budget
  simpa only [map_colors,map_state,hc,hn,hp,hs] using fuse_layout_transport (K := K) root s hv hb

/-- Finite whole-frontier fusion, including all input contributions. -/
theorem fuse_transport (root : Label) (cs : List Label) (position count : ℕ)
    (keys : List (List Label)) (valid : ∀ ns∈keys, Valid root cs ns)
    (budget : variableCount cs≤2) (shape : 1≤position ∧ 1≤count ∧ position+count≤cs.length) :
    ∃ B : ℤ, ∀ bv≥B, ∃ low : ℤ, ∀ av≥low,
      ∀ (t : Scalars ℕ K) (paths : Paths Label K),
        (∀ row∈paths, row.1∈keys) →
        (integerPaths av bv (Producer.fuse geometry (lifted av bv t) cs position count paths)).Perm
          (Producer.fuse nativeGeometry t (cs.map (fun l => AffineRacah.natAt l av bv)) position count
            (integerPaths av bv paths)) := by
  obtain ⟨B,hB⟩ := chamber_forall_list keys _ (fun ns h =>
    fuse_single_transport (K := K) root cs ns position count (valid ns h) budget shape)
  refine ⟨B,fun bv hb => ?_⟩
  obtain ⟨low,hlow⟩ := hB bv hb
  refine ⟨low,fun av ha t paths hpaths => ?_⟩
  have hp := List.Perm.flatMap_left paths (fun row hr => hlow av ha row.1 (hpaths row hr) t row.2)
  simpa only [Producer.fuse,integerPaths,List.map_flatMap,List.flatMap_map,
    List.flatMap_cons,List.flatMap_nil,List.append_nil,Function.comp_def] using hp

end
end JonesRec.SkeinUV.Producer.Affine
#print axioms JonesRec.SkeinUV.Producer.Affine.fuse_transport

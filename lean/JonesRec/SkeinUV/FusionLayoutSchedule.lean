import JonesRec.SkeinUV.AffineFusionLayout

namespace JonesRec.SkeinUV.FusionLayout
variable {C : Type*}

@[simp] theorem split_state (s : FusionLayout C) :
    FuseLocal.split (s.position-1) (s.size-1) s.state=
      ((s.pre.map Prod.snd,s.terminal::s.suffix.map Prod.snd),s.block.map Prod.snd) := by
  simp [FuseLocal.split,state,position,size,List.drop_append,
    show s.pre.length+s.block.length-s.pre.length=s.block.length by omega,
    List.drop_eq_nil_of_le (show (s.pre.map Prod.snd).length≤s.pre.length+s.block.length by simp only [List.length_map]; omega)]

@[simp] theorem block_slice (s : FusionLayout C) :
    (s.colors.drop s.position).take s.size=s.blockFirst::s.block.map Prod.fst := by
  simp [colors,position,size]

end JonesRec.SkeinUV.FusionLayout

namespace JonesRec.SkeinUV.Producer
open FuseLocal FusionLayout
noncomputable section
variable {C K : Type*} [DecidableEq C] [Field K]

/-- Exact runtime packing, all in-place stages, and unpacking of one input
row. No separately supplied local contexts occur in this statement. -/
theorem fuse_layout (g : Geometry C) (scalars : Scalars C K) (s : FusionLayout C) (weight : K) :
    fuse g scalars s.colors s.position s.size [(s.state,weight)]=
      (FusionRecursion.rows g.candidates scalars.recouple
        ((s.pre.map Prod.snd).getLastD s.first) s.blockFirst
        (firstChannel s.block s.terminal) (shifted s.block s.terminal)).map fun row =>
          (s.pre.map Prod.snd++row.1++s.terminal::s.suffix.map Prod.snd,weight*row.2) := by
  simp only [fuse,List.flatMap_cons,List.flatMap_nil,List.append_nil,
    FusionLayout.split_state,FusionLayout.head_color,FusionLayout.block_slice]
  have h := fusionStages_recursive g scalars s.first ((s.pre.map Prod.snd).getLastD s.first)
    s.blockFirst (firstChannel s.block s.terminal) (shifted s.block s.terminal)
    [s.blockFirst] [] (s.pre.map Prod.snd,s.terminal::s.suffix.map Prod.snd) weight
    (by simp) rfl (by simp) (by simp)
  simp only [List.length_nil,List.nil_append,shifted_first,shifted_length,
    shifted_oldChannels,List.singleton_append,List.range'_zero] at h
  simp only [size,Nat.add_sub_cancel]
  rw [List.range_eq_range',h]
  simp [List.map_map,Function.comp_def,join,List.append_assoc]

end
end JonesRec.SkeinUV.Producer
#print axioms JonesRec.SkeinUV.Producer.fuse_layout

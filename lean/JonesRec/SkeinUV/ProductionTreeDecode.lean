import JonesRec.SkeinUV.ProductionTree

namespace JonesRec.SkeinUV.ProductionTree
open JonesRec.TLC

private theorem zip_projections (xs : List (ℕ × ℕ)) :
    (xs.map Prod.fst).zip (xs.map Prod.snd)=xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simpa using congrArg (List.cons x) ih

/-- The concrete tuple decoder recovers every fully specified fused tree. -/
theorem FusedState.decode_self (s : FusedState) :
    decode s.colors s.channels s.position s.blockSize=some s := by
  rcases s with ⟨first,pre,b,block,terminal,post⟩
  let s : FusedState := ⟨first,pre,b,block,terminal,post⟩
  have hi : s.position+s.blockSize-2=pre.length+block.length := by
    dsimp [s,FusedState.position,FusedState.blockSize]; omega
  have h0 : s.colors[0]?=some first := by simp [s,FusedState.colors]
  have hb : s.colors[s.position]?=some b := by
    simp [s,FusedState.colors,FusedState.position,List.getElem?_append]
  have ht : s.channels[s.position+s.blockSize-2]?=some terminal := by
    rw [hi]
    simp [s,FusedState.channels,List.getElem?_append,
      show ¬pre.length+block.length<pre.length by omega]
  have hp : ((s.colors.drop 1).take (s.position-1)).zip (s.channels.take (s.position-1))=pre := by
    simp [s,FusedState.colors,FusedState.channels,FusedState.position,zip_projections]
  have hm : ((s.colors.drop (s.position+1)).take (s.blockSize-1)).zip
      ((s.channels.drop (s.position-1)).take (s.blockSize-1))=block := by
    simp [s,FusedState.colors,FusedState.channels,FusedState.position,FusedState.blockSize,
      List.drop_append,zip_projections,
      List.drop_eq_nil_of_le (show (pre.map Prod.fst).length≤pre.length+1 by simp only [List.length_map]; omega)]
  have hs : (s.colors.drop (s.position+s.blockSize)).zip
      (s.channels.drop (s.position+s.blockSize-1))=post := by
    have hi1 : s.position+s.blockSize=pre.length+block.length+2 := by
      dsimp [s,FusedState.position,FusedState.blockSize]; omega
    have hi2 : s.position+s.blockSize-1=pre.length+block.length+1 := by
      dsimp [s,FusedState.position,FusedState.blockSize]; omega
    rw [hi2,hi1]
    simp [s,FusedState.colors,FusedState.channels,List.drop_append,zip_projections,
      List.drop_eq_nil_of_le (show (pre.map Prod.fst).length≤pre.length+block.length+1 by simp only [List.length_map]; omega),
      List.drop_eq_nil_of_le (show (pre.map Prod.snd).length≤pre.length+block.length+1 by simp only [List.length_map]; omega),
      List.drop_eq_nil_of_le (show (block.map Prod.snd).length≤block.length+1 by simp),
      show pre.length+block.length+1-pre.length=block.length+1 by omega]
  change decode s.colors s.channels s.position s.blockSize=some s
  unfold decode
  rw [if_neg (by simp [s,FusedState.position,FusedState.blockSize]),h0,hb,ht]
  dsimp only
  rw [hp,hm,hs]
  simp [s]

end JonesRec.SkeinUV.ProductionTree
#print axioms JonesRec.SkeinUV.ProductionTree.FusedState.decode_self

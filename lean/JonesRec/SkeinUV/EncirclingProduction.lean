import JonesRec.SkeinUV.EncirclingTrees

/-! Locate the selected production block in its actual fused tree and bind the
integer native meridian eigenvalue to the affine runtime scalar. -/
namespace JonesRec.SkeinUV.ProductionTree
open JonesRec.TLC

/-- Forget only the internal colors, retaining the complete ordered tree shape. -/
def shapeOf : BinaryFusionTree → FusionShape
  | .leaf n => .leaf n
  | .join _ l r => .node (shapeOf l) (shapeOf r)

def labelsOf : (t : BinaryFusionTree) → (shapeOf t).Labels
  | .leaf _ => ()
  | .join z l r => (z,labelsOf l,labelsOf r)

@[simp] theorem shapeOf_colour (t : BinaryFusionTree) : (shapeOf t).colour (labelsOf t)=t.colour := by
  cases t <;> rfl
@[simp] theorem shapeOf_width (t : BinaryFusionTree) : (shapeOf t).width=t.width := by
  induction t with
  | leaf => rfl
  | join z l r il ir => simp [shapeOf,FusionShape.width,BinaryFusionTree.width,il,ir]

def selectedTree : BinaryFusionTree → List Bool → Option ℕ
  | t, [] => some t.colour
  | .leaf _, _::_ => none
  | .join _ l _, false::p => selectedTree l p
  | .join _ _ r, true::p => selectedTree r p

theorem selected_shape (t : BinaryFusionTree) (p : List Bool) :
    (shapeOf t).selected (labelsOf t) p=selectedTree t p := by
  induction p generalizing t with
  | nil => simp [FusionShape.selected,selectedTree]
  | cons b p ih => cases t <;> cases b <;> simp [shapeOf,labelsOf,FusionShape.selected,selectedTree,ih]

theorem chain_selected (t : BinaryFusionTree) (steps : List (ℕ×ℕ)) (p : List Bool) :
    selectedTree (chain t steps) (List.replicate steps.length false ++ p)=selectedTree t p := by
  induction steps generalizing t p with
  | nil => simp [chain]
  | cons e steps ih =>
    have hl : List.replicate (e::steps).length false ++ p =
        List.replicate steps.length false ++ (false::p) := by
      rw [List.length_cons,show steps.length+1=steps.length+1 from rfl,List.replicate_add]
      simp
    rw [hl]
    change selectedTree (chain (.join e.2 t (.leaf e.1)) steps) _=_
    rw [ih]
    rfl

def FusedState.blockPath (s : FusedState) : List Bool := List.replicate s.suffixSteps.length false ++ [true]

theorem FusedState.block_selected (s : FusedState) :
    (shapeOf s.tree).selected (labelsOf s.tree) s.blockPath=some s.middle.colour := by
  rw [selected_shape]
  unfold FusedState.tree FusedState.blockPath
  rw [chain_selected]
  simp [selectedTree]

/-- The source's p+n-3 slot is the block root, for its fusion blocks of at least
two leaves. The singleton's root is its leaf color rather than an internal slot. -/
theorem FusedState.block_channel_index (s : FusedState) (hn : 2 ≤ s.blockSize) :
    s.channels.getD (s.position+s.blockSize-3) 0=s.middle.colour := by
  rcases s with ⟨first,pre,bfirst,block,terminal,suffix⟩
  have hb : block≠[] := by
    intro h
    simp [FusedState.blockSize,h] at hn
  obtain ⟨init,e,he⟩ := (List.eq_nil_or_concat' block).resolve_left hb
  subst block
  simp only [FusedState.channels,FusedState.position,FusedState.blockSize,List.length_append,List.length_singleton]
  have hi : pre.length+1+(init.length+1+1)-3=pre.length+init.length := by omega
  rw [hi]
  simp only [List.map_append,List.map_cons,List.map_nil,List.append_assoc]
  rw [List.getD_append_right _ _ _ _ (by simp)]
  simp only [List.length_map,Nat.add_sub_cancel_left]
  rw [List.getD_append_right _ _ _ _ (by simp)]
  simp only [List.length_map,Nat.sub_self,List.getD_cons_zero]
  simp [FusedState.middle,chain,List.foldl_append,BinaryFusionTree.colour]

/-- The runtime handles a one-leaf block without looking for a nonexistent
internal channel. Larger blocks use the proven p+n-3 slot. -/
def FusedState.runtimeChannel (s : FusedState) : ℕ :=
  if s.blockSize=1 then s.colors.getD s.position 0
  else s.channels.getD (s.position+s.blockSize-3) 0

theorem FusedState.runtimeChannel_eq_middle (s : FusedState) : s.runtimeChannel=s.middle.colour := by
  by_cases h : s.blockSize=1
  · have hb : s.block=[] := by
      have hl : s.block.length=0 := by simpa [FusedState.blockSize] using h
      exact List.length_eq_zero_iff.mp hl
    have hh : ((s.first :: s.prefixSteps.map Prod.fst) ++
        (s.blockFirst :: s.suffixSteps.map Prod.fst)).getD (s.prefixSteps.length+1) 0=s.blockFirst := by
      rw [List.getD_append_right _ _ _ _ (by simp)]
      simp
    simpa only [FusedState.runtimeChannel,if_pos h,FusedState.colors,FusedState.position,hb,
      FusedState.middle,chain,List.foldl_nil,BinaryFusionTree.colour,List.map_nil,
      List.append_nil,List.append_assoc,List.singleton_append] using hh
  · rw [FusedState.runtimeChannel,if_neg h]
    apply s.block_channel_index
    have hp : 1 ≤ s.blockSize := by simp [FusedState.blockSize]
    omega

end JonesRec.SkeinUV.ProductionTree

namespace JonesRec.TLC.TLCat
universe u
variable {K : Type*} [Field K] [DecidableEq K] (T : TLCat.{u} K)

theorem encircle_runtime_eigen (A : Kˣ) (a b : ℤ) (ch : JonesRec.SkeinUV.Label) (n : ℕ)
    (hc : ch.evaluate a b=(n:ℤ)) (h4 : (A:K)^(2:ℤ)-(A:K)^(-2:ℤ)≠0)
    (hδA : T.HδB (A:K)) (hδ : T.δ≠0) (hΔ : ∀ k, JW.Δ T.δ k≠0) :
    T.encircle (A:K) n = JonesRec.SkeinUV.IntegerRecoupling.loopEigen A (A^a) (A^b) ch • T.f n n := by
  rw [JonesRec.SkeinUV.IntegerRecoupling.loopEigen_specialize A a b ch n hc]
  exact T.encircle_eigen (A:K) (Units.ne_zero A) h4 hδA hδ n hΔ

end JonesRec.TLC.TLCat
#print axioms JonesRec.SkeinUV.ProductionTree.FusedState.block_selected
#print axioms JonesRec.SkeinUV.ProductionTree.FusedState.block_channel_index
#print axioms JonesRec.TLC.TLCat.encircle_runtime_eigen

namespace JonesRec.SkeinUV
open JonesRec.TLC
universe u
noncomputable section
variable {K I C : Type*} [Field K] [DecidableEq K]
variable [Fintype I] [DecidableEq I] [Fintype C] [DecidableEq C]

/-- The exact affine runtime eigenvalue specializes to the derived native
meridian action throughout the grouped moment, at every natural power. -/
theorem native_block_runtime_moment (s : FusionShape) (z : ℕ) (labels : I → s.Rooted z)
    (hinj : Function.Injective labels) (p : List Bool) (channel : I → C) (color : C → ℕ)
    (affine : C → Label) (a b : ℤ) (hspecialize : ∀ c, (affine c).evaluate a b=(color c:ℤ))
    (hselected : ∀ i, s.selected (labels i).val p=some (color (channel i)))
    (T : TLCat.{u} K) (D : T.Dagger) (hδ : T.δ≠0) (A : Kˣ)
    (h4 : (A:K)^(2:ℤ)-(A:K)^(-2:ℤ)≠0) (hδA : T.HδB (A:K))
    (ha : ∀ i, s.Admissible (labels i).val) (hΔ : ∀ k, JW.Δ T.δ k≠0)
    (left right : I → K) (j : ℕ) :
    Gluing.moment channel (closedTreeNorm s z labels T hδ) left right
      (fun c => IntegerRecoupling.loopEigen A (A^a) (A^b) (affine c)) j =
    T.pairH D z s.width (Gluing.combination (treeBasis s z labels T hδ) left)
      (Gluing.combination (fun i => markedRooted s z (labels i) p j T hδ (A:K)) right) := by
  have he : (fun c => IntegerRecoupling.loopEigen A (A^a) (A^b) (affine c)) =
      (fun c => -Engine.casimir (A:K) (color c)) := by
    funext c
    exact IntegerRecoupling.loopEigen_specialize A a b (affine c) (color c) (hspecialize c)
  rw [he]
  exact native_block_moment s z labels hinj p channel color hselected T D hδ (A:K)
    (Units.ne_zero A) h4 hδA ha hΔ left right j

end
end JonesRec.SkeinUV
#print axioms JonesRec.SkeinUV.native_block_runtime_moment

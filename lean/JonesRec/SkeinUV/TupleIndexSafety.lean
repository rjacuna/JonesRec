import JonesRec.SkeinUV.ColoredCapSupport
import JonesRec.SkeinUV.FusionLayout
import JonesRec.SkeinUV.EncirclingProduction

/-! Size-independent bounds for the shared Python tuple operations.
The runtime guard is `state.length = max(0, colors.length - 1)`; subtraction
in these natural-number statements has exactly that meaning. All positions
are nonnegative after `tuple_indices.event_layout`/`BlockLayout` admission.
The final theorem constructs the safety trace of both complete compiled
halves from initial admissibility, with no supplied intermediate traces.
-/
namespace JonesRec.SkeinUV.TupleIndexSafety
open JonesRec.TLC

def Shape (colors state : List α) : Prop := state.length=colors.length-1

def EventBounds (colors : List α) : Morse.Event → Prop
  | .crossing k _ => 1≤k ∧ k<colors.length
  | .cup p => p≤colors.length
  | .cap p => p+1<colors.length
  | .block _ _ => False

/-- Every actual crossing read is in bounds. The branches encode the
Python head-crossing case and its `k >= 3` previous-channel case. -/
theorem crossing_reads {colors state : List α} (h : Shape colors state)
    {k : ℕ} (hk : 1≤k ∧ k<colors.length) :
    k-1<colors.length ∧ k<colors.length ∧ 0< state.length ∧
    (2≤k → k-2< state.length ∧ k-1< state.length ∧
      (3≤k → k-3< state.length)) := by
  unfold Shape at h
  omega

theorem cup_reads {colors state : List α} (h : Shape colors state)
    {p : ℕ} (hp : p≤colors.length) :
    (0<p → 0<colors.length ∧ p-1≤ state.length) ∧
    (1<p → p-2< state.length) := by
  unfold Shape at h
  omega

theorem cap_reads {colors state : List α} (h : Shape colors state)
    {p : ℕ} (hp : p+1<colors.length) :
    p<colors.length ∧ p+1<colors.length ∧ 0< state.length ∧
    (0<p → p-1< state.length ∧ p< state.length ∧
      0<colors.length ∧ (1<p → p-2< state.length)) := by
  unfold Shape at h
  omega

/-- Inserting at p-1 uses a genuine insertion point and adds exactly two
channels. No Python slice is allowed to hide an out-of-range position. -/
theorem insert_length (state : List α) (p : ℕ) (a b : α)
    (hp : 1≤p) (hb : p≤ state.length+1) :
    (state.take (p-1) ++ a::b::state.drop (p-1)).length=state.length+2 := by
  simp only [List.length_append,List.length_take,List.length_cons,List.length_drop]
  omega

theorem remove_length (state : List α) (p : ℕ) (hp : 1≤p)
    (hb : p< state.length) :
    (state.take (p-1) ++ state.drop (p+1)).length=state.length-2 := by
  simp only [List.length_append,List.length_take,List.length_drop]
  omega

/-- The special cap on two boundary strands deletes their sole channel. -/
theorem terminal_cap {colors state : List α} (h : Shape colors state)
    (hc : colors.length=2) : state.drop 2=[] := by
  apply List.drop_eq_nil_of_le
  unfold Shape at h
  omega

/-- Replacements preserve every other channel as well as the tuple length. -/
theorem replace_other (state : List α) (k j : ℕ) (value fallback : α)
    (hk : k< state.length) (hj : j< state.length) (hne : j≠k) :
    (FuseLocal.replace state k value).getD j fallback=state.getD j fallback := by
  unfold FuseLocal.replace
  by_cases hlt : j<k
  · simp [List.getD_eq_getElem?_getD,List.getElem?_append,hlt,
      Nat.min_eq_left (Nat.le_of_lt hk),hj]
  · have hgt : k<j := by omega
    simp [List.getD_eq_getElem?_getD,List.getElem?_append,hlt,
      Nat.min_eq_left (Nat.le_of_lt hk)]
    rw [show j-k=(j-k-1)+1 by omega]
    simp only [List.getElem?_cons_succ,List.getElem?_drop]
    rw [show k+1+(j-k-1)=j by omega]

/-- Every fusion group is an exact split; its suffix contains the terminal
channel even when the block occupies the last boundary positions. -/
theorem block_slices {colors state : List α} (h : Shape colors state)
    (p n : ℕ) (hp : 1≤p) (hn : 1≤n) (hb : p+n≤colors.length) :
    let s := FuseLocal.split (p-1) (n-1) state
    s.1.1.length=p-1 ∧ s.2.length=n-1 ∧
    s.1.2.length=colors.length-p-n+1 ∧ 0< s.1.2.length ∧
    FuseLocal.join s=state := by
  have hlen : p-1+(n-1)≤ state.length := by unfold Shape at h; omega
  obtain ⟨hl,hm,hr⟩ := FuseLocal.split_lengths state (p-1) (n-1) hlen
  refine ⟨hl,hm,?_,?_,FuseLocal.join_split _ _ _⟩
  · unfold Shape at h
    omega
  · unfold Shape at h
    omega

/-- Bounds for all reads in every one of the n-1 fusion stages, including
both conditional branches at the first and final stages. -/
theorem stage_reads {colors state : List α} (h : Shape colors state)
    (p n stage : ℕ) (hp : 1≤p) (hn : 1≤n) (hb : p+n≤colors.length)
    (hs : stage<n-1) :
    let s := FuseLocal.split (p-1) (n-1) state
    let block := (colors.drop p).take n
    0<colors.length ∧ 0<block.length ∧ stage< s.2.length ∧
    stage+1<block.length ∧ (0<stage → stage-1< s.2.length) ∧
    (stage≠n-2 → stage+1< s.2.length) ∧ 0< s.1.2.length := by
  have hh := block_slices h p n hp hn hb
  have hc := FuseLocal.block_length colors p n hb
  dsimp only at hh ⊢
  omega

/-- Every zip in fused_norm pairs equally long lists. -/
theorem norm_zip_lengths {colors state : List α} (h : Shape colors state)
    (p n : ℕ) (hp : 1≤p) (hn : 1≤n) (hb : p+n≤colors.length) :
    ((colors.drop 1).take (p-1)).length=(state.take (p-1)).length ∧
    (((colors.drop p).take n).drop 1).length=
      ((state.drop (p-1)).take (n-1)).length ∧
    (colors.drop (p+n)).length=(state.drop (p+n-1)).length := by
  unfold Shape at h
  simp only [List.length_take,List.length_drop]
  omega

theorem block_channel_reads {colors state : List α} (h : Shape colors state)
    (p n : ℕ) (hp : 1≤p) (hn : 1≤n) (hb : p+n≤colors.length) :
    p<colors.length ∧ (2≤n → 3≤p+n ∧ p+n-3< state.length) := by
  unfold Shape at h
  omega

/-- Python subtraction cannot turn these guarded accesses into negative
indexing. The zero-stage branch never reads stage-1. -/
theorem integer_offsets (p n stage : ℕ) (hp : 1≤p) (hn : 1≤n)
    (hs : stage<n-1) :
    0≤(p:ℤ)-1 ∧ 0≤(p:ℤ)+n-2 ∧ 0≤(n:ℤ)-2 ∧
    (0<stage → 0≤(stage:ℤ)-1) ∧ 0≤(p:ℤ)+n-3 := by
  omega

/-- Complete read contract for one marked block. All fields are derived from
the accepted source, not supplied as extra runtime certificates. -/
structure BlockSafe (colors state : List α) (p n : ℕ) : Prop where
  shape : Shape colors state
  positive : 1≤p ∧ 1≤n ∧ p+n≤colors.length
  layout : ∃ s : FusionLayout α, s.colors=colors ∧ s.state=state ∧ s.position=p ∧ s.size=n
  channel : p<colors.length ∧ (2≤n → 3≤p+n ∧ p+n-3< state.length)
  zips : ((colors.drop 1).take (p-1)).length=(state.take (p-1)).length ∧
    (((colors.drop p).take n).drop 1).length=((state.drop (p-1)).take (n-1)).length ∧
    (colors.drop (p+n)).length=(state.drop (p+n-1)).length
  stages : ∀ stage<n-1,
    let s := FuseLocal.split (p-1) (n-1) state
    let block := (colors.drop p).take n
    0<colors.length ∧ 0<block.length ∧ stage< s.2.length ∧
    stage+1<block.length ∧ (0<stage → stage-1< s.2.length) ∧
    (stage≠n-2 → stage+1< s.2.length) ∧ 0< s.1.2.length

theorem block_safe {colors state : List α} (h : Shape colors state)
    (p n : ℕ) (hp : 1≤p) (hn : 1≤n) (hb : p+n≤colors.length) :
    BlockSafe colors state p n := by
  refine ⟨h,⟨hp,hn,hb⟩,?_,block_channel_reads h p n hp hn hb,
    norm_zip_lengths h p n hp hn hb,fun stage hs => stage_reads h p n stage hp hn hb hs⟩
  exact FusionLayout.exists_of_lengths colors state p n hp hn hb
    (by unfold Shape at h; omega)

/-- The readout index is the root of the selected block tree, not merely an
in-bounds slot. The one-leaf case reads the leaf colour directly. -/
theorem selected_channel (colors state : List ℕ) (p n : ℕ)
    (h : BlockSafe colors state p n) :
    ∃ s : ProductionTree.FusedState,
      ProductionTree.decode colors state p n=some s ∧
      (if n=1 then colors.getD p 0 else state.getD (p+n-3) 0)=s.middle.colour := by
  obtain ⟨s,hc,hs,hp,hn⟩ := h.layout
  refine ⟨s.native,?_,?_⟩
  · simpa only [hc,hs,hp,hn] using s.native_decode
  · have he := s.native.runtimeChannel_eq_middle
    simpa only [ProductionTree.FusedState.runtimeChannel,FusionLayout.native_size,
      FusionLayout.native_colors,FusionLayout.native_state,FusionLayout.native_position,
      hc,hs,hp,hn] using he

/-- Accepted native or affine-specialized rows supply the runtime shape. -/
theorem shape_of_valid {root : ℕ} {colors state : List ℕ}
    (h : Serial.Valid root colors state) : Shape colors state := by
  cases h with
  | empty => rfl
  | cons path =>
    have hl := path.length
    simp only [Shape,List.length_cons,Nat.add_sub_cancel]
    exact hl.symm

theorem action_bounds (a : Morse.Cable.Action) : EventBounds a.input a.event := by
  cases a with
  | ordinary a => cases a <;> simp [EventBounds,Morse.Cable.Action.input,
      Morse.Cable.Action.event,Morse.Action.input,Morse.Action.event]
  | cap l a r => simp [EventBounds,Morse.Cable.Action.input,Morse.Cable.Action.event]

def ReadsSafe (colors state : List α) (event : Morse.Event) : Prop :=
  Shape colors state ∧ EventBounds colors event

noncomputable section
variable {K : Type*} [Field K]

/-- Every prefix of the fusion loop preserves local tuple length. This
covers intermediate states, not just the final dictionary. -/
theorem fusion_prefix_length (fallback : α) (block : List α) (outside : FuseLocal.Key α)
    (candidates : α → α → α → α → List α)
    (coefficient : α → α → α → α → α → α → K)
    (f : List α →₀ K) (hf : ∀ s∈f.support, s.length=block.length-1)
    (count : ℕ) (hcount : count≤block.length-1) :
    ∀ s∈(FuseLocal.sequenceMap ((List.range count).map
      (FuseLocal.stageKernel fallback block outside candidates coefficient)) f).support,
      s.length=block.length-1 := by
  apply FuseLocal.sequenceMap_supported {s : List α | s.length=block.length-1} _ _ f hf
  intro kernel hk inner hi
  change inner.length=block.length-1 at hi
  obtain ⟨stage,hs,rfl⟩ := List.mem_map.mp hk
  intro result hr
  apply (FuseLocal.stage_preserves_length fallback block outside candidates coefficient
    stage inner result (by have := List.mem_range.mp hs; omega) hr).trans hi

/-- Every nonzero intermediate fusion row has the same complete block-read
contract, so later stages, channel readout and all norm zips stay safe. -/
theorem fusion_prefix_safe (colors : List α) (p n : ℕ)
    (hp : 1≤p) (hn : 1≤n) (hb : p+n≤colors.length)
    (outside : FuseLocal.Key α)
    (hpre : outside.1.length=p-1) (hpost : outside.2.length=colors.length-p-n+1)
    (fallback : α) (candidates : α → α → α → α → List α)
    (coefficient : α → α → α → α → α → α → K)
    (f : List α →₀ K) (hf : ∀ s∈f.support, s.length=n-1)
    (count : ℕ) (hcount : count≤n-1) :
    ∀ s∈(FuseLocal.sequenceMap ((List.range count).map
      (FuseLocal.stageKernel fallback ((colors.drop p).take n) outside candidates coefficient)) f).support,
      BlockSafe colors (FuseLocal.join (outside,s)) p n := by
  have hblock := FuseLocal.block_length colors p n hb
  intro s hs
  have hl := fusion_prefix_length fallback ((colors.drop p).take n) outside candidates coefficient
    f (by simpa only [hblock] using hf) count (by simpa only [hblock] using hcount) s hs
  rw [hblock] at hl
  apply block_safe (p := p) (n := n) _ hp hn hb
  unfold Shape FuseLocal.join
  simp only [List.length_append,hpre,hpost,hl]
  omega

/-- Packing, grouping, every fusion stage and unpacking preserve the whole
read contract. This includes cross-source collisions and zero pruning. -/
theorem fuseLocal_safe (colors : List α) (p n : ℕ)
    (hp : 1≤p) (hn : 1≤n) (hb : p+n≤colors.length)
    (fallback : α) (candidates : α → α → α → α → List α)
    (coefficient : α → α → α → α → α → α → K)
    (f : List α →₀ K) (hf : ∀ s∈f.support, Shape colors s) :
    ∀ s∈(FuseLocal.fuseLocal fallback colors p n candidates coefficient f).support,
      BlockSafe colors s p n := by
  classical
  let block := (colors.drop p).take n
  let packed := Finsupp.mapDomain (FuseLocal.split (p-1) (n-1)) f
  let maps := fun outside => FuseLocal.groupMap (colors.headD fallback) block outside candidates coefficient
  let allowed : Set (FuseLocal.Packed α) := {s | s.1.1.length=p-1 ∧ s.2.length=n-1 ∧
    s.1.2.length=colors.length-p-n+1}
  have hblock : block.length=n := FuseLocal.block_length colors p n hb
  have hpack : ∀ s∈packed.support, s∈allowed := by
    intro s hs
    obtain ⟨raw,hr,rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hs)
    have h := block_slices (hf raw hr) p n hp hn hb
    exact ⟨h.1,h.2.1,h.2.2.1⟩
  have hout : ∀ s∈(FuseLocal.grouped maps packed).support, s∈allowed := by
    rw [FuseLocal.grouped_eq_direct]
    change FuseLocal.direct maps packed ∈ Finsupp.supported K K allowed
    rw [FuseLocal.direct,Finsupp.linearCombination_apply]
    apply Submodule.sum_mem
    intro raw hr
    apply Submodule.smul_mem
    intro result hs
    change result ∈ (Finsupp.mapDomain (Prod.mk raw.1)
      (maps raw.1 (Finsupp.single raw.2 1))).support at hs
    obtain ⟨inner,hi,rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hs)
    have hg := FuseLocal.groupMap_preserves_length (colors.headD fallback) block raw.1 candidates
      coefficient (Finsupp.single raw.2 (1:K)) (by
        intro source hm
        have he : source=raw.2 := by simpa using Finsupp.support_single_subset hm
        simpa only [he,hblock] using (hpack raw hr).2.1) inner hi
    exact ⟨(hpack raw hr).1,by simpa only [hblock] using hg,(hpack raw hr).2.2⟩
  intro result hr
  change result ∈ (Finsupp.mapDomain FuseLocal.join (FuseLocal.grouped maps packed)).support at hr
  obtain ⟨raw,hs,rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hr)
  have hh := hout raw hs
  apply block_safe (p := p) (n := n) _ hp hn hb
  unfold Shape FuseLocal.join
  simp only [List.length_append,hh.1,hh.2.1,hh.2.2]
  omega

/-- Safety at every event of the literal accepted program. -/
inductive Trace (A : K) (root : ℕ) :
    {before after : List ℕ} → {events : List Morse.Event} →
    Morse.Cable.Program before events after → (List ℕ →₀ K) → Prop where
  | nil (colors : List ℕ) (f : List ℕ →₀ K) : Trace A root (.nil colors) f
  | cons {before after : List ℕ} {e : Morse.Event} {events : List Morse.Event}
      (st : Morse.Cable.Step before e) (accepted : Morse.Cable.decode before e=some st)
      (tail : Morse.Cable.Program st.after events after) (f : List ℕ →₀ K)
      (safe : ∀ ns∈f.support, ReadsSafe before ns e)
      (rest : Trace A root tail (Serial.step A before e f)) :
      Trace A root (.cons st accepted tail) f

theorem trace_of_admissible (A : K) (root : ℕ)
    {before after : List ℕ} {events : List Morse.Event}
    (p : Morse.Cable.Program before events after) (f : List ℕ →₀ K)
    (h : Serial.AdmissibleFrontier root before f) : Trace A root p f := by
  induction p generalizing f with
  | nil colors => exact .nil colors f
  | cons st accepted tail ih =>
    have hp := Morse.Cable.action_preserves A root st.action f
    have ht := hp (by simpa only [st.input_eq] using h)
    refine .cons st accepted tail f ?_ (ih _ ?_)
    · intro ns hn
      refine ⟨shape_of_valid (h ns hn),?_⟩
      simpa only [st.input_eq,st.event_eq] using action_bounds st.action
    · simpa only [Morse.Cable.Step.after,st.input_eq,st.event_eq] using ht

/-- Both full halves are safe, and every surviving tuple at the marked cut
has an exact lossless fusion layout. Only initial channel admissibility is
assumed; no intermediate bounds, tuples, or traces are supplied. -/
theorem production_safe (A : K) (a root : ℕ) (hroot : TLCat.Adm a a root)
    {events : List Morse.Event} (p : Morse.Cable.Pieces [a,a] events) :
    Trace A root p.left (Finsupp.single [root] 1) ∧
    Trace A root p.right (Finsupp.single [root] 1) ∧
    (∀ state∈(Morse.Cable.run A p.left (Finsupp.single [root] 1)).support,
      BlockSafe p.boundary state p.split.position p.split.count) ∧
    (∀ state∈(Morse.Cable.run A p.right (Finsupp.single [root] 1)).support,
      BlockSafe p.boundary state p.split.position p.split.count) := by
  have hi := Serial.initial_admissible (K := K) a root hroot
  refine ⟨trace_of_admissible A root p.left _ hi,trace_of_admissible A root p.right _ hi,
    ?_,?_⟩
  · intro state hs
    have h := shape_of_valid (Morse.Cable.run_preserves A root p.left _ hi state hs)
    exact block_safe h _ _ p.position_positive p.count_positive p.block_fits

  · intro state hs
    have h := shape_of_valid (Morse.Cable.run_preserves A root p.right _ hi state hs)
    exact block_safe h _ _ p.position_positive p.count_positive p.block_fits

/-- The final fused dictionaries consumed by norm/channel readout are safe,
for both compiled halves of every admissible production input. -/
theorem production_fused_safe (A : K) (a root : ℕ) (hroot : TLCat.Adm a a root)
    {events : List Morse.Event} (p : Morse.Cable.Pieces [a,a] events) :
    (∀ state∈(FuseLocal.fuseLocal 0 p.boundary p.split.position p.split.count
      FuseLocal.integerCandidates (Engine.recouple A)
      (Morse.Cable.run A p.left (Finsupp.single [root] 1))).support,
      BlockSafe p.boundary state p.split.position p.split.count) ∧
    (∀ state∈(FuseLocal.fuseLocal 0 p.boundary p.split.position p.split.count
      FuseLocal.integerCandidates (Engine.recouple A)
      (Morse.Cable.run A p.right (Finsupp.single [root] 1))).support,
      BlockSafe p.boundary state p.split.position p.split.count) := by
  have h := production_safe A a root hroot p
  constructor
  · exact fuseLocal_safe _ _ _ p.position_positive p.count_positive p.block_fits _ _ _ _
      (fun state hs => (h.2.2.1 state hs).shape)
  · exact fuseLocal_safe _ _ _ p.position_positive p.count_positive p.block_fits _ _ _ _
      (fun state hs => (h.2.2.2 state hs).shape)

end
end JonesRec.SkeinUV.TupleIndexSafety
#print axioms JonesRec.SkeinUV.TupleIndexSafety.production_safe
#print axioms JonesRec.SkeinUV.TupleIndexSafety.stage_reads
#print axioms JonesRec.SkeinUV.TupleIndexSafety.norm_zip_lengths
#print axioms JonesRec.SkeinUV.TupleIndexSafety.fusion_prefix_safe
#print axioms JonesRec.SkeinUV.TupleIndexSafety.selected_channel
#print axioms JonesRec.SkeinUV.TupleIndexSafety.production_fused_safe

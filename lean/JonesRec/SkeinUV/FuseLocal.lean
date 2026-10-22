import JonesRec.SkeinUV.Semantics
import JonesRec.TL.FusionDerivation
import Mathlib.Data.List.TakeDrop
import Mathlib.Data.List.GetD
import Mathlib.LinearAlgebra.Finsupp.Supported

/-! Tuple and finite-sum correspondence for resident.py:fuse_local.
The coefficient callback remains explicit, so the scheduling/index theorem
holds for the actual generic recouple coefficients as well as native TL ones.
-/
namespace JonesRec.SkeinUV.FuseLocal
noncomputable section

abbrev Key (C : Type*) := List C × List C
abbrev Packed (C : Type*) := Key C × List C

def split (before count : ℕ) (state : List C) : Packed C :=
  ((state.take before, state.drop (before+count)), (state.drop before).take count)

def join (state : Packed C) : List C := state.1.1 ++ state.2 ++ state.1.2

theorem join_split (before count : ℕ) (state : List C) : join (split before count state) = state := by
  simp only [join, split]
  rw [List.append_assoc, List.drop_take_append_drop, List.take_append_drop]

theorem split_injective (before count : ℕ) : Function.Injective (split (C := C) before count) := by
  intro x y h
  simpa only [join_split] using congrArg join h

theorem split_join (outside : Key C) (inner : List C) :
    split outside.1.length inner.length (join (outside,inner)) = (outside,inner) := by
  rcases outside with ⟨left,right⟩
  simp [split, join, List.append_assoc, List.drop_append]

theorem split_lengths (state : List C) (before count : ℕ) (h : before+count ≤ state.length) :
    (split before count state).1.1.length=before ∧
    (split before count state).2.length=count ∧
    (split before count state).1.2.length=state.length-(before+count) := by
  simp [split, List.length_take, List.length_drop, Nat.min_eq_left (by omega : before ≤ state.length),
    Nat.min_eq_left (by omega : count ≤ state.length-before)]

/-- Translate Python's two end indices under its supported positive bounds. -/
theorem runtime_slices (state : List C) (p n : ℕ) (hp : 1 ≤ p) (hn : 1 ≤ n) :
    split (p-1) (n-1) state =
      ((state.take (p-1), state.drop (p+n-2)), (state.drop (p-1)).take (n-1)) := by
  have h : p-1+(n-1)=p+n-2 := by omega
  simp only [split, h]

theorem block_length (colors : List C) (p n : ℕ) (h : p+n ≤ colors.length) :
    ((colors.drop p).take n).length = n := by
  simp only [List.length_take, List.length_drop]
  omega

/-- Fixed slice lengths make final dictionary assignment collision-free across
separate prefix/suffix groups, rather than merely correct after summation. -/
theorem join_injective_fixed (x y : Packed C) (before count : ℕ)
    (hx : x.1.1.length=before ∧ x.2.length=count)
    (hy : y.1.1.length=before ∧ y.2.length=count)
    (h : join x=join y) : x=y := by
  have hx' : split before count (join x)=x := by
    rw [← hx.1, ← hx.2]
    exact split_join x.1 x.2
  have hy' : split before count (join y)=y := by
    rw [← hy.1, ← hy.2]
    exact split_join y.1 y.2
  rw [← hx', ← hy', h]

/-- The exact splice `inner[:stage]+(e,)+inner[stage+1:]`. -/
def replace (inner : List C) (stage : ℕ) (e : C) : List C :=
  inner.take stage ++ e :: inner.drop (stage+1)

theorem replace_length (inner : List C) (stage : ℕ) (e : C) (h : stage < inner.length) :
    (replace inner stage e).length = inner.length := by
  simp [replace, List.length_take, List.length_drop, Nat.min_eq_left (Nat.le_of_lt h)]
  omega

theorem replace_getD (inner : List C) (stage : ℕ) (e fallback : C) (h : stage < inner.length) :
    (replace inner stage e).getD stage fallback = e := by
  have ht : (inner.take stage).length = stage := by
    simp [Nat.min_eq_left (Nat.le_of_lt h)]
  unfold replace
  rw [List.getD_append_right _ _ _ _ (by omega)]
  simp [ht]

/-- Replacing a inner channel cannot change the surrounding group key. -/
theorem replace_outside (outside : Key C) (inner : List C) (stage : ℕ) (e : C)
    (h : stage < inner.length) :
    (split outside.1.length inner.length (join (outside, replace inner stage e))).1 = outside := by
  rw [← replace_length inner stage e h]
  exact congrArg Prod.fst (split_join outside (replace inner stage e))

structure Parameters (C : Type*) where
  u : C
  previous : C
  old : C
  following : C
  terminal : C

/-- Parameters in exactly the order passed to generic.recouple. -/
def parameters (fallback : C) (block : List C) (outside : Key C)
    (stage : ℕ) (inner : List C) : Parameters C :=
  ⟨outside.1.getLastD fallback,
   if stage=0 then block.headD fallback else inner.getD (stage-1) fallback,
   inner.getD stage fallback,
   block.getD (stage+1) fallback,
   if stage+2=block.length then outside.2.headD fallback else inner.getD (stage+1) fallback⟩

theorem getD_slice (state : List C) (before count index : ℕ) (fallback : C)
    (h : index < count) :
    ((state.drop before).take count).getD index fallback = state.getD (before+index) fallback := by
  simp [List.getD_eq_getElem?_getD, h, List.getElem?_drop]

theorem headD_eq_getD (state : List C) (fallback : C) : state.headD fallback = state.getD 0 fallback := by
  cases state <;> rfl

/-- All five callback arguments agree with direct global indexing, including
use of a newly replaced previous channel and the last-stage terminal. -/
theorem parameters_global_indices (fallback : C) (colors state : List C) (p n stage : ℕ)
    (hp : 1 ≤ p) (hn : 1 ≤ n) (hblock : p+n ≤ colors.length) (hs : stage < n-1) :
    parameters fallback ((colors.drop p).take n) (split (p-1) (n-1) state).1
      stage (split (p-1) (n-1) state).2 =
    ⟨(state.take (p-1)).getLastD fallback,
     if stage=0 then colors.getD p fallback else state.getD (p+stage-2) fallback,
     state.getD (p+stage-1) fallback,
     colors.getD (p+stage+1) fallback,
     state.getD (p+stage) fallback⟩ := by
  simp only [parameters, split, block_length colors p n hblock]
  congr 1
  · split
    · rw [headD_eq_getD, getD_slice _ _ _ _ _ (by omega)]
      simp
    · rw [getD_slice _ _ _ _ _ (by omega)]
      congr 1
      omega
  · rw [getD_slice _ _ _ _ _ hs]
    congr 1
    omega
  · rw [getD_slice _ _ _ _ _ (by omega)]
    congr 1
  · split
    · rw [headD_eq_getD]
      simp only [List.getD_eq_getElem?_getD, List.getElem?_drop, Nat.add_zero]
      have hind : p-1+(n-1)=p+stage := by omega
      rw [hind]
    · rw [getD_slice _ _ _ _ _ (by omega)]
      congr 1
      omega

variable {C K : Type*} [Semiring K]

/-- One yielded contribution per candidate; collisions add through collect. -/
def stageKernel (fallback : C) (block : List C) (outside : Key C)
    (candidates : C → C → C → C → List C)
    (coefficient : C → C → C → C → C → C → K)
    (stage : ℕ) (inner : List C) : List C →₀ K :=
  let p := parameters fallback block outside stage inner
  Frontier.collect ((candidates p.previous p.following p.u p.terminal).map fun e =>
    (replace inner stage e, coefficient p.u p.previous p.old p.following p.terminal e))

/-- Any output in the collected finite frontier came from an emitted row. -/
theorem collect_support {S : Type*} (rows : List (S × K)) (s : S)
    (hs : s ∈ (Frontier.collect rows).support) : ∃ c, (s,c) ∈ rows := by
  classical
  induction rows with
  | nil => simp at hs
  | cons row rows ih =>
    rw [Frontier.collect_cons] at hs
    have hh := Finsupp.support_add hs
    rcases Finset.mem_union.mp hh with hsingle | htail
    · have heq : s=row.1 := by simpa using Finsupp.support_single_subset hsingle
      subst s
      exact ⟨row.2, by simp⟩
    · obtain ⟨c,hc⟩ := ih htail
      exact ⟨c, by simp [hc]⟩

theorem stage_preserves_length (fallback : C) (block : List C) (outside : Key C)
    (candidates : C → C → C → C → List C)
    (coefficient : C → C → C → C → C → C → K)
    (stage : ℕ) (inner result : List C) (hstage : stage < inner.length)
    (hresult : result ∈ (stageKernel fallback block outside candidates coefficient stage inner).support) :
    result.length=inner.length := by
  obtain ⟨c,hc⟩ := collect_support _ _ hresult
  obtain ⟨e,he,heq⟩ := List.mem_map.mp hc
  have h := congrArg Prod.fst heq
  dsimp only at h
  rw [← h]
  exact replace_length inner stage e hstage

/-- The production range(n-1), in increasing order, as a linear map. -/
def sequenceMap {S : Type*} (events : List (S → S →₀ K)) : (S →₀ K) →ₗ[K] (S →₀ K) :=
  events.foldr (fun kernel rest => rest.comp (Frontier.step kernel)) LinearMap.id

theorem sequenceMap_apply {S : Type*} (events : List (S → S →₀ K)) (f : S →₀ K) :
    sequenceMap events f = Frontier.run events f := by
  induction events generalizing f with
  | nil => rfl
  | cons event events ih => simpa [sequenceMap, Frontier.run] using ih (Frontier.step event f)

/-- Any finite kernel preserves a supported state set when each emitted row does. -/
theorem step_supported {S : Type*} (allowed : Set S) (kernel : S → S →₀ K)
    (hkernel : ∀ s ∈ allowed, kernel s ∈ Finsupp.supported K K allowed)
    (f : S →₀ K) (hf : f ∈ Finsupp.supported K K allowed) :
    Frontier.step kernel f ∈ Finsupp.supported K K allowed := by
  rw [Frontier.step, Finsupp.linearCombination_apply]
  apply Submodule.sum_mem
  intro s hs
  exact Submodule.smul_mem _ _ (hkernel s (hf hs))

theorem sequenceMap_supported {S : Type*} (allowed : Set S)
    (events : List (S → S →₀ K))
    (hkernel : ∀ kernel ∈ events, ∀ s ∈ allowed,
      kernel s ∈ Finsupp.supported K K allowed)
    (f : S →₀ K) (hf : f ∈ Finsupp.supported K K allowed) :
    sequenceMap events f ∈ Finsupp.supported K K allowed := by
  induction events generalizing f with
  | nil => exact hf
  | cons kernel events ih =>
    change sequenceMap events (Frontier.step kernel f) ∈ _
    apply ih (fun k hk => hkernel k (by simp [hk]))
    exact step_supported allowed kernel (hkernel kernel (by simp)) f hf

def groupMap (fallback : C) (block : List C) (outside : Key C)
    (candidates : C → C → C → C → List C)
    (coefficient : C → C → C → C → C → C → K) : (List C →₀ K) →ₗ[K] (List C →₀ K) :=
  sequenceMap ((List.range (block.length-1)).map
    (stageKernel fallback block outside candidates coefficient))

/-- Every stage in range(n-1) preserves the fixed local tuple length. -/
theorem groupMap_preserves_length (fallback : C) (block : List C) (outside : Key C)
    (candidates : C → C → C → C → List C)
    (coefficient : C → C → C → C → C → C → K)
    (f : List C →₀ K)
    (hf : ∀ s ∈ f.support, s.length=block.length-1) :
    ∀ s ∈ (groupMap fallback block outside candidates coefficient f).support,
      s.length=block.length-1 := by
  apply sequenceMap_supported {s : List C | s.length=block.length-1} _ _ f hf
  intro kernel hk inner hi
  change inner.length=block.length-1 at hi
  obtain ⟨stage,hstage,rfl⟩ := List.mem_map.mp hk
  intro result hresult
  apply (stage_preserves_length fallback block outside candidates coefficient stage inner result
    (by have hs := List.mem_range.mp hstage; omega) hresult).trans hi

def embed (outside : Key C) : (List C →₀ K) →ₗ[K] (Packed C →₀ K) :=
  Finsupp.lmapDomain K K (Prod.mk outside)

/-- Currying is the actual dictionary grouping by (prefix,suffix). -/
def grouped (maps : Key C → (List C →₀ K) →ₗ[K] (List C →₀ K))
    (f : Packed C →₀ K) : Packed C →₀ K :=
  f.curry.sum (fun outside inner => embed outside (maps outside inner))

/-- Expand each source through every stage before accumulating destinations. -/
def direct (maps : Key C → (List C →₀ K) →ₗ[K] (List C →₀ K)) :
    (Packed C →₀ K) →ₗ[K] (Packed C →₀ K) :=
  Finsupp.linearCombination K (fun state =>
    embed state.1 (maps state.1 (Finsupp.single state.2 1)))

theorem linear_expansion {S M : Type*} [AddCommMonoid M] [Module K M]
    (L : (S →₀ K) →ₗ[K] M) (f : S →₀ K) :
    L f = f.sum (fun s c => c • L (Finsupp.single s 1)) := by
  have he : L = Finsupp.linearCombination K (fun s => L (Finsupp.single s 1)) := by
    apply Finsupp.lhom_ext
    intro s c
    rw [Finsupp.linearCombination_single]
    rw [← map_smul]
    simp
  exact LinearMap.congr_fun he f

/-- Grouping, processing, and ungrouping preserves every contribution, including
collisions and cancellation. No nonzero coefficient or final equality is assumed. -/
theorem grouped_eq_direct (maps : Key C → (List C →₀ K) →ₗ[K] (List C →₀ K))
    (f : Packed C →₀ K) : grouped maps f = direct maps f := by
  unfold grouped
  calc
    _ = f.curry.sum (fun outside inner => inner.sum
        (fun s c => c • embed outside (maps outside (Finsupp.single s 1)))) := by
      apply Finset.sum_congr rfl
      intro outside _
      exact linear_expansion ((embed outside).comp (maps outside)) _
    _ = _ := by rw [Finsupp.sum_curry_index]; rfl

/-- The source implementation, including packing and final concatenation. -/
def fuseLocal (fallback : C) (colors : List C) (p n : ℕ)
    (candidates : C → C → C → C → List C)
    (coefficient : C → C → C → C → C → C → K) (f : List C →₀ K) : List C →₀ K :=
  Finsupp.mapDomain join (grouped
    (fun outside => groupMap (colors.headD fallback) ((colors.drop p).take n) outside candidates coefficient)
    (Finsupp.mapDomain (split (p-1) (n-1)) f))

theorem fuseLocal_correspondence (fallback : C) (colors : List C) (p n : ℕ)
    (candidates : C → C → C → C → List C)
    (coefficient : C → C → C → C → C → C → K) (f : List C →₀ K) :
    fuseLocal fallback colors p n candidates coefficient f =
      Finsupp.mapDomain join (direct
        (fun outside => groupMap (colors.headD fallback) ((colors.drop p).take n) outside candidates coefficient)
        (Finsupp.mapDomain (split (p-1) (n-1)) f)) := by
  unfold fuseLocal
  rw [grouped_eq_direct]

/-- Collecting output coefficients commutes with every linear interpretation. -/
theorem denote_collect {S M : Type*} [AddCommMonoid M] [Module K M]
    (basis : S → M) (rows : List (S × K)) :
    Frontier.denote basis (Frontier.collect rows) = (rows.map fun x => x.2 • basis x.1).sum := by
  induction rows with
  | nil => simp [Frontier.denote]
  | cons row rows ih =>
    rw [Frontier.collect_cons, map_add]
    have hs : Frontier.denote basis (Finsupp.single row.1 row.2) = row.2 • basis row.1 := by
      simp [Frontier.denote]
    rw [hs, ih]
    rfl

/-- The list-form finite sum used by the emitted kernel agrees with Mathlib's
Finset sum without imposing any order on the target channels. -/
theorem list_range_sum {M : Type*} [AddCommMonoid M] (f : ℕ → M) (n : ℕ) :
    ((List.range n).map f).sum = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => simp
  | succ n ih => simp [List.range_succ, List.sum_append, Finset.sum_range_succ, ih]

section Native
open JonesRec.TLC
universe u
variable {K M : Type*} [Field K] [AddCommGroup M] [Module K M]

/-- Native coefficients instantiated from the already-proved TL recoupling
identity; no assumed local preservation equation is part of this definition. -/
def nativeCoefficient (T : TLCat.{u} K) (hδ : T.δ ≠ 0)
    (x b y c z e : ℕ) : K :=
  T.tetNet hδ y x z e c b / T.rightTreeNorm hδ x b c z e

/-- The two triangle guards used by intersect at integer labels. -/
def integerCandidates (b c x z : ℕ) : List ℕ :=
  (List.range (b+c+1)).filter (fun e => decide (TLCat.Adm b c e ∧ TLCat.Adm x z e))

theorem mem_integerCandidates (b c x z e : ℕ) :
    e ∈ integerCandidates b c x z ↔ TLCat.Adm b c e ∧ TLCat.Adm x z e := by
  simp only [integerCandidates, List.mem_filter, List.mem_range, decide_eq_true_eq]
  constructor
  · exact fun h => h.2
  · intro h
    exact ⟨by have he := h.1.2.2.2; omega, h⟩

theorem integerCandidates_nodup (b c x z : ℕ) : (integerCandidates b c x z).Nodup :=
  List.nodup_range.filter _

theorem treeRight_zero (T : TLCat.{u} K) (hδ : T.δ ≠ 0) (x b c z e : ℕ)
    (h : ¬ (TLCat.Adm b c e ∧ TLCat.Adm x z e)) : T.treeRight hδ x b c z e = 0 := by
  by_cases hb : TLCat.Adm b c e
  · have hx : ¬ TLCat.Adm x e z := by
      intro hh
      apply h
      exact ⟨hb, by dsimp [TLCat.Adm] at *; omega⟩
    rw [TLCat.treeRight, T.Vg_eq_zero hx, T.comp_zero, T.comp_zero]
  · have hz : ((T.shiftL x hδ).Vg b c e : T.Hom (x+e) (x+(b+c))) = 0 :=
      (T.shiftL x hδ).Vg_eq_zero hb
    rw [TLCat.treeRight, hz]
    exact (congrArg (T.comp (T.eqH (Nat.add_assoc x b c).symm))
      (T.zero_comp (T.Vg x e z))).trans (T.comp_zero _)

theorem nativeCoefficient_zero (T : TLCat.{u} K) (D : T.Dagger) (hδ : T.δ ≠ 0)
    (x b y c z e : ℕ) (h : ¬ (TLCat.Adm b c e ∧ TLCat.Adm x z e)) :
    nativeCoefficient T hδ x b y c z e = 0 := by
  unfold nativeCoefficient
  rw [← T.pair_treeLeft_treeRight D hδ x b c z y e, treeRight_zero T hδ x b c z e h]
  simp

/-- Zero coefficient rows can be omitted exactly as in the Python `if co` guard. -/
theorem collect_filter_zero {S I : Type*} (rows : List I) (keep : I → Bool)
    (target : I → S) (weight : I → K)
    (hz : ∀ i ∈ rows, keep i = false → weight i = 0) :
    Frontier.collect ((rows.filter keep).map (fun i => (target i,weight i))) =
      Frontier.collect (rows.map (fun i => (target i,weight i))) := by
  induction rows with
  | nil => rfl
  | cons i rows ih =>
    have hr := ih (fun j hj => hz j (by simp [hj]))
    cases hk : keep i
    · simp [hk, hz i (by simp) hk, hr]
    · simp [hk, hr]

theorem native_candidates_filter (T : TLCat.{u} K) (D : T.Dagger) (hδ : T.δ ≠ 0)
    (x b y c z : ℕ) (target : ℕ → List ℕ) :
    Frontier.collect ((integerCandidates b c x z).map
      (fun e => (target e,nativeCoefficient T hδ x b y c z e))) =
    Frontier.collect ((List.range (b+c+1)).map
      (fun e => (target e,nativeCoefficient T hδ x b y c z e))) := by
  apply collect_filter_zero
  intro e _ he
  apply nativeCoefficient_zero T D hδ
  simpa using he

/-- A source tuple update is precisely a native TL recoupling move in any
linear surrounding tangle. The unchanged tuple entries are carried by context. -/
theorem native_stage_sound (T : TLCat.{u} K) (D : T.Dagger) (hδ : T.δ ≠ 0)
    (fallback : ℕ) (block : List ℕ) (outside : Key ℕ) (stage : ℕ) (inner : List ℕ)
    (hstage : stage < inner.length)
    (context : T.Hom (parameters fallback block outside stage inner).terminal
      ((parameters fallback block outside stage inner).u +
       (parameters fallback block outside stage inner).previous +
       (parameters fallback block outside stage inner).following) →ₗ[K] M)
    (hΔ : ∀ k ≤ max ((parameters fallback block outside stage inner).u +
      (parameters fallback block outside stage inner).previous +
      (parameters fallback block outside stage inner).following)
      (parameters fallback block outside stage inner).terminal, JW.Δ T.δ k ≠ 0)
    (hy : (parameters fallback block outside stage inner).old ≤
      (parameters fallback block outside stage inner).u + (parameters fallback block outside stage inner).previous)
    (hregular : ∀ e ≤ (parameters fallback block outside stage inner).previous +
      (parameters fallback block outside stage inner).following,
      T.treeRight hδ (parameters fallback block outside stage inner).u
        (parameters fallback block outside stage inner).previous
        (parameters fallback block outside stage inner).following
        (parameters fallback block outside stage inner).terminal e = 0 ∨
      T.rightTreeNorm hδ (parameters fallback block outside stage inner).u
        (parameters fallback block outside stage inner).previous
        (parameters fallback block outside stage inner).following
        (parameters fallback block outside stage inner).terminal e ≠ 0) :
    let p := parameters fallback block outside stage inner
    Frontier.denote (fun result => context (T.treeRight hδ p.u p.previous p.following
      p.terminal (result.getD stage fallback)))
      (stageKernel fallback block outside (fun b c _ _ => List.range (b+c+1))
        (nativeCoefficient T hδ) stage inner) =
    context (T.treeLeft p.u p.previous p.following p.terminal p.old) := by
  dsimp only
  rw [stageKernel, denote_collect]
  simp only [List.map_map, Function.comp_def, replace_getD inner stage _ fallback hstage]
  rw [list_range_sum]
  exact (T.recouple_general_in_context D hδ _ _ _ _ _ hΔ hy hregular context).symm

end Native

end
end JonesRec.SkeinUV.FuseLocal
#print axioms JonesRec.SkeinUV.FuseLocal.split_injective
#print axioms JonesRec.SkeinUV.FuseLocal.grouped_eq_direct
#print axioms JonesRec.SkeinUV.FuseLocal.fuseLocal_correspondence

#print axioms JonesRec.SkeinUV.FuseLocal.native_stage_sound

#print axioms JonesRec.SkeinUV.FuseLocal.join_injective_fixed
#print axioms JonesRec.SkeinUV.FuseLocal.stage_preserves_length

#print axioms JonesRec.SkeinUV.FuseLocal.groupMap_preserves_length

#print axioms JonesRec.SkeinUV.FuseLocal.parameters_global_indices

#print axioms JonesRec.SkeinUV.FuseLocal.native_candidates_filter

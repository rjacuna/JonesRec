import JonesRec.SkeinUV.ProducerFusion

/-! The recursive native fusion expansion and the production in-place schedule
have identical sparse coefficients. Processed channels are a prefix; the
untouched original roots are a suffix. This invariant supplies the contexts
used by FusionSequence without requesting a context from the caller. -/
namespace JonesRec.SkeinUV.FusionRecursion
open FuseLocal
noncomputable section
variable {C : Type*} [DecidableEq C]

/-- Original comb channels before the marked terminal (which is outside). -/
def oldChannels (y : C) : List (C × C) → List C
  | [] => []
  | (_,z)::rest => y :: oldChannels z rest

def lastRoot (y : C) : List (C × C) → C
  | [] => y
  | (_,z)::rest => lastRoot z rest

@[simp] theorem oldChannels_length (y : C) (steps : List (C × C)) :
    (oldChannels y steps).length = steps.length := by
  induction steps generalizing y with
  | nil => rfl
  | cons p rest ih => simp [oldChannels, ih]

/-- A state at the next in-place update is its processed prefix followed by
unchanged original channels. All five runtime arguments are derived here. -/
theorem cursor_parameters (fallback u b y c z : C)
    (before done : List C) (rest : List (C × C)) (outside : Key C)
    (hlen : before.length = done.length+1)
    (hu : outside.1.getLastD fallback = u)
    (hz : outside.2.headD fallback = lastRoot z rest)
    (hb : (if done.length=0 then before.headD fallback
      else done.getD (done.length-1) fallback) = b) :
    parameters fallback (before ++ c :: rest.map Prod.fst) outside done.length
      (done ++ y :: oldChannels z rest) = ⟨u,b,y,c,z⟩ := by
  simp only [parameters, hu, List.length_append, List.length_cons, List.length_map]
  congr 1
  · split_ifs with hd
    · have hn : before ≠ [] := by intro h; simp [h] at hlen
      cases before with
      | nil => contradiction
      | cons first tail => simpa [hd] using hb
    · rw [List.getD_append _ _ _ _ (by omega)]
      simpa [hd] using hb
  · rw [List.getD_append_right _ _ _ _ (by omega)]
    simp
  · rw [List.getD_append_right _ _ _ _ (by omega)]
    simp [hlen]
  · split_ifs with he
    · have hr : rest=[] := by
        have : rest.length=0 := by omega
        simpa only [List.length_eq_zero_iff] using this
      subst rest
      simpa [lastRoot] using hz
    · have hr : rest ≠ [] := by intro h; simp [h,hlen] at he
      rw [List.getD_append_right _ _ _ _ (by omega)]
      cases rest with
      | nil => contradiction
      | cons edge tail => simp [oldChannels]

/-- Splicing at the next index is exactly appending the newly fused channel
and preserving the remaining source roots. -/
theorem cursor_replace (done tail : List C) (y e : C) :
    replace (done ++ y::tail) done.length e = (done++[e])++tail := by
  simp [replace, List.drop_append, List.append_assoc]

variable {K : Type*} [Field K]

/-- The same finite recoupling expansion over an arbitrary colour type. -/
def rows (candidates : C → C → C → C → List C)
    (coefficient : C → C → C → C → C → C → K) (u b y : C)
    (steps : List (C × C)) : List (List C × K) :=
  match steps with
  | [] => [([],1)]
  | (c,z)::rest => (candidates b c u z).flatMap fun e =>
      (rows candidates coefficient u e z rest).map fun row =>
        (e::row.1,coefficient u b y c z e*row.2)

/-- The actual stage kernel at the cursor is the recursive expansion's first
candidate loop, expressed in the full local tuple coordinates. -/
theorem cursor_kernel (candidates : C → C → C → C → List C)
    (coefficient : C → C → C → C → C → C → K)
    (fallback u b y c z : C) (before done : List C) (rest : List (C × C))
    (outside : Key C) (hlen : before.length=done.length+1)
    (hu : outside.1.getLastD fallback=u)
    (hz : outside.2.headD fallback=lastRoot z rest)
    (hb : (if done.length=0 then before.headD fallback
      else done.getD (done.length-1) fallback)=b) :
    stageKernel fallback (before++c::rest.map Prod.fst) outside candidates
      coefficient done.length (done++y::oldChannels z rest) =
    Frontier.collect ((candidates b c u z).map fun e =>
      ((done++[e])++oldChannels z rest, coefficient u b y c z e)) := by
  rw [stageKernel, cursor_parameters fallback u b y c z before done rest outside hlen hu hz hb]
  simp only [cursor_replace]

/-- Applying a linear map after collecting rows sums their images. -/
theorem map_collect {S R : Type*} [AddCommGroup R] [Module K R]
    (L : (S →₀ K) →ₗ[K] R) (xs : List (S × K)) :
    L (Frontier.collect xs) =
      (xs.map fun row => row.2 • L (Finsupp.single row.1 1)).sum := by
  induction xs with
  | nil => simp [Frontier.collect]
  | cons row rest ih =>
    rw [Frontier.collect_cons, map_add, ih]
    simp only [List.map_cons, List.sum_cons]
    congr 1
    rw [← map_smul]
    simp

theorem collect_flatMap {I S : Type*} (xs : List I) (f : I → List (S × K)) :
    Frontier.collect (xs.flatMap f) = (xs.map fun i => Frontier.collect (f i)).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [List.flatMap_cons, Frontier.collect_append, ih]

theorem collect_map_scale {I S : Type*} (xs : List (I × K)) (f : I → S) (c : K) :
    Frontier.collect (xs.map fun row => (f row.1,c*row.2)) =
      c • Frontier.collect (xs.map fun row => (f row.1,row.2)) := by
  induction xs with
  | nil => simp
  | cons row xs ih =>
    simp [Frontier.collect_cons, ih, smul_add, Finsupp.smul_single, smul_eq_mul]

theorem sequenceMap_cons {S : Type*} (kernel : S → S →₀ K)
    (rest : List (S → S →₀ K)) (f : S →₀ K) :
    sequenceMap (kernel::rest) f = sequenceMap rest (Frontier.step kernel f) := rfl

/-- Equality with the production `range(n-1)` loop, including every mutation
of the preceding channel. The recursion is a proof device, not a different
coefficient evaluator: both sides use exactly the same callback. -/
theorem schedule_eq_rows (candidates : C → C → C → C → List C)
    (coefficient : C → C → C → C → C → C → K)
    (fallback u b y : C) (steps : List (C × C))
    (before done : List C) (outside : Key C)
    (hlen : before.length=done.length+1)
    (hu : outside.1.getLastD fallback=u)
    (hz : outside.2.headD fallback=lastRoot y steps)
    (hb : (if done.length=0 then before.headD fallback
      else done.getD (done.length-1) fallback)=b) :
    sequenceMap ((List.range' done.length steps.length).map
      (stageKernel fallback (before++steps.map Prod.fst) outside candidates coefficient))
      (Finsupp.single (done++oldChannels y steps) 1) =
    Frontier.collect ((rows candidates coefficient u b y steps).map fun row => (done++row.1,row.2)) := by
  induction steps generalizing before done b y with
  | nil => simp [sequenceMap, rows, oldChannels, Frontier.collect]
  | cons edge rest ih =>
    rcases edge with ⟨c,z⟩
    simp only [List.length_cons, List.range'_succ, List.map_cons, sequenceMap_cons, Frontier.step, Finsupp.linearCombination_single,
      one_smul, oldChannels]
    rw [cursor_kernel candidates coefficient fallback u b y c z before done rest outside hlen hu hz hb]
    rw [map_collect]
    have heach : ∀ e, sequenceMap ((List.range' (done.length+1) rest.length).map
        (stageKernel fallback (before++c::rest.map Prod.fst) outside candidates coefficient))
        (Finsupp.single ((done++[e])++oldChannels z rest) 1) =
      Frontier.collect ((rows candidates coefficient u e z rest).map fun row =>
        ((done++[e])++row.1,row.2)) := by
      intro e
      have hn : (before++[c]).length=(done++[e]).length+1 := by simp [hlen]
      have hp : (if (done++[e]).length=0 then (before++[c]).headD fallback
          else (done++[e]).getD ((done++[e]).length-1) fallback)=e := by
        simp [List.length_append]
      simpa only [List.length_append, List.length_singleton, List.append_assoc,
        List.singleton_append] using ih e z (before++[c]) (done++[e]) hn hz hp
    simp only [List.map_map, Function.comp_def]
    simp_rw [heach]
    simp only [rows, List.map_flatMap, collect_flatMap, List.map_map,
      Function.comp_def, List.append_assoc, List.singleton_append]
    congr 1
    apply List.map_congr_left
    intro e _
    exact (collect_map_scale (rows candidates coefficient u e z rest) (fun es => done++e::es)
      (coefficient u b y c z e)).symm

end
end JonesRec.SkeinUV.FusionRecursion
#print axioms JonesRec.SkeinUV.FusionRecursion.cursor_parameters
#print axioms JonesRec.SkeinUV.FusionRecursion.schedule_eq_rows

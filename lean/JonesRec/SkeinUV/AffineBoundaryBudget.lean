import JonesRec.SkeinUV.AffineFusionTransport
import JonesRec.SkeinUV.ProducerUV

namespace JonesRec.SkeinUV.Producer.Affine
noncomputable section

private theorem crossing_budget (colors : List Label) (k : ℕ) (sign : Bool)
    (hk : 1≤k) (hbound : k<colors.length) :
    variableCount (Producer.nextColors geometry colors (.crossing k sign))=variableCount colors := by
  obtain ⟨a,b,rest,he⟩ : ∃ a b rest, colors.drop (k-1)=a::b::rest := by
    have hl : 2≤(colors.drop (k-1)).length := by simp only [List.length_drop]; omega
    cases hd : colors.drop (k-1) with
    | nil => simp [hd] at hl
    | cons a tail =>
      cases tail with
      | nil => simp [hd] at hl
      | cons b rest => exact ⟨a,b,rest,rfl⟩
  have hsplit : colors=colors.take (k-1)++a::b::rest := by rw [← he,List.take_append_drop]
  have hp : (colors.take (k-1)).length=k-1 := by simp only [List.length_take]; omega
  generalize hpre : colors.take (k-1)=pre at hsplit hp
  rw [hsplit]
  have hk' : k=pre.length+1 := by omega
  rw [hk']
  have hga : (pre++a::b::rest).getD pre.length geometry.zero=a := by simp
  have hgb : (pre++a::b::rest).getD (pre.length+1) geometry.zero=b := by simp
  simp only [Producer.nextColors,Nat.add_sub_cancel]
  rw [hgb,hga]
  simp [variableCount,List.drop_append,
    show pre.length+1+1-pre.length=2 by omega,
    List.drop_eq_nil_of_le (show pre.length≤pre.length+1+1 by omega),
    List.countP_append,add_comm,add_left_comm,add_assoc] <;>
    simp only [List.countP_cons] <;> omega

theorem nextColors_budget (colors : List Label) (e : Morse.Event)
    (allowed : eventAllowed colors e=true) :
    variableCount (Producer.nextColors geometry colors e)≤variableCount colors := by
  cases e with
  | crossing k sign =>
    have hk := of_decide_eq_true allowed
    exact (crossing_budget colors k sign hk.1 hk.2).le
  | cup p =>
    have hone : (!decide (IsConstant geometry.one))=false := by decide
    have he : variableCount (Producer.nextColors geometry colors (.cup p))=
        variableCount (colors.take p++colors.drop p) := by
      simp only [Producer.nextColors,variableCount,List.countP_append,List.countP_cons,hone,
        Bool.false_eq_true,if_false,List.countP_nil,zero_add,add_zero]
    rw [he,List.take_append_drop]
  | cap p =>
    have hs := (List.drop_sublist 2 (colors.drop p)).append_left (colors.take p)
    have hsub : (colors.take p++colors.drop (p+2)).Sublist colors := by
      simpa only [List.drop_drop,List.take_append_drop] using hs
    exact hsub.countP_le
  | block p n => simp [eventAllowed] at allowed

theorem boundary_budget (colors finish : List Label) (events : List Morse.Event)
    (accepted : boundary colors events=some finish) : variableCount finish≤variableCount colors := by
  induction events generalizing colors with
  | nil =>
    simp only [boundary,Option.some.injEq] at accepted
    subst finish
    exact le_rfl
  | cons e es ih =>
    change (if eventAllowed colors e then boundary (Producer.nextColors geometry colors e) es
      else none)=some finish at accepted
    by_cases ha : eventAllowed colors e=true
    · rw [if_pos ha] at accepted
      exact (ih _ accepted).trans (nextColors_budget colors e ha)
    · simp [ha] at accepted

/-- Compressing a prefix tree cannot create an additional variable colour. -/
theorem Chain.variableCount {x z : Label} {cs ns : List Label} (h : Chain x cs ns z)
    (suffix : List Label) : variableCount (z::suffix)≤variableCount (x::cs++suffix) := by
  induction h with
  | nil => exact le_rfl
  | @cons x c i z cs ns hadm tail ih =>
    exact ih.trans (compress_variableCount x c i (cs++suffix) hadm)

/-- The actual public initial frontier has admissible support and at most
 two nonconstant boundary colours. No trace data are supplied. -/
theorem initial_support : Valid root [colour,colour] [root] := by
  refine .cons ?_ (.cons ?_ (.nil root))
  · norm_num [colour,Label.LexNonnegative]
  · decide

theorem initial_budget : variableCount [colour,colour]≤2 := by decide

/-- Every accepted source traversal inherits both invariants from the literal
public initial state. This includes closing and reopening the empty boundary. -/
theorem initial_serial_support {K : Type*} [CommRing K] (s : Scalars Label K)
    (events : List Morse.Event) (finish : List Label)
    (accepted : boundary [colour,colour] events=some finish) :
    (Producer.serial geometry s [colour,colour] events [([root],1)]).1=finish ∧
      variableCount finish≤2 ∧
      ∀ row∈(Producer.serial geometry s [colour,colour] events [([root],1)]).2,
        Valid root finish row.1 := by
  have hi : ∀ row∈([([root],(1:K))] : Paths Label K), Valid root [colour,colour] row.1 := by
    intro row hr
    simp only [List.mem_singleton] at hr
    subst row
    exact initial_support
  obtain ⟨he,hv⟩ := serial_preserves s events accepted [([root],1)] hi
  exact ⟨he,(boundary_budget _ _ _ accepted).trans initial_budget,hv⟩

end
end JonesRec.SkeinUV.Producer.Affine
#print axioms JonesRec.SkeinUV.Producer.Affine.initial_serial_support

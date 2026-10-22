import JonesRec.SkeinUV.SerialSupport

/-! Automatic traces and native correctness from the initial fusion path. -/
namespace JonesRec.SkeinUV.Serial
open JonesRec.TLC
noncomputable section
universe u
variable {K : Type*} [Field K]

def AdmissibleFrontier (root : ℕ) (colors : List ℕ) (f : List ℕ →₀ K) : Prop :=
  ∀ ns ∈ f.support, Valid root colors ns

theorem action_preserves (A : K) (root : ℕ) (a : Morse.Action) (f : List ℕ →₀ K)
    (h : AdmissibleFrontier root a.input f) :
    AdmissibleFrontier root a.output (step A a.input a.event f) := by
  change step A a.input a.event f ∈ Finsupp.supported K K {ns | Valid root a.output ns}
  rw [step,Frontier.step,Finsupp.linearCombination_apply]
  apply Submodule.sum_mem
  intro ns hns
  apply Submodule.smul_mem
  intro dest hd
  exact kernel_preserves A root a ns (h ns hns) hd

theorem step_preserves (A : K) (root : ℕ) {before : List ℕ} {e : Morse.Event}
    (st : Morse.Step before e) (f : List ℕ →₀ K) (h : AdmissibleFrontier root before f) :
    AdmissibleFrontier root st.after (step A before e f) := by
  rcases st with ⟨a,ha,he⟩
  subst before e
  exact action_preserves A root a f h

/-- No trace certificate is supplied: it is constructed by induction over the
actual accepted program, preserving every nonzero sparse destination. -/
theorem trace_of_admissible (A : K) (root : ℕ) {before after : List ℕ} {events : List Morse.Event}
    (p : Morse.Program before events after) (f : List ℕ →₀ K)
    (h : AdmissibleFrontier root before f) : Trace A root p f := by
  induction p generalizing f with
  | nil colors => exact .nil colors f
  | cons st accepted tail ih =>
    refine .cons st accepted tail f ?_ (ih _ (step_preserves A root st f h))
    intro ns hns
    apply row_case_of_valid
    rw [st.input_eq]
    exact h ns hns

theorem run_preserves (A : K) (root : ℕ) {before after : List ℕ} {events : List Morse.Event}
    (p : Morse.Program before events after) (f : List ℕ →₀ K)
    (h : AdmissibleFrontier root before f) : AdmissibleFrontier root after (run A p f) := by
  induction p generalizing f with
  | nil => exact h
  | cons st accepted tail ih => exact ih _ (step_preserves A root st f h)

/-- Native correctness for any accepted program from an admissible initial
frontier. All intermediate row cases and support invariants are derived. -/
theorem run_correct (T : TLCat.{u} K) (D : T.Dagger) (hδ : T.δ ≠ 0)
    (A : K) (hA : A ≠ 0) (h4 : A^(2:ℤ)-A^(-2:ℤ) ≠ 0) (hδA : T.HδB A)
    (hΔ : ∀ k, JW.Δ T.δ k ≠ 0) (root : ℕ) {before after : List ℕ} {events : List Morse.Event}
    (p : Morse.Program before events after) (f : List ℕ →₀ K)
    (h : AdmissibleFrontier root before f) :
    Morse.frontierValue T hδ root after (run A p f) =
      T.comp (Morse.native T A p) (Morse.frontierValue T hδ root before f) :=
  run_sound T D hδ A hA h4 hδA hΔ root p f (trace_of_admissible A root p f h)

theorem run_correct_of_supported (T : TLCat.{u} K) (D : T.Dagger) (hδ : T.δ ≠ 0)
    (A : K) (hA : A ≠ 0) (h4 : A^(2:ℤ)-A^(-2:ℤ) ≠ 0) (hδA : T.HδB A)
    (hΔ : ∀ k, JW.Δ T.δ k ≠ 0) (root : ℕ) {before after : List ℕ} {events : List Morse.Event}
    (p : Morse.Program before events after) (f : List ℕ →₀ K)
    (h : ∀ ns ∈ f.support, Morse.Supported root before ns) :
    Morse.frontierValue T hδ root after (run A p f) =
      T.comp (Morse.native T A p) (Morse.frontierValue T hδ root before f) :=
  run_correct T D hδ A hA h4 hδA hΔ root p f (fun ns hn => Valid.of_supported (h ns hn))

theorem initial_admissible (a root : ℕ) (h : TLCat.Adm a a root) :
    AdmissibleFrontier root [a,a] (Finsupp.single [root] (1:K)) := by
  intro ns hn
  have he : ns=[root] := by simpa using Finsupp.support_single_subset hn
  subst ns
  exact .cons (.cons h (.nil root))

/-- Production prefix/exterior closure, requiring only initial admissibility
and the usual native scalar hypotheses, never supplied intermediate traces. -/
theorem production_correct (T : TLCat.{u} K) (D : T.Dagger) (hδ : T.δ ≠ 0)
    (A : K) (hA : A ≠ 0) (h4 : A^(2:ℤ)-A^(-2:ℤ) ≠ 0) (hδA : T.HδB A)
    (hΔ : ∀ k, JW.Δ T.δ k ≠ 0) {a : ℕ} {events : List Morse.Event}
    (p : Morse.Pieces [a,a] events) (root : ℕ) (hroot : TLCat.Adm a a root) :
    T.comp (D.dag (Morse.frontierValue T hδ root p.boundary (run A p.right (Finsupp.single [root] 1))))
      (Morse.frontierValue T hδ root p.boundary (run A p.left (Finsupp.single [root] 1))) =
    T.comp (D.dag (T.Vg a a root)) (T.comp (p.closed T D A) (T.Vg a a root)) :=
  compiled_pieces_sound T D hδ A hA h4 hδA hΔ p root
    (trace_of_admissible A root p.left _ (initial_admissible a root hroot))
    (trace_of_admissible A root p.right _ (initial_admissible a root hroot))

end
end JonesRec.SkeinUV.Serial
#print axioms JonesRec.SkeinUV.Serial.trace_of_admissible
#print axioms JonesRec.SkeinUV.Serial.run_preserves
#print axioms JonesRec.SkeinUV.Serial.run_correct
#print axioms JonesRec.SkeinUV.Serial.production_correct

namespace JonesRec.SkeinUV.Serial
open JonesRec.TLC

theorem Valid.invariants {root : ℕ} {colors ns : List ℕ} (h : Valid root colors ns) :
    ns.length=colors.length-1 ∧ (Morse.serialTree colors ns).Admissible ∧
      (Morse.serialTree colors ns).colour=root := by
  cases h with
  | empty => exact ⟨rfl,trivial,rfl⟩
  | @cons a z cs ns path =>
    have ht := path.tree_admissible (.leaf a) rfl trivial
    exact ⟨by simpa using path.length.symm,ht⟩

noncomputable section
variable {K : Type*} [Field K]

theorem output_invariants (A : K) (root : ℕ) {before after : List ℕ} {events : List Morse.Event}
    (p : Morse.Program before events after) (f : List ℕ →₀ K)
    (h : AdmissibleFrontier root before f) :
    ∀ ns ∈ (run A p f).support, ns.length=after.length-1 ∧
      (Morse.serialTree after ns).Admissible ∧ (Morse.serialTree after ns).colour=root := by
  intro ns hn
  exact ((run_preserves A root p f h) ns hn).invariants

end
end JonesRec.SkeinUV.Serial
#print axioms JonesRec.SkeinUV.Serial.output_invariants

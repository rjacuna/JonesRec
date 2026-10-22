import JonesRec.SkeinUV.SerialHeadCap
import JonesRec.SkeinUV.SerialLayoutCoverage

/-! Structural row certificates compose the literal runtime through the checked
Morse compiler. Certificates contain tuple layouts and admissibility only;
no native equality is supplied by callers. -/
namespace JonesRec.SkeinUV.Serial
open JonesRec.TLC
noncomputable section
universe u
variable {K : Type*} [Field K]

inductive RowCase : ℕ → Morse.Action → List ℕ → Prop where
  | crossing (s : CrossingLayout) (i : ℕ) (sign : Bool)
      (hi : TLCat.Adm s.prefixTree.colour s.a i ∧ TLCat.Adm i s.b s.terminal) :
      RowCase s.root (s.action sign) (s.state i)
  | cup (s : InsertionLayout) : RowCase s.root s.cupAction s.sourceState
  | cap (s : InsertionLayout) (i : ℕ)
      (hi : TLCat.Adm s.prefixTree.colour 1 i ∧ TLCat.Adm i 1 s.prefixTree.colour) :
      RowCase s.root s.capAction (s.targetState i)
  | head_crossing (s : PairLayout) (sign : Bool) : RowCase s.root (s.action sign) s.state
  | head_cup (s : HeadInsertion) : RowCase s.root s.cupAction s.source.sourceState
  | head_cap (s : HeadInsertion) : RowCase s.root s.capAction (s.target.state 0)
  | rejected_cap (s : InsertionLayout) (i y : ℕ)
      (hi : TLCat.Adm s.prefixTree.colour 1 i ∧ TLCat.Adm i 1 y) (hy : y≠s.prefixTree.colour) :
      RowCase (s.rejected y).root s.capAction ((s.rejected y).state i)
  | rejected_head_cap (z : ℕ) (es : List (ℕ × ℕ)) (hz : z≠0) :
      RowCase (capHead z es).root (capHeadAction es) (capHead z es).state
  | empty_cap : RowCase 0 (capHeadAction []) [0]
  | empty_cup : RowCase 0 (.cup [] []) []

theorem row_sound (T : TLCat.{u} K) (D : T.Dagger) (hδ : T.δ ≠ 0)
    (A : K) (hA : A ≠ 0) (h4 : A^(2:ℤ)-A^(-2:ℤ) ≠ 0) (hδA : T.HδB A)
    (hΔ : ∀ k, JW.Δ T.δ k ≠ 0) {root : ℕ} {a : Morse.Action} {ns : List ℕ}
    (h : RowCase root a ns) :
    Frontier.denote (Morse.basis T hδ root a.output) (kernel A a.input a.event ns) =
      T.comp (a.code.eval T A) (Morse.basis T hδ root a.input ns) := by
  cases h with
  | crossing s i sign hi => exact s.action_sound T D hδ A hA h4 hδA hΔ i sign hi
  | cup s => exact s.cup_action_sound T D hδ A hA h4 hδA hΔ
  | cap s i hi => exact s.cap_action_sound T D hδ A hA h4 hδA hΔ i hi
  | head_crossing s sign => exact s.crossing_sound T hδ A hA hδA hΔ sign
  | head_cup s => exact s.cup_sound T A hδ hΔ
  | head_cap s => exact s.cap_sound T hδ A hA h4 hδA hΔ
  | rejected_cap s i y hi hy => exact s.rejected_action_sound T D hδ A hA h4 hδA hΔ i y hi hy
  | rejected_head_cap z es hz => exact cap_head_rejected T D hδ A hΔ z es hz
  | empty_cap => exact cap_empty_sound T hδ A hA h4 hδA hΔ
  | empty_cup => exact cup_empty_sound T hδ A hΔ

theorem step_row_sound (T : TLCat.{u} K) (D : T.Dagger) (hδ : T.δ ≠ 0)
    (A : K) (hA : A ≠ 0) (h4 : A^(2:ℤ)-A^(-2:ℤ) ≠ 0) (hδA : T.HδB A)
    (hΔ : ∀ k, JW.Δ T.δ k ≠ 0) (root : ℕ) {before : List ℕ} {e : Morse.Event}
    (st : Morse.Step before e) (ns : List ℕ) (h : RowCase root st.action ns) :
    Frontier.denote (Morse.basis T hδ root st.after) (kernel A before e ns) =
      T.comp (st.code.eval T A) (Morse.basis T hδ root before ns) := by
  rcases st with ⟨a,ha,he⟩
  subst before e
  convert row_sound T D hδ A hA h4 hδA hΔ h using 1 <;>
    simp [Morse.Step.code,Morse.Step.after,Morse.Code.eval,T.eqH_self,T.comp_id,T.comp_assoc] <;> rfl

theorem step_sound (T : TLCat.{u} K) (D : T.Dagger) (hδ : T.δ ≠ 0)
    (A : K) (hA : A ≠ 0) (h4 : A^(2:ℤ)-A^(-2:ℤ) ≠ 0) (hδA : T.HδB A)
    (hΔ : ∀ k, JW.Δ T.δ k ≠ 0) (root : ℕ) {before : List ℕ} {e : Morse.Event}
    (st : Morse.Step before e) (f : List ℕ →₀ K)
    (h : ∀ ns ∈ f.support, RowCase root st.action ns) :
    Morse.frontierValue T hδ root st.after (step A before e f) =
      T.comp (st.code.eval T A) (Morse.frontierValue T hδ root before f) := by
  let L := (Frontier.denote (Morse.basis T hδ root st.after)).comp (step A before e)
  let R := (T.compL (st.code.eval T A)).comp (Frontier.denote (Morse.basis T hδ root before))
  change L f=R f
  rw [FuseLocal.linear_expansion L f,FuseLocal.linear_expansion R f]
  apply Finset.sum_congr rfl
  intro ns hns
  apply congrArg (fun v => f ns • v)
  change Frontier.denote (Morse.basis T hδ root st.after)
    (step A before e (Finsupp.single ns 1)) =
    T.comp (st.code.eval T A) (Frontier.denote (Morse.basis T hδ root before) (Finsupp.single ns 1))
  simp only [step,Frontier.step,Finsupp.linearCombination_single,one_smul,
    Frontier.denote,Finsupp.linearCombination_single]
  exact step_row_sound T D hδ A hA h4 hδA hΔ root st ns (h ns hns)

def run (A : K) {before after : List ℕ} {events : List Morse.Event} :
    Morse.Program before events after → (List ℕ →₀ K) → (List ℕ →₀ K)
  | .nil _, f => f
  | @Morse.Program.cons before _ e _ st _ tail, f => run A tail (step A before e f)

inductive Trace (A : K) (root : ℕ) :
    {before after : List ℕ} → {events : List Morse.Event} →
      Morse.Program before events after → (List ℕ →₀ K) → Prop where
  | nil (colors : List ℕ) (f : List ℕ →₀ K) : Trace A root (.nil colors) f
  | cons {before after : List ℕ} {e : Morse.Event} {events : List Morse.Event}
      (st : Morse.Step before e) (accepted : Morse.decode before e=some st)
      (tail : Morse.Program st.after events after) (f : List ℕ →₀ K)
      (rows : ∀ ns ∈ f.support, RowCase root st.action ns)
      (rest : Trace A root tail (step A before e f)) :
      Trace A root (.cons st accepted tail) f

theorem run_sound (T : TLCat.{u} K) (D : T.Dagger) (hδ : T.δ ≠ 0)
    (A : K) (hA : A ≠ 0) (h4 : A^(2:ℤ)-A^(-2:ℤ) ≠ 0) (hδA : T.HδB A)
    (hΔ : ∀ k, JW.Δ T.δ k ≠ 0) (root : ℕ) {before after : List ℕ} {events : List Morse.Event}
    (p : Morse.Program before events after) (f : List ℕ →₀ K) (h : Trace A root p f) :
    Morse.frontierValue T hδ root after (run A p f) =
      T.comp (Morse.native T A p) (Morse.frontierValue T hδ root before f) := by
  induction h with
  | nil colors f =>
    change _ = T.comp (T.id colors.sum) _
    exact (T.id_comp _).symm
  | cons st accepted tail f rows rest ih =>
    rw [run,ih,step_sound T D hδ A hA h4 hδA hΔ root st f rows]
    exact (T.comp_assoc _ _ _).symm

end
end JonesRec.SkeinUV.Serial
#print axioms JonesRec.SkeinUV.Serial.run_sound

namespace JonesRec.SkeinUV.Serial
open JonesRec.TLC
noncomputable section
universe u
variable {K : Type*} [Field K]

theorem compiled_pieces_sound (T : TLCat.{u} K) (D : T.Dagger) (hδ : T.δ ≠ 0)
    (A : K) (hA : A ≠ 0) (h4 : A^(2:ℤ)-A^(-2:ℤ) ≠ 0) (hδA : T.HδB A)
    (hΔ : ∀ k, JW.Δ T.δ k ≠ 0) {a : ℕ} {events : List Morse.Event}
    (p : Morse.Pieces [a,a] events) (root : ℕ)
    (hl : Trace A root p.left (Finsupp.single [root] 1))
    (hr : Trace A root p.right (Finsupp.single [root] 1)) :
    T.comp (D.dag (Morse.frontierValue T hδ root p.boundary (run A p.right (Finsupp.single [root] 1))))
      (Morse.frontierValue T hδ root p.boundary (run A p.left (Finsupp.single [root] 1))) =
    T.comp (D.dag (T.Vg a a root)) (T.comp (p.closed T D A) (T.Vg a a root)) := by
  rw [run_sound T D hδ A hA h4 hδA hΔ root p.left _ hl,
    run_sound T D hδ A hA h4 hδA hΔ root p.right _ hr,
    Morse.frontierValue_initial T hδ a root (fun k _ => hΔ k)]
  simp only [D.dag_comp,Morse.Pieces.closed,Morse.Pieces.prefixMap,Morse.Pieces.exterior,T.comp_assoc]
  exact congrArg (fun v => T.comp (D.dag (T.Vg a a root)) v)
    (T.comp_assoc (D.dag (Morse.native T A p.right)) (Morse.native T A p.left) (T.Vg a a root)).symm

end
end JonesRec.SkeinUV.Serial
#print axioms JonesRec.SkeinUV.Serial.compiled_pieces_sound

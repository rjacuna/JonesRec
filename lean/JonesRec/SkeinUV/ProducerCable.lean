import JonesRec.SkeinUV.CableCompiler
import JonesRec.SkeinUV.ProducerDictionary

/-! The complete integer producer uses the equal-color cable-cap compiler.
Its tuple updates and sparse accumulation retain the existing runtime formulas. -/
namespace JonesRec.SkeinUV.Morse.Cable
noncomputable section
variable {K : Type*} [Field K]

def run (A : K) {before after : List ℕ} {events : List Event} :
    Program before events after → (List ℕ →₀ K) → List ℕ →₀ K
  | .nil _, f => f
  | @Program.cons before _ e _ _ _ tail, f => run A tail (Serial.step A before e f)

end
end JonesRec.SkeinUV.Morse.Cable

namespace JonesRec.SkeinUV.Producer
open FuseLocal
noncomputable section
variable {K : Type*} [Field K]

theorem nextColors_cableAction (action : Morse.Cable.Action) :
    nextColors nativeGeometry action.input action.event=action.output := by
  cases action with
  | ordinary action => exact nextColors_action action
  | cap l a r =>
    simp [nextColors,nativeGeometry,Morse.Cable.Action.input,Morse.Cable.Action.output,
      Morse.Cable.Action.event,List.drop_append]

theorem nextColors_cableStep {before : List ℕ} {e : Morse.Event} (st : Morse.Cable.Step before e) :
    nextColors nativeGeometry before e=st.after := by
  rcases st with ⟨a,ha,he⟩
  subst before e
  exact nextColors_cableAction a

theorem serial_cable (A : K) (a root : ℕ) {before after : List ℕ} {events : List Morse.Event}
    (p : Morse.Cable.Program before events after) (paths : Paths ℕ K) :
    (serial nativeGeometry (nativeScalars A a root) before events paths).1=after ∧
    Frontier.collect (serial nativeGeometry (nativeScalars A a root) before events paths).2=
      Morse.Cable.run A p (Frontier.collect paths) := by
  induction p generalizing paths with
  | nil => exact ⟨rfl,rfl⟩
  | cons st accepted tail ih =>
    simp only [serial,Morse.Cable.run,nextColors_cableStep st]
    obtain ⟨hc,hv⟩ := ih (expand (fun state => serialRows nativeGeometry (nativeScalars A a root) _ state _) paths)
    refine ⟨hc,?_⟩
    rw [hv,collect_expand]
    simp only [serialRows_native]
    rfl

def cableColumns (A : K) (a root : ℕ) {initial colors : List ℕ} {left right : List Morse.Event}
    (lp : Morse.Cable.Program initial left colors) (rp : Morse.Cable.Program initial right colors)
    (p n : ℕ) (framing : ℤ) (count : ℕ) : List K :=
  (List.range count).map fun power =>
    diagonal (fun state => (nativeScalars A a root).norm colors state p n *
      (nativeScalars A a root).eigen (blockChannel nativeGeometry colors state p n)^power *
      (nativeScalars A a root).frame framing)
      (FuseLocal.fuseLocal 0 colors p n integerCandidates (Engine.recouple A)
        (Morse.Cable.run A lp (Finsupp.single [root] 1)))
      (FuseLocal.fuseLocal 0 colors p n integerCandidates (Engine.recouple A)
        (Morse.Cable.run A rp (Finsupp.single [root] 1)))

theorem columns_cable (A : K) (a root : ℕ) {initial colors : List ℕ} {left right : List Morse.Event}
    (lp : Morse.Cable.Program initial left colors) (rp : Morse.Cable.Program initial right colors)
    (p n : ℕ) (framing : ℤ) (count : ℕ) (hb : ((colors.drop p).take n).length=n) :
    columns nativeGeometry (nativeScalars A a root) initial left right root p n framing count=
      cableColumns A a root lp rp p n framing count := by
  have hl := serial_cable A a root lp [([root],1)]
  have hr := serial_cable A a root rp [([root],1)]
  unfold columns cableColumns
  simp only [hl.1,hr.1]
  apply List.map_congr_left
  intro power hp
  rw [moment_dictionary,fuse_collect _ _ _ _ _ _ hb,fuse_collect _ _ _ _ _ _ hb]
  simp only [hl.2,hr.2,Frontier.collect_cons,Frontier.collect_nil,add_zero]
  rfl

end
end JonesRec.SkeinUV.Producer
#print axioms JonesRec.SkeinUV.Producer.columns_cable

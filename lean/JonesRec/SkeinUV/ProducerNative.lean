import JonesRec.SkeinUV.ProducerKernel

/-! The coefficient-polymorphic producer instantiated with native integer
scalars. The serial interpreter is identified with the already-proved native
Morse compiler, including sparse accumulation and every accepted event. -/
namespace JonesRec.SkeinUV.Producer
open FusionSequence FuseLocal JonesRec.TLC
noncomputable section
variable {K : Type*} [Field K]

def nativeGeometry : Geometry ℕ := ⟨0,1,integerCandidates⟩

def nativeScalars (A : K) (a root : ℕ) : Scalars ℕ K where
  recouple := Engine.recouple A
  twist := Engine.twist A
  delta := Engine.loop A
  norm colors state p n :=
    match ProductionTree.decode colors state p n with
    | none => 0
    | some t => t.normProduct (Engine.theta A) (Engine.loop A) *
      (Engine.loop A root / Engine.theta A a a root)
  eigen ch := -Engine.casimir A ch
  frame f := (-A^3)^f

theorem serialRows_native (A : K) (a root : ℕ) (colors state : List ℕ) (event : Morse.Event) :
    serialRows nativeGeometry (nativeScalars A a root) colors state event =
      Serial.rows A colors state event := by
  have hsum (x b c y i j : ℕ) (sign : Bool) :
      ((integerCandidates b c x y).map fun e =>
        Engine.recouple A x b i c y e * Engine.twist A b c e sign * Engine.recouple A c b e y x j).sum =
        Serial.exchange A x b c y sign i j := by
    rw [← List.sum_toFinset _ (integerCandidates_nodup b c x y)]
    exact (Serial.exchange_filtered A x b c y sign i j).symm
  cases event with
  | crossing k sign => simp [serialRows,Serial.rows,nativeGeometry,nativeScalars,hsum]
  | cup p => simp [serialRows,Serial.rows,nativeGeometry,nativeScalars]
  | cap p => simp [serialRows,Serial.rows,nativeGeometry,nativeScalars]
  | block p n => rfl

theorem nextColors_action (action : Morse.Action) :
    nextColors nativeGeometry action.input action.event=action.output := by
  cases action with
  | cup l r => simp [nextColors,nativeGeometry,Morse.Action.input,Morse.Action.output,Morse.Action.event]
  | cap l r => simp [nextColors,nativeGeometry,Morse.Action.input,Morse.Action.output,Morse.Action.event,List.drop_append]
  | crossing l a b r sign =>
    simp [nextColors,nativeGeometry,Morse.Action.input,Morse.Action.output,Morse.Action.event,
      List.getD_append_right,List.drop_append,show l.length+1-1=l.length by omega]
    rw [List.drop_eq_nil_of_le (by omega)]
    simp [show l.length+1+1-l.length=2 by omega]

theorem nextColors_step {colors : List ℕ} {event : Morse.Event} (st : Morse.Step colors event) :
    nextColors nativeGeometry colors event=st.after := by
  rcases st with ⟨action,hi,he⟩
  subst colors event
  exact nextColors_action action

theorem collect_expand (kernel : List ℕ → Paths ℕ K) (paths : Paths ℕ K) :
    Frontier.collect (expand kernel paths)=Frontier.step (fun state => Frontier.collect (kernel state)) (Frontier.collect paths) :=
  Frontier.expand_correct kernel paths

theorem serial_native (A : K) (a root : ℕ) {before after : List ℕ} {events : List Morse.Event}
    (program : Morse.Program before events after) (paths : Paths ℕ K) :
    (serial nativeGeometry (nativeScalars A a root) before events paths).1=after ∧
    Frontier.collect (serial nativeGeometry (nativeScalars A a root) before events paths).2 =
      Serial.run A program (Frontier.collect paths) := by
  induction program generalizing paths with
  | nil => exact ⟨rfl,rfl⟩
  | @cons before middle e events st accepted tail ih =>
    simp only [serial,Serial.run,nextColors_step st]
    obtain ⟨hc,hv⟩ := ih (expand (fun state => serialRows nativeGeometry (nativeScalars A a root) before state e) paths)
    refine ⟨hc,?_⟩
    rw [hv,collect_expand]
    simp only [serialRows_native]
    rfl

/-- No trace or support certificate is required from the exporter: accepted
Morse compilation and initial admissibility supply both automatically. -/
theorem serial_native_tangle (A : K) (a root : ℕ) {before after : List ℕ} {events : List Morse.Event}
    (program : Morse.Program before events after) (paths : Paths ℕ K)
    (T : TLCat K) (D : T.Dagger) (hδ : T.δ≠0) (hA : A≠0)
    (h4 : A^(2:ℤ)-A^(-2:ℤ)≠0) (hδA : T.HδB A) (hΔ : ∀ k, JW.Δ T.δ k≠0)
    (hinit : Serial.AdmissibleFrontier root before (Frontier.collect paths)) :
    Morse.frontierValue T hδ root after
      (Frontier.collect (serial nativeGeometry (nativeScalars A a root) before events paths).2) =
      T.comp (Morse.native T A program) (Morse.frontierValue T hδ root before (Frontier.collect paths)) := by
  rw [(serial_native A a root program paths).2]
  exact Serial.run_correct T D hδ A hA h4 hδA hΔ root program _ hinit

end
end JonesRec.SkeinUV.Producer
#print axioms JonesRec.SkeinUV.Producer.serial_native_tangle

import JonesRec.SkeinUV.AffineReplayNative
import JonesRec.SkeinUV.AffineColumnTransport

namespace JonesRec.SkeinUV.Producer.Affine
open RationalReplay RationalReplay.Wire
noncomputable section

private theorem mapM_eventually {α β : Type*} (xs : List α) (ys : List β) (f : α → Option β)
    (accepted : xs.mapM f=some ys) (value : β → ℤ → ℤ → FormalField)
    (reference : α → ℤ → ℤ → FormalField)
    (h : ∀ x∈xs, ∀ y, f x=some y → ∃ B : ℤ, ∀ bv≥B, ∃ low : ℤ, ∀ av≥low,
      value y av bv=reference x av bv) :
    ∃ B : ℤ, ∀ bv≥B, ∃ low : ℤ, ∀ av≥low,
      ys.map (fun y => value y av bv)=xs.map (fun x => reference x av bv) := by
  induction xs generalizing ys with
  | nil =>
    simp at accepted
    subst ys
    exact ⟨0,fun _ _ => ⟨0,fun _ _ => rfl⟩⟩
  | cons x xs ih =>
    cases hx : f x with
    | none => simp [List.mapM_cons,hx] at accepted
    | some y =>
      cases ht : xs.mapM f with
      | none => simp [List.mapM_cons,hx,ht] at accepted
      | some tail =>
        simp [List.mapM_cons,hx,ht] at accepted
        subst ys
        obtain ⟨B,hB⟩ := chamber_and _ _ (h x (by simp) y hx)
          (ih tail ht (fun z hz => h z (by simp [hz])))
        refine ⟨B,fun bv hb => ?_⟩
        obtain ⟨low,hlow⟩ := hB bv hb
        exact ⟨low,fun av ha => by simp only [List.map_cons,(hlow av ha).1,(hlow av ha).2]⟩

private theorem descend_eventually (p : Wire.Fraction) (row : List ProductionPolynomial.Term)
    (accepted : Replay.descend p=some row) :
    ∃ B : ℤ, ∀ bv≥B, ∃ low : ℤ, ∀ av≥low,
      (rowExpression row).eval (evalPoly (algebraMap ℚ FormalField) Formal.A (Formal.A^av) (Formal.A^bv))=
        p.decode.eval (evalPoly (algebraMap ℚ FormalField) Formal.A (Formal.A^av) (Formal.A^bv)) := by
  have hd := Certificate.descend_correct (.constant 0 p) row accepted (algebraMap ℚ FormalField)
    Formal.A Formal.u Formal.v Formal.x Formal.x_character
  rw [Formal.eval_eq] at hd
  have he : (rowExpression row).eval formalMap=(Certificate.fractionExpression p).eval formalMap := by
    rw [rowExpression_formal,hd,Certificate.fractionExpression_eval]
    rfl
  simpa only [Certificate.fractionExpression_eval] using rational_identity_eventually _ _ he

private theorem evalScalars_queries (s : Scalars Label FormalField) :
    Syntax.evalScalars (algebraMap ℚ FormalField) (queryValue s) (Syntax.scalars Label)=s := by
  cases s
  rfl

/-- The native column semantics used for the public source job. -/
def nativeMeaning (J : Certificate.Job Label) (av bv : ℤ) : List FormalField :=
  Producer.columns nativeGeometry
    (nativeScalars (Formal.A:FormalField) (AffineRacah.natAt colour av bv)
      (AffineRacah.natAt J.diagram.root av bv))
    (J.diagram.initial.map (fun l => AffineRacah.natAt l av bv))
    J.diagram.left J.diagram.right (AffineRacah.natAt J.diagram.root av bv)
    J.diagram.position J.diagram.size J.diagram.framing J.diagram.count

/-- Checked scalars, zero-pruning replay, descent, serial steps, complete
fusion and diagonal pairing compose into the native columns. -/
theorem job_produced_native (left right : List Morse.Event) (cs : List Label)
    (position count moments : ℕ) (framing : ℤ) (bounds : BoundsTable)
    (table : Syntax.Query Label → Option Wire.Certificate)
    (arithmetic : Syntax.Expr Label → Option Wire.Fraction)
    (hl : boundary [colour,colour] left=some cs) (hr : boundary [colour,colour] right=some cs)
    (shape : 1≤position ∧ 1≤count ∧ position+count≤cs.length)
    (P : (job colour ⟨[colour,colour],left,right,root,position,count,framing,moments⟩ bounds table arithmetic).Produced) :
    ∃ B : ℤ, ∀ bv≥B, ∃ low : ℤ, ∀ av≥low,
      specializedRows P.rows av bv=
        nativeMeaning (job colour ⟨[colour,colour],left,right,root,position,count,framing,moments⟩ bounds table arithmetic) av bv := by
  let D : Certificate.Diagram Label := ⟨[colour,colour],left,right,root,position,count,framing,moments⟩
  let specs := fun q => (spec colour root bounds q).getD (.constant 0)
  let checked := checkedTable colour root bounds table
  have hb : Replay.produce specs checked arithmetic D geometry=some P.rows := P.binding
  cases hv : Replay.columns specs checked arithmetic D geometry with
  | none => simp [Replay.produce,hv] at hb
  | some values =>
    have hdesc : values.mapM Replay.descend=some P.rows := by
      simpa [Replay.produce,hv] using hb
    have hcircuit : (D.circuit geometry).mapM (Replay.eval specs checked arithmetic)=some values := hv
    have hs : ∀ e∈D.circuit geometry, ExpressionSupported e :=
      columns_syntax_support left right cs hl hr position count moments framing shape
    have hdescent := mapM_eventually values P.rows Replay.descend hdesc
      (fun row av bv => (rowExpression row).eval
        (evalPoly (algebraMap ℚ FormalField) Formal.A (Formal.A^av) (Formal.A^bv)))
      (fun p av bv => p.decode.eval
        (evalPoly (algebraMap ℚ FormalField) Formal.A (Formal.A^av) (Formal.A^bv)))
      (fun _ _ _ h => descend_eventually _ _ h)
    have hreplay := mapM_eventually (D.circuit geometry) values (Replay.eval specs checked arithmetic) hcircuit
      (fun p av bv => p.decode.eval
        (evalPoly (algebraMap ℚ FormalField) Formal.A (Formal.A^av) (Formal.A^bv)))
      (fun e av bv => e.eval (algebraMap ℚ FormalField) (queryValue
        (liftScalars (fun l => AffineRacah.natAt l av bv)
          (nativeScalars (Formal.A:FormalField) (AffineRacah.natAt colour av bv) (AffineRacah.natAt root av bv)))))
      (fun e he p hp => replay_native_eventually colour root bounds table arithmetic e p (hs e he) hp)
    obtain ⟨B,hB⟩ := chamber_and _ _ hdescent (chamber_and _ _ hreplay
      (columns_transport (K := FormalField) left right cs hl hr position count moments framing shape))
    refine ⟨B,fun bv hbound => ?_⟩
    obtain ⟨low,hlow⟩ := hB bv hbound
    refine ⟨low,fun av ha => ?_⟩
    change P.rows.map _= _
    rw [(hlow av ha).1,(hlow av ha).2.1]
    rw [show (D.circuit geometry).map (fun e => e.eval (algebraMap ℚ FormalField) (queryValue
        (liftScalars (fun l => AffineRacah.natAt l av bv)
          (nativeScalars (Formal.A:FormalField) (AffineRacah.natAt colour av bv) (AffineRacah.natAt root av bv)))))=
      Producer.columns geometry
        (liftScalars (fun l => AffineRacah.natAt l av bv)
          (nativeScalars (Formal.A:FormalField) (AffineRacah.natAt colour av bv) (AffineRacah.natAt root av bv)))
        [colour,colour] left right root position count framing moments from by
      rw [Certificate.Diagram.circuit,Syntax.columns_eval,evalScalars_queries]]
    exact (hlow av ha).2.2 _

/-- Every accepted raw source diagram produces the complete native columns.
All boundary, support and scalar hypotheses above are extracted here. -/
theorem compiled_produced_native (S : Source) (J : Certificate.Job Label)
    (compiled : S.compile=some J) (P : J.Produced) :
    ∃ B : ℤ, ∀ bv≥B, ∃ low : ℤ, ∀ av≥low,
      specializedRows P.rows av bv=nativeMeaning J av bv := by
  unfold Source.compile RawDiagram.compile at compiled
  cases hcut : Morse.cut S.diagram.events with
  | none => simp [hcut] at compiled
  | some cut =>
    cases hl : boundary [colour,colour] cut.left with
    | none => simp [hcut,hl] at compiled
    | some lc =>
      cases hr : boundary [colour,colour] (Morse.reverseEvents cut.right) with
      | none => simp [hcut,hl,hr] at compiled
      | some rc =>
        by_cases hvalid : lc=rc ∧ 1≤cut.position ∧ 1≤cut.count ∧ cut.position+cut.count≤lc.length
        · have hbound : cut.position+cut.count≤rc.length := by simpa only [hvalid.1] using hvalid.2.2.2
          simp [hcut,hl,hr,hvalid,hbound] at compiled
          subst J
          have hright : boundary [colour,colour] (Morse.reverseEvents cut.right)=some lc := by
            simpa only [hvalid.1] using hr
          exact job_produced_native cut.left (Morse.reverseEvents cut.right) lc
            cut.position cut.count S.diagram.count S.diagram.framing S.bounds S.scalars S.arithmetic
            hl hright hvalid.2 P
        · simp [hcut,hl,hr,hvalid] at compiled

end
end JonesRec.SkeinUV.Producer.Affine
#print axioms JonesRec.SkeinUV.Producer.Affine.compiled_produced_native

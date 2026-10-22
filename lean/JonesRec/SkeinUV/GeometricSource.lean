import JonesRec.SkeinUV.NativeUVLiterature
import JonesRec.SkeinUV.BlockStraightening

/-! Source provenance from a checked geometric sweep.

A production source is constructed from the geometric event windows. The
fusion marker is inserted at the selected regular cut; removing it recovers
exactly the geometric Morse word. No source-word equality is an input. -/
namespace JonesRec.SkeinUV.Projection
open SweepWindow
noncomputable section

@[simp] theorem geometricEmission_no_block {n : ℕ} (segments : Fin n → Segment)
    (w : SweepWindow n) (p k : ℕ) :
    Morse.Event.block p k ∉ geometricEmission segments w := by
  cases h : w.kind <;> simp [geometricEmission,h]

@[simp] theorem geometricWord_no_block {n : ℕ} (segments : Fin n → Segment)
    (ws : List (SweepWindow n)) (p k : ℕ) :
    Morse.Event.block p k ∉ ws.flatMap (geometricEmission segments) := by
  simp only [List.mem_flatMap,not_exists,not_and]
  intros
  exact geometricEmission_no_block _ _ _ _

/-- All geometry is retained, together with a regular fusion cut. The actual
loop-placement conditions are checked independently of scalar evaluation. -/
structure MarkedSweep where
  edges : ℕ
  diagram : SweepDiagram edges
  split : ℕ
  position : ℕ
  size : ℕ

def MarkedSweep.before (d : MarkedSweep) :=
  (d.diagram.windows.take d.split).flatMap (geometricEmission d.diagram.segments)
def MarkedSweep.after (d : MarkedSweep) :=
  (d.diagram.windows.drop d.split).flatMap (geometricEmission d.diagram.segments)
def MarkedSweep.word (d : MarkedSweep) :=
  d.before ++ Morse.Event.block d.position d.size :: d.after

/-- The marker does not change the underlying uncoloured relative tangle. -/
theorem MarkedSweep.unmarked (d : MarkedSweep) :
    d.before++d.after=d.diagram.compileMorse := by
  rw [MarkedSweep.before,MarkedSweep.after,← List.flatMap_append,List.take_append_drop]
  rfl

private theorem cut_marked (xs ys : List Morse.Event) (p k : ℕ)
    (h : ∀ a b, Morse.Event.block a b∉xs) :
    Morse.cut (xs++Morse.Event.block p k::ys)=some ⟨xs,p,k,ys⟩ := by
  induction xs with
  | nil => rfl
  | cons e es ih =>
    have he : ∀ a b, e≠Morse.Event.block a b := by
      intro a b he
      exact h a b (by simp [he])
    have ht : ∀ a b, Morse.Event.block a b∉es := by
      intro a b hm
      exact h a b (by simp [hm])
    cases e with
    | cup q => simp only [List.cons_append,Morse.cut,ih ht,Option.map_some]
    | cap q => simp only [List.cons_append,Morse.cut,ih ht,Option.map_some]
    | crossing q sign => simp only [List.cons_append,Morse.cut,ih ht,Option.map_some]
    | block a b => exact (he a b rfl).elim

/-- The existing production splitter recovers this geometric cut exactly. -/
theorem MarkedSweep.cut (d : MarkedSweep) :
    Morse.cut d.word=some ⟨d.before,d.position,d.size,d.after⟩ :=
  cut_marked _ _ _ _ (fun _ _ => geometricWord_no_block _ _ _ _)

/-- Erase only the marker, retaining every geometric event in its original
order. This is separate from evaluating any fusion coefficient. -/
def eraseMarkers : List Morse.Event → List Morse.Event :=
  List.filter (fun e => match e with | .block _ _ => false | _ => true)

private theorem eraseMarkers_eq (xs : List Morse.Event)
    (h : ∀ p k, Morse.Event.block p k∉xs) : eraseMarkers xs=xs := by
  induction xs with
  | nil => rfl
  | cons e es ih =>
    have ht : ∀ p k, Morse.Event.block p k∉es := by
      intro p k hm; exact h p k (by simp [hm])
    have he : ∀ p k, e≠Morse.Event.block p k := by
      intro p k he; exact h p k (by simp [he])
    cases e <;> simp_all [eraseMarkers]

@[simp] theorem MarkedSweep.erase_word (d : MarkedSweep) :
    eraseMarkers d.word=d.diagram.compileMorse := by
  change eraseMarkers (d.before++Morse.Event.block d.position d.size::d.after)=_
  rw [eraseMarkers,List.filter_append]
  change eraseMarkers d.before++eraseMarkers d.after=_
  have hb : eraseMarkers d.before=d.before := eraseMarkers_eq _
    (fun p k => geometricWord_no_block d.diagram.segments _ p k)
  have ha : eraseMarkers d.after=d.after := eraseMarkers_eq _
    (fun p k => geometricWord_no_block d.diagram.segments _ p k)
  rw [hb,ha,d.unmarked]

/-- Actual affine source construction: geometric windows determine the
whole instruction stream; the caller supplies only scalar proof data. -/
def MarkedSweep.source (d : MarkedSweep) (framing : ℤ) (count : ℕ)
    (bounds : Producer.Affine.BoundsTable)
    (scalars : Producer.Syntax.Query Label → Option RationalReplay.Wire.Certificate)
    (arithmetic : Producer.Syntax.Expr Label → Option RationalReplay.Wire.Fraction) :
    Producer.Affine.Source :=
  ⟨⟨d.word,framing,count⟩,bounds,scalars,arithmetic⟩

/-- The complete geometric isotopy theorem applies to the very instructions
used by the production source, after erasing its bookkeeping marker. -/
theorem MarkedSweep.source_relative (d : MarkedSweep) (valid : d.diagram.Valid) :
    ∃ target,
      ElementaryWord d.diagram.segments d.diagram.lower d.diagram.windows
        d.diagram.boundary d.diagram.boundary (eraseMarkers d.word) target ∧
      AmbientRel (fixedExterior d.diagram.lower d.diagram.upper)
        (spatialSlab d.diagram.segments d.diagram.lower d.diagram.upper) target := by
  obtain ⟨target,hw,ha,_⟩ := LiteratureInputs.diagram_to_morse_relative d.diagram valid
  exact ⟨target,by simpa only [d.erase_word] using hw,ha⟩

end
end JonesRec.SkeinUV.Projection
#print axioms JonesRec.SkeinUV.Projection.MarkedSweep.cut
#print axioms JonesRec.SkeinUV.Projection.MarkedSweep.erase_word
#print axioms JonesRec.SkeinUV.Projection.MarkedSweep.source_relative

namespace JonesRec.SkeinUV.Projection
open Producer Producer.Affine RationalReplay RationalReplay.Wire
noncomputable section

/-- Independent native evaluation of the geometric sweep with its marked
encircling cut. It does not consult reported polynomial rows or certificates. -/
def MarkedSweep.nativeValue (d : MarkedSweep) (framing : ℤ) (count : ℕ) (av bv : ℤ) :
    List RationalReplay.Wire.FormalField :=
  Producer.columns nativeGeometry
    (nativeScalars (Formal.A:RationalReplay.Wire.FormalField)
      (AffineRacah.natAt colour av bv) (AffineRacah.natAt root av bv))
    ([colour,colour].map fun l => AffineRacah.natAt l av bv)
    d.before (Morse.reverseEvents d.after) (AffineRacah.natAt root av bv)
    d.position d.size framing count

/-- Acceptance cannot substitute different pieces for the geometric word. -/
theorem MarkedSweep.compiled_native (d : MarkedSweep) (framing : ℤ) (count : ℕ)
    (bounds : BoundsTable)
    (scalars : Syntax.Query Label → Option RationalReplay.Wire.Certificate)
    (arithmetic : Syntax.Expr Label → Option RationalReplay.Wire.Fraction)
    (J : Certificate.Job Label)
    (hc : (d.source framing count bounds scalars arithmetic).compile=some J) (av bv : ℤ) :
    nativeMeaning J av bv=d.nativeValue framing count av bv := by
  change RawDiagram.compile ⟨d.word,framing,count⟩ colour root bounds scalars arithmetic=some J at hc
  unfold RawDiagram.compile at hc
  rw [d.cut] at hc
  dsimp only [Bind.bind,Option.bind] at hc
  cases hl : boundary [colour,colour] d.before with
  | none => simp [hl] at hc
  | some left =>
    rw [hl] at hc
    dsimp only [Bind.bind,Option.bind] at hc
    cases hr : boundary [colour,colour] (Morse.reverseEvents d.after) with
    | none => simp [hr] at hc
    | some right =>
      rw [hr] at hc
      dsimp only [Bind.bind,Option.bind] at hc
      split at hc
      · cases hc
        rfl
      · simp at hc

end
end JonesRec.SkeinUV.Projection
#print axioms JonesRec.SkeinUV.Projection.MarkedSweep.compiled_native

namespace JonesRec.SkeinUV.Projection
open Producer Producer.Affine RationalReplay RationalReplay.Wire
noncomputable section

/-- Every accepted output from the geometric source has the independent
native TL/6j value of that SAME sweep and marked cut, for every source row
in a single specialization chamber. No output-equality premise is used. -/
theorem MarkedSweep.produced_native (d : MarkedSweep) (framing : ℤ) (count : ℕ)
    (bounds : BoundsTable) (scalars : Syntax.Query Label → Option Wire.Certificate)
    (arithmetic : Syntax.Expr Label → Option Wire.Fraction)
    (J : Certificate.Job Label)
    (hc : (d.source framing count bounds scalars arithmetic).compile=some J)
    (P : J.Produced) :
    ∃ B : ℤ, ∀ bv≥B, ∃ low : ℤ, ∀ av≥low,
      specializedRows P.rows av bv=d.nativeValue framing count av bv := by
  obtain ⟨B,hB⟩ := compiled_produced_native
    (d.source framing count bounds scalars arithmetic) J hc P
  refine ⟨B,fun bv hb => ?_⟩
  obtain ⟨low,hLow⟩ := hB bv hb
  refine ⟨low,fun av ha => ?_⟩
  exact (hLow av ha).trans (d.compiled_native framing count bounds scalars arithmetic J hc av bv)

end
end JonesRec.SkeinUV.Projection
#print axioms JonesRec.SkeinUV.Projection.MarkedSweep.produced_native

import JonesRec.SkeinUV.RelativeAmbient

/-! Literature boundary for the diagram-to-word theorem.

The one assumed result below is the LOCAL normal form for an isolated,
generic PL tangle slab, extended to an ambient isotopy relative to its cut
planes, exterior and punctures. It combines elementary tangle straightening
(Turaev, Operator invariants of tangles and R-matrices, 1990) with relative
PL isotopy extension (Hudson, Extending Piecewise-Linear Isotopies, 1966;
Hudson, Piecewise Linear Topology, Chapter VI). The precise relative
specialization is stated as a parameter, not asserted to have been proved
in this repository or inserted as an untracked global axiom.

All finite composition, boundary fixing, and the complete compiler theorem
are proved below. No whole-diagram correctness claim is an assumed field.
-/
namespace JonesRec.SkeinUV.Projection
open SweepWindow
noncomputable section

def lineSet (p q : SpatialPoint) : Set RealPoint :=
  {r | ∃ t : ℝ, 0≤ t ∧ t≤1 ∧ segmentPoint ⟨p,q⟩ t=r}

/-- A placed elementary representative, with the actual boundary endpoints.
Common strands are chords; cups/caps are two straight legs at their shared
vertex; crossings retain their two labelled through chords and depth;
an ordinary vertex is replaced by one through chord. -/
def elementaryRepresentative {n : ℕ} (segments : Fin n → Segment) (w : SweepWindow n)
    (before after : List (Fin n)) : Set RealPoint :=
  {p | ∃ i∈before, i∈after ∧ p∈lineSet
    (atHeight (segments i).start (segments i).finish w.lower)
    (atHeight (segments i).start (segments i).finish w.upper)} ∪
  match w.kind with
  | .cup =>
    lineSet (atHeight (segments w.first).start (segments w.first).finish w.height)
      (atHeight (segments w.first).start (segments w.first).finish w.upper) ∪
    lineSet (atHeight (segments w.second).start (segments w.second).finish w.height)
      (atHeight (segments w.second).start (segments w.second).finish w.upper)
  | .cap =>
    lineSet (atHeight (segments w.first).start (segments w.first).finish w.lower)
      (atHeight (segments w.first).start (segments w.first).finish w.height) ∪
    lineSet (atHeight (segments w.second).start (segments w.second).finish w.lower)
      (atHeight (segments w.second).start (segments w.second).finish w.height)
  | .vertex =>
    lineSet (atHeight (segments w.first).start (segments w.first).finish w.lower)
      (atHeight (segments w.second).start (segments w.second).finish w.upper)
  | .crossing => ∅

/-- Explicit, user-authorized literature assumption. This is local to ONE
isolated slab and preserves both boundary planes and both fixed punctures.
There is no field assuming a successful compiler or a global isotopy. -/
structure RelativeTopologyLiterature : Prop where
  isolated_slab_normalization : ∀ {n : ℕ} (segments : Fin n → Segment)
    (w : SweepWindow n) (before after : List (Fin n)) (word : List Morse.Event),
    Valid segments w → FrontierAt segments before w.lower →
    SweepStep segments w before after word →
    AmbientRel (fixedExterior w.lower w.upper) (spatialSlab segments w.lower w.upper)
      (elementaryRepresentative segments w before after)

/-- A geometric realization of the emitted word by placed elementary
pieces. The constructors retain the labelled gluing at every cut. -/
inductive ElementaryWord {n : ℕ} (segments : Fin n → Segment) : ℚ →
    List (SweepWindow n) → List (Fin n) → List (Fin n) → List Morse.Event → Set RealPoint → Prop where
  | nil (lo : ℚ) (active : List (Fin n)) :
      ElementaryWord segments lo [] active active [] (spatialSlab segments lo lo)
  | cons {lo : ℚ} {w ws before middle after head tail target}
      (hlo : w.lower=lo)
      (step : SweepStep segments w before middle head)
      (rest : ElementaryWord segments w.upper ws middle after tail target) :
      ElementaryWord segments lo (w::ws) before after (head++tail)
        (elementaryRepresentative segments w before middle ∪ target)

 theorem spatialSlab_split {n : ℕ} (segments : Fin n → Segment) (lo mid hi : ℚ)
    (hl : lo≤ mid) (hh : mid≤ hi) :
    spatialSlab segments lo hi=spatialSlab segments lo mid ∪ spatialSlab segments mid hi := by
  have hl' : (lo:ℝ)≤(mid:ℝ) := by exact_mod_cast hl
  have hh' : (mid:ℝ)≤(hi:ℝ) := by exact_mod_cast hh
  ext p
  constructor
  · intro hp
    by_cases hm : p.2.2≤(mid:ℝ)
    · exact Or.inl ⟨hp.1,hp.2.1,hm⟩
    · exact Or.inr ⟨hp.1,(lt_of_not_ge hm).le,hp.2.2⟩
  · rintro (hp|hp)
    · exact ⟨hp.1,hp.2.1,le_trans hp.2.2 hh'⟩
    · exact ⟨hp.1,le_trans hl' hp.2.1,hp.2.2⟩

/-- The local literature assumption is composed through the actual sweep.
Finite gluing and all support/fixed-set obligations are proved here. -/
theorem SweepRun.relative_ambient {n : ℕ} {segments : Fin n → Segment}
    {windows : List (SweepWindow n)} {before after : List (Fin n)} {word : List Morse.Event}
    (literature : RelativeTopologyLiterature)
    (run : SweepRun segments windows before after word) (lo hi : ℚ)
    (hv : ∀ w∈windows, Valid segments w) (halign : Aligned lo windows hi)
    (hf : FrontierAt segments before lo) :
    ∃ target, ElementaryWord segments lo windows before after word target ∧
      AmbientRel (fixedExterior lo hi) (spatialSlab segments lo hi) target := by
  induction run generalizing lo with
  | nil active =>
    have h : lo=hi := halign
    subst hi
    exact ⟨_,ElementaryWord.nil lo active,AmbientRel.refl _ _⟩
  | @cons w ws before middle after head tail step rest ih =>
    obtain ⟨hlo,htail⟩ := halign
    have v := hv w (by simp)
    have hbefore : FrontierAt segments before w.lower := by simpa [hlo] using hf
    have hmid := step.frontier v hbefore
    obtain ⟨target,hnormal,htop⟩ := ih w.upper (fun w hw => hv w (by simp [hw])) htail hmid
    have hlocal := literature.isolated_slab_normalization segments w before middle head v hbefore step
    have hl : w.lower≤ w.upper := (lt_trans v.lower_lt v.upper_gt).le
    have hh : w.upper≤ hi := aligned_order segments ws w.upper hi (fun w hw => hv w (by simp [hw])) htail
    have hglue := ambient_glue hl hh
      (show spatialSlab segments w.lower w.upper⊆heightSlab w.lower w.upper from fun _ hp => hp.2)
      (show spatialSlab segments w.upper hi⊆heightSlab w.upper hi from fun _ hp => hp.2) hlocal htop
    refine ⟨_,ElementaryWord.cons hlo step hnormal,?_⟩
    rw [hlo] at hglue hl
    rw [spatialSlab_split segments lo w.upper hi hl hh]
    exact hglue

/-- Final theorem: every valid diagram compiles to an accepted native Morse
word with a placed elementary realization AMBIENT ISOTOPIC to the original
relative tangle, fixing the entire exterior and both puncture lines.
The only unproved topology is the explicitly named local literature field. -/
theorem diagram_to_morse_relative {n : ℕ} (literature : RelativeTopologyLiterature)
    (d : SweepDiagram n) (v : d.Valid) :
    ∃ target, ElementaryWord d.segments d.lower d.windows d.boundary d.boundary d.compileMorse target ∧
      AmbientRel (fixedExterior d.lower d.upper) (spatialSlab d.segments d.lower d.upper) target ∧
      ∃ p : Morse.Program [1,1] d.compileMorse [1,1],
        Morse.compile [1,1] d.compileMorse=some ⟨[1,1],p⟩ := by
  obtain ⟨run,_,p,hp⟩ := d.compileMorse_correct v
  obtain ⟨target,hw,ht⟩ := run.relative_ambient literature d.lower d.upper v.cells v.aligned
    (v.boundary_frontier _ (Or.inl rfl))
  exact ⟨target,hw,ht,p,hp⟩

end
end JonesRec.SkeinUV.Projection
#print axioms JonesRec.SkeinUV.Projection.diagram_to_morse_relative

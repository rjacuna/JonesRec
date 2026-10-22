import JonesRec.SkeinUV.PeriodicRibbon
import JonesRec.SkeinUV.RelativeTopology
import JonesRec.SkeinUV.PeripheralTopology
import JonesRec.SkeinUV.FramedHandleSlideLiterature
import JonesRec.SkeinUV.SlideRowRealization

/-! Adopted literature inputs for diagram-to-U/V production.

These are explicit external assumptions authorized by the user, not goals to
reprove in Lean. Their applications retain the usual geometric hypotheses.

* Planar Jordan recognition and PL regular-neighborhood recognition/relative
  uniqueness: Bryant, Piecewise Linear Topology, §3, especially 3.14, 3.16,
  3.18; Cohen, A general theory of relative regular neighborhoods (1969).
* Jordan nesting: the planar Jordan separation theorem.
* Isolated tangle normal form and relative extension: Turaev (1990),
  Operator invariants of tangles and R-matrices; Hudson (1966), Extending
  Piecewise-Linear Isotopies; Bryant §3.12 and §7.
* Framed attachment slide: Lê, math/0407521v4, §§5.4–5.6.2. This is scoped
  to one interpreted attachment, with compatible endpoint framings.

No literature input asserts equality of arbitrary TL polynomials, acceptance
of a Python result, or correctness of a computed matrix. -/

/- The downstream `SkeinInterpretationLiterature` module adds the scoped
framed-bracket/handlebody-basis and Lê meridian-kernel inputs, with their
reconstruction consequences. It lives downstream to avoid an import cycle.
`JonesConvention` reuses the already proved Jones-engine framing theorem;
that calibration is not a new literature assumption. -/
namespace JonesRec.SkeinUV.LiteratureInputs
noncomputable section

/-- Adopted planar PL theorems, including relative regular-neighborhood
uniqueness. This named axiom is deliberately visible in dependency audits. -/
axiom planarRegularNeighborhoods : SlideNeighborhood.Literature

/-- Adopted Jordan nesting consequence used in whole-disk cylinder transport. -/
axiom jordanNesting : PeriodicRibbon.JordanNesting

/-- Adopted isolated-slab normal form with relative ambient extension. -/
axiom relativeTangleNormalForm : Projection.RelativeTopologyLiterature

/-- Adopted relative isotopy extension in the supplied normal neighborhood. -/
axiom relativeIsotopyExtension : PeripheralIdentification.RelativeExtensionLiterature

/-- One accepted Lê attachment context. Its two classes are interpreted in
the attached handle/collar and have compatible endpoint ribbon framings.
The field is an imported local theorem, not a new production obligation.
Scoping it to this pair avoids assuming equality of arbitrary TL elements. -/
structure FramedAttachment (N : Type*) where
  left : N
  right : N
  leFramedSlide : FramedHandleSlide.Literature left right

/-- Lê §5.6.2, in the chosen attachment context. -/
theorem FramedAttachment.framed_slide {N : Type*} (A : FramedAttachment N) :
    A.right=A.left := A.leFramedSlide.framed_disk_slide

/-- The same imported slide works under every independent exterior gluing;
there is no new slide theorem to supply for each basis index. -/
theorem FramedAttachment.exterior_slide {K N M ι : Type*} [Field K]
    [AddCommGroup N] [Module K N] [AddCommGroup M] [Module K M]
    (A : FramedAttachment N) (close : ι → N →ₗ[K] M) :
    ∀ j, close j A.right=close j A.left :=
  SlideRowRealization.glue_local_slide A.left A.right A.framed_slide close

/-- Compatible framing transported through a common exterior preserves
all the independently placed basis links. -/
theorem FramedAttachment.framed_exterior_slide {K N M ι : Type*} [Field K]
    [AddCommGroup N] [Module K N] [AddCommGroup M] [Module K M]
    (A : FramedAttachment N) (close : ι → N →ₗ[K] M) (factor : ι → K) :
    ∀ j, factor j • close j A.right=factor j • close j A.left := by
  intro j
  rw [A.exterior_slide close j]

/-- The checked polygon application now consumes the adopted PL library,
not a fresh obligation to prove its classical theorems. -/
theorem checked_polygon_regular (d : SlideAdmission.Data) (h : SlideAdmission.Checked d) :
    ∃ D : Set SlidePolygon.RP, SlideNeighborhood.PLDisk D ∧ frontier D=d.loop.trace ∧
      d.arc.trace⊆interior D ∧ SlideNeighborhood.Regular d.arc.trace D :=
  SlideNeighborhood.checked_polygon_regular planarRegularNeighborhoods d h

/-- Whole-ribbon transport with the adopted planar literature already supplied. -/
theorem checked_boundary_transport (d : SlideAdmission.Data) (h : SlideAdmission.Checked d)
    (lo hi : ℚ) (N : ℕ) (hp : PeriodicRibbon.check d.loop lo hi N=true) :
    ∃ D : Set SlidePolygon.RP, SlideNeighborhood.Regular d.arc.trace D ∧ d.arc.trace⊆D ∧
      frontier D=d.loop.trace ∧
      ∃ f : D ≃ₜ (PeriodicRibbon.boundaryMap '' D),
        (∀ x : D, (f x).val=PeriodicRibbon.boundaryMap x.val) ∧
        (fun x : D => (f x).val) '' {x : D | x.val∈d.arc.trace} =
          PeriodicRibbon.boundaryMap '' d.arc.trace :=
  PeriodicRibbon.checked_boundary_transport planarRegularNeighborhoods jordanNesting d h lo hi N hp

/-- The full sweep theorem with the adopted local topology already supplied. -/
theorem diagram_to_morse_relative {n : ℕ} (d : Projection.SweepDiagram n) (v : d.Valid) :
    ∃ target, Projection.ElementaryWord d.segments d.lower d.windows d.boundary d.boundary d.compileMorse target ∧
      Projection.AmbientRel (Projection.fixedExterior d.lower d.upper)
        (Projection.spatialSlab d.segments d.lower d.upper) target ∧
      ∃ p : Morse.Program [1,1] d.compileMorse [1,1],
        Morse.compile [1,1] d.compileMorse=some ⟨[1,1],p⟩ :=
  Projection.diagram_to_morse_relative relativeTangleNormalForm d v

end
end JonesRec.SkeinUV.LiteratureInputs
#print axioms JonesRec.SkeinUV.LiteratureInputs.checked_polygon_regular
#print axioms JonesRec.SkeinUV.LiteratureInputs.checked_boundary_transport
#print axioms JonesRec.SkeinUV.LiteratureInputs.diagram_to_morse_relative
#print axioms JonesRec.SkeinUV.LiteratureInputs.FramedAttachment.exterior_slide

namespace JonesRec.SkeinUV.LiteratureInputs
noncomputable section

/-- Relative regular-neighborhood uniqueness for the checked core, fixing
all protected marked points. This is an application, not a new axiom. -/
theorem checked_polygon_marked (d : SlideAdmission.Data) (h : SlideAdmission.Checked d)
    (points : List SlidePolygon.QP) (hp : SlideAdmission.outsideCheck d points=true) :
    ∃ D N : Set SlidePolygon.RP, frontier D=d.loop.trace ∧
      SlideNeighborhood.Regular d.arc.trace D ∧ SlideNeighborhood.Regular d.arc.trace N ∧
      Nonempty (SlideNeighborhood.Motion (d.arc.trace ∪ SlideNeighborhood.markedSet points) D N) :=
  SlideNeighborhood.checked_polygon_marked planarRegularNeighborhoods d h points hp

/-- The existing collar and helix proof uses the adopted relative extension;
only the particular geometric collar and protected-set checks remain. -/
theorem peripheral_source_relative (d : PeripheralIdentification.Data) (chart : d.Chart)
    (normal : PeripheralIdentification.NormalNeighborhood chart.map)
    (fixed : Set PeripheralIdentification.Space) (closed : IsClosed fixed)
    (disjoint : Disjoint (Set.range chart.map) fixed) (slope : ℤ) :
    Projection.AmbientRel fixed (Set.range (d.source slope))
      (Set.range (fun θ => chart.map (PeripheralTorus.standard slope θ))) :=
  d.source_relative relativeIsotopyExtension chart normal fixed closed disjoint slope

end
end JonesRec.SkeinUV.LiteratureInputs
#print axioms JonesRec.SkeinUV.LiteratureInputs.checked_polygon_marked
#print axioms JonesRec.SkeinUV.LiteratureInputs.peripheral_source_relative

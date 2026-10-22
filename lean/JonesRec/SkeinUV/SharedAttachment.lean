import JonesRec.SkeinUV.SharedGeometry

/-! Instantiate the existing local framed-slide interface with operands built
from one geometry record. Neither local arcs, closures, nor exterior gluing
maps can be chosen independently of that record.

This is the geometric operand binding. A native polynomial interpretation is
not inferred from the mere existence of a linear map out of this presentation.
-/
namespace JonesRec.SkeinUV.SharedGeometry
open SlideExterior SkeinGluing LiteratureInputs
noncomputable section
variable {K : Type*} [Field K]

/-- The adopted local theorem is indexed by the exact complementary arcs of
this geometry's transported boundary. There are no free left/right fields.
`relations` is the pre-existing relative presentation in which the local
literature theorem is interpreted; this definition adds no slide generator. -/
structure Geometry.Attachment (g : Geometry) where
  relations : Set (RelativeFree K g.realCut.p g.realCut.q)
  literature : FramedHandleSlide.Literature
    (relativeClass relations (leftArc g.realCut))
    (relativeClass relations (rightArc g.realCut))

/-- The handle's local operands are constructed from the shared boundary cut. -/
def Geometry.Attachment.local {g : Geometry} (a : g.Attachment (K := K)) :
    FramedAttachment (Relative a.relations) where
  left := relativeClass a.relations (leftArc g.realCut)
  right := relativeClass a.relations (rightArc g.realCut)
  leFramedSlide := a.literature

/-- The actual closed polygon together with independently placed basis links.
The framing is the common local ribbon framing, before projection correction. -/
def Geometry.link (g : Geometry) (side : Producer.Affine.SourceSide)
    (δ : BasisPerturbation) (j : ℕ) : Link :=
  Loop.ofList ((g.polygon side).map realPoint) 0 :: δ.family j

/-- Both local classes are closed with the exact same computed connector and
basis family. The theorem identifies these operations with the actual polygon
lists, including closing edges, not just their vertex sets. -/
theorem Geometry.Attachment.close_coordinates {g : Geometry}
    (a : g.Attachment (K := K)) (δ : BasisPerturbation) (j : ℕ) :
    productionClose a.relations δ j a.local.left=
        closedClass a.relations (g.link .left δ j) ∧
    productionClose a.relations δ j a.local.right=
        closedClass a.relations (g.link .right δ j) := by
  change glueMap (productionExterior δ g.realCut.p g.realCut.q j) a.relations
      (relativeClass a.relations (leftArc g.realCut))=_ ∧
    glueMap (productionExterior δ g.realCut.p g.realCut.q j) a.relations
      (relativeClass a.relations (rightArc g.realCut))=_
  rw [glueMap_class,glueMap_class]
  obtain ⟨hl,hr⟩ := g.exterior_coordinates δ j
  exact ⟨congrArg (closedClass a.relations) hl,
    congrArg (closedClass a.relations) hr⟩

/-- The adopted local theorem now applies to the exact produced polygons for
all independently placed finite basis families. No equality identifying an
arbitrary pair of operands or a family of closing maps is an argument. -/
theorem Geometry.Attachment.polygon_slide {g : Geometry}
    (a : g.Attachment (K := K)) (δ : BasisPerturbation) (j : ℕ) :
    closedClass a.relations (g.link .right δ j)=
      closedClass a.relations (g.link .left δ j) := by
  obtain ⟨hl,hr⟩ := a.close_coordinates δ j
  rw [←hr,←hl,a.local.framed_slide]

/-- Any already-defined interpretation of the attached local presentation
preserves this exact-polygon relation. This is not evaluator soundness. -/
theorem Geometry.Attachment.interpreted_slide {M : Type*}
    [AddCommGroup M] [Module K M] {g : Geometry}
    (a : g.Attachment (K := K)) (δ : BasisPerturbation)
    (interpret : Closed a.relations →ₗ[K] M) (j : ℕ) :
    interpret (closedClass a.relations (g.link .right δ j))=
      interpret (closedClass a.relations (g.link .left δ j)) :=
  congrArg interpret (a.polygon_slide δ j)

/-- The same relation holds with the common ribbon-framing factor. All
projection-dependent corrections are dealt with by corrected_blackboard. -/
theorem Geometry.Attachment.framed_polygon_slide {M : Type*}
    [AddCommGroup M] [Module K M] {g : Geometry}
    (a : g.Attachment (K := K)) (δ : BasisPerturbation)
    (interpret : Closed a.relations →ₗ[K] M) (factor : ℕ → K) (j : ℕ) :
    factor j • interpret (closedClass a.relations (g.link .right δ j))=
      factor j • interpret (closedClass a.relations (g.link .left δ j)) := by
  rw [a.interpreted_slide δ interpret j]

end
end JonesRec.SkeinUV.SharedGeometry
#print axioms JonesRec.SkeinUV.SharedGeometry.Geometry.Attachment.close_coordinates
#print axioms JonesRec.SkeinUV.SharedGeometry.Geometry.Attachment.polygon_slide
#print axioms JonesRec.SkeinUV.SharedGeometry.Geometry.Attachment.framed_polygon_slide

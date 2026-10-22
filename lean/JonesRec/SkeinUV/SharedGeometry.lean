import JonesRec.SkeinUV.PolygonSource
import JonesRec.SkeinUV.PolygonTransport

/-! One coordinate source for all four families. No independent output polygons
or word-identification hypotheses are stored. This proves coordinate/native
provenance; topological identification remains separate from those equalities. -/
namespace JonesRec.SkeinUV.SharedGeometry
open SlideClosure Producer Producer.Affine RationalReplay RationalReplay.Wire
noncomputable section
abbrev Point := SlideClosure.Runtime.Point

structure Peripheral where
  boundary : List Point
  initialLinking : ℤ
  radius : ℚ
  bottom : ℚ
  top : ℚ

def axis (j : ℤ) : ℚ × ℚ :=
  if j%4=0 then (1,0) else if j%4=1 then (0,1)
  else if j%4=2 then (-1,0) else (0,-1)

def Peripheral.turns (p : Peripheral) (slope : ℤ) := slope-p.initialLinking

def Peripheral.vertex (p : Peripheral) (slope : ℤ) (j : ℕ) : Point :=
  let t := p.turns slope
  let a := axis (if 0≤t then j else -(j:ℤ))
  (1+p.radius*a.1,1+p.radius*a.2,
    p.bottom+(j:ℚ)/(4*t.natAbs)*(p.top-p.bottom))

/-- Exactly range(1, 4*abs(turns)), including no vertices for zero turns. -/
def Peripheral.helix (p : Peripheral) (slope : ℤ) : List Point :=
  ((List.range (4*(p.turns slope).natAbs)).drop 1).map (p.vertex slope)

def Peripheral.polygon (p : Peripheral) (slope : ℤ) : List Point :=
  p.boundary++p.helix slope

@[simp] theorem Peripheral.zero_turns (p : Peripheral) :
    p.polygon p.initialLinking=p.boundary := by simp [polygon,helix,turns]

/-- The slide cut retains the pushed/subdivided arcs. Both peripheral slopes
use the same pre-correction radial boundary. -/
structure Geometry where
  core : List Point
  slide : Cut Point
  peripheral : Peripheral

def Geometry.connector (g : Geometry) := Runtime.connector g.slide.p g.slide.q

def Geometry.polygon (g : Geometry) : SourceSide → List Point
  | .left => g.slide.left g.connector
  | .right => g.slide.right g.connector
  | .u => g.peripheral.polygon 0
  | .v => g.peripheral.polygon 1

theorem Geometry.closePair (g : Geometry)
    (hp : 3/4≤g.slide.p.2.2) (hq : 3/4≤g.slide.q.2.2) :
    Runtime.closePair g.slide.a g.slide.b=some (g.polygon .left,g.polygon .right) :=
  Runtime.closePair_cuts g.slide hp hq

/-- Includes every endpoint and implicit closing edge. -/
theorem Geometry.left_edges (g : Geometry) :
    cycle (g.polygon .left)=walk g.slide.p (g.slide.between++[g.slide.q])++
      walk g.slide.q (g.connector++[g.slide.p]) := SlideClosure.left_edges _ _

theorem Geometry.right_edges (g : Geometry) :
    cycle (g.polygon .right)=walk g.slide.q (g.slide.outside++[g.slide.p])++
      walk g.slide.p (g.connector.reverse++[g.slide.q]) := SlideClosure.right_edges _ _

/-- A sweep of the constructed polygon, never an independently supplied list. -/
structure Evaluation (g : Geometry) (side : SourceSide) where
  sweep : Projection.PolygonSweep [g.polygon side]
  valid : sweep.diagram.Valid
  split : ℕ
  position : ℕ
  size : ℕ
  reference : ℤ
  projected : ℤ
  count : ℕ
  bounds : BoundsTable
  scalars : Syntax.Query Label → Option Wire.Certificate
  arithmetic : Syntax.Expr Label → Option Wire.Fraction

def Evaluation.marked {g : Geometry} {side : SourceSide} (e : Evaluation g side) :=
  e.sweep.marked e.split e.position e.size

def Evaluation.source {g : Geometry} {side : SourceSide} (e : Evaluation g side) : Source :=
  e.marked.source (e.reference-e.projected) e.count e.bounds e.scalars e.arithmetic

@[simp] theorem Evaluation.source_framing {g : Geometry} {side : SourceSide}
    (e : Evaluation g side) : e.source.diagram.framing=e.reference-e.projected := rfl

structure Production (g : Geometry) where
  evaluation : (side : SourceSide) → Evaluation g side
  rank : ℕ
  leading : List ProductionSlides.LeadingUnit
  leftOptions : Certificate.Options := {}
  rightOptions : Certificate.Options := {}
  uOptions : Certificate.Options := {}
  vOptions : Certificate.Options := {}

def Production.input {g : Geometry} (p : Production g) : Input where
  rank := p.rank
  leading := p.leading
  left := (p.evaluation .left).source
  right := (p.evaluation .right).source
  u := (p.evaluation .u).source
  v := (p.evaluation .v).source
  leftOptions := p.leftOptions
  rightOptions := p.rightOptions
  uOptions := p.uOptions
  vOptions := p.vOptions

theorem Production.compiled {g : Geometry} (p : Production g)
    {ι : FormalField ≃+* FormalField} (r : Result p.input ι) (side : SourceSide) :
    (p.evaluation side).source.compile=some (r.sourceJob side) := by
  have h := r.compiled
  cases hl : (p.evaluation .left).source.compile <;>
    cases hr : (p.evaluation .right).source.compile <;>
    cases hu : (p.evaluation .u).source.compile <;>
    cases hv : (p.evaluation .v).source.compile <;>
    simp [Production.input, Input.compile, hl, hr, hu, hv] at h
  cases side <;> simp only [Result.sourceJob] <;> rw [←h] <;> assumption

/-- For every accepted shared record, every returned family is the native
TL/6j evaluation of that exact polygon's sweep, in one common chamber. -/
theorem Production.native {g : Geometry} (p : Production g)
    {ι : FormalField ≃+* FormalField} (r : Result p.input ι) :
    ∃ B : ℤ, ∀ b≥B, ∃ low : ℤ, ∀ a≥low, ∀ side : SourceSide,
      specializedRows (r.sourceRows side) a b=
        (p.evaluation side).marked.nativeValue
          ((p.evaluation side).reference-(p.evaluation side).projected)
          (p.evaluation side).count a b := by
  obtain ⟨B,hB⟩ := r.sources_native
  refine ⟨B,fun b hb => ?_⟩
  obtain ⟨low,hLow⟩ := hB b hb
  refine ⟨low,fun a ha side => ?_⟩
  rw [hLow a ha side]
  exact (p.evaluation side).marked.compiled_native _ _ _ _ _ _ (p.compiled r side) a b

end
end JonesRec.SkeinUV.SharedGeometry
#print axioms JonesRec.SkeinUV.SharedGeometry.Geometry.closePair
#print axioms JonesRec.SkeinUV.SharedGeometry.Production.native

namespace JonesRec.SkeinUV.SharedGeometry
open SlideClosure
noncomputable section

/-- Primitive shared geometric data, before making any of the four operands.
`boundary` includes the cuts and the face subdivisions used by xyz. -/
structure Construction where
  core : List Point
  coreArc : List (ℚ × ℚ)
  boundary : Cut (ℚ × ℚ)
  pushDepth : ℚ
  collarWidth : ℚ
  initialLinking : ℤ

def radial (width : ℚ) (p : Point) : Point :=
  ((1-width)*p.1+3*width,(1-width)*p.2.1+width,
    (1-width)*p.2.2+width/2)

def Construction.geometry (c : Construction) : Geometry where
  core := c.core
  slide := c.boundary.map (PolygonTransport.liftQ c.pushDepth)
  peripheral := ⟨c.core.map (radial c.collarWidth),c.initialLinking,
    2*c.collarWidth,c.collarWidth/2,1-c.collarWidth/2⟩

def Construction.admission (c : Construction) : SlideAdmission.Data :=
  ⟨c.coreArc,c.boundary.boundary⟩

/-- Only finite geometric checks, on the retained core and boundary. -/
structure Construction.RibbonValid (c : Construction) where
  checked : SlideAdmission.Checked c.admission
  lo : ℚ
  hi : ℚ
  periods : ℕ
  periodic : PeriodicRibbon.check c.admission.loop lo hi periods=true

/-- The transported disk and marked core are from the very same record
that builds both evaluated closures. -/
theorem Construction.ribbon_transport (c : Construction) (v : c.RibbonValid) :
    ∃ D : Set SlidePolygon.RP,
      SlideNeighborhood.Regular c.admission.arc.trace D ∧ c.admission.arc.trace⊆D ∧
      frontier D=c.admission.loop.trace ∧
      ∃ f : D ≃ₜ (PeriodicRibbon.boundaryMap '' D),
        (∀ x : D, (f x).val=PeriodicRibbon.boundaryMap x.val) ∧
        (fun x : D => (f x).val) '' {x : D | x.val∈c.admission.arc.trace} =
          PeriodicRibbon.boundaryMap '' c.admission.arc.trace :=
  LiteratureInputs.checked_boundary_transport c.admission v.checked v.lo v.hi v.periods v.periodic

/-- Exact coordinate identity for every transported vertex, all depths. -/
theorem Construction.vertex_transport (c : Construction) (p : ℚ × ℚ) :
    (let q := PolygonTransport.liftQ c.pushDepth p
     ((q.1:ℝ),(q.2.1:ℝ),(q.2.2:ℝ)))=
      PolygonTransport.lift c.pushDepth ((p.1:ℝ),(p.2:ℝ)) :=
  PolygonTransport.liftQ_cast c.pushDepth p

/-- The two complete open paths are literally the image of the two cuts;
there is no separate model-polygon equality assumption. -/
theorem Construction.arc_coordinates (c : Construction) :
    c.geometry.slide.a=c.boundary.a.map (PolygonTransport.liftQ c.pushDepth) ∧
    c.geometry.slide.b=c.boundary.b.map (PolygonTransport.liftQ c.pushDepth) := by
  simp [Construction.geometry]

/-- One radial boundary supplies both peripheral columns, with separately
computed helix insertions at slopes zero and one. -/
theorem Construction.peripheral_coordinates (c : Construction) :
    c.geometry.polygon .u=c.core.map (radial c.collarWidth)++c.geometry.peripheral.helix 0 ∧
    c.geometry.polygon .v=c.core.map (radial c.collarWidth)++c.geometry.peripheral.helix 1 :=
  ⟨rfl,rfl⟩

/-- The source-to-native result is available directly on constructed geometry,
for arbitrary valid inputs and every returned row, not a selected knot. -/
theorem Construction.produced_native (c : Construction) (p : Production c.geometry)
    {ι : RationalReplay.Wire.FormalField ≃+* RationalReplay.Wire.FormalField}
    (r : Producer.Affine.Result p.input ι) :
    ∃ B : ℤ, ∀ b≥B, ∃ low : ℤ, ∀ a≥low, ∀ side : Producer.Affine.SourceSide,
      Producer.Affine.specializedRows (r.sourceRows side) a b=
        (p.evaluation side).marked.nativeValue
          ((p.evaluation side).reference-(p.evaluation side).projected)
          (p.evaluation side).count a b := p.native r

end
end JonesRec.SkeinUV.SharedGeometry
#print axioms JonesRec.SkeinUV.SharedGeometry.Construction.ribbon_transport
#print axioms JonesRec.SkeinUV.SharedGeometry.Construction.produced_native

namespace JonesRec.SkeinUV.SharedGeometry
noncomputable section

def Geometry.realCut (g : Geometry) := g.slide.map SlideExterior.realPoint

/-- Each basis component is placed independently. Both sides use the same
connector and family; equality includes their full closed polygonal paths. -/
theorem Geometry.exterior_coordinates (g : Geometry)
    (δ : SlideExterior.BasisPerturbation) (j : ℕ) :
    (SlideExterior.productionExterior δ g.realCut.p g.realCut.q j).glue
        (SlideExterior.leftArc g.realCut)=
      SlideExterior.Loop.ofList ((g.polygon .left).map SlideExterior.realPoint) 0::δ.family j ∧
    (SlideExterior.productionExterior δ g.realCut.p g.realCut.q j).glue
        (SlideExterior.rightArc g.realCut)=
      SlideExterior.Loop.ofList ((g.polygon .right).map SlideExterior.realPoint) 0::δ.family j := by
  rw [SlideExterior.production_glue_left,SlideExterior.production_glue_right]
  have hc := SlideExterior.connector_cast g.slide.p g.slide.q
  constructor <;>
    simp [Geometry.polygon,Geometry.realCut,Geometry.connector,←hc,
      SlideClosure.Cut.left,SlideClosure.Cut.right,SlideClosure.Cut.map,
      SlideClosure.Cut.a,SlideClosure.Cut.b]

/-- The same geometric source is used by the full sweep induction. -/
theorem Evaluation.relative {g : Geometry} {side : Producer.Affine.SourceSide}
    (e : Evaluation g side) :
    ∃ target,
      Projection.ElementaryWord e.sweep.diagram.segments e.sweep.lower e.sweep.windows
        e.sweep.diagram.boundary e.sweep.diagram.boundary
        (Projection.eraseMarkers e.marked.word) target ∧
      Projection.AmbientRel (Projection.fixedExterior e.sweep.lower e.sweep.upper)
        {x | (∃ edge∈Projection.sourceSegments [g.polygon side] e.sweep.lower e.sweep.upper,
          ∃ t : ℝ, 0≤t ∧ t≤1 ∧ Projection.segmentPoint edge t=x) ∧
          (e.sweep.lower:ℝ)≤x.2.2 ∧ x.2.2≤(e.sweep.upper:ℝ)} target :=
  e.sweep.word_relative e.valid e.split e.position e.size

end
end JonesRec.SkeinUV.SharedGeometry
#print axioms JonesRec.SkeinUV.SharedGeometry.Geometry.exterior_coordinates
#print axioms JonesRec.SkeinUV.SharedGeometry.Evaluation.relative
